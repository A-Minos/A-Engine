//! Work backwards from unsettled signatures before expanding full physical
//! states. Each label is a necessary subrow height, not a proposed action.
//! The two lanes distinguish paths which can still reset a kick to .1 from
//! those that have already spent more than 30 rotations. A boosted flight
//! usually leaves only the second lane available.
use super::{
    Body, CollisionMap, Entrance, HashSet, PieceState, RealtimeGame, Spin, Target, Time, VisitSet,
    expiring, output_key,
};
use crate::movegen::timed::{PHASE_SLOTS, ROW, TURN_STEP, phase_index};
use crate::realtime::{MAX_LOCK_RESETS, kick_row};
use std::collections::VecDeque;
use std::rc::Rc;

mod last;
mod pressure;

const IMPOSSIBLE: u32 = u32::MAX;
const KICK_PHASE: u32 = 100_002;
const HOLD_PHASE: u32 = 960_002;
const MAX_BOOST: u32 = 33 * TURN_STEP;
const HALF_STEP: u32 = TURN_STEP / 2;

// The smallest legal segment spans one beat. SDF infinity substitutes
// 400 G for base gravity; finite soft drop cannot slow the piece.
pub(super) fn minimum_travel(gravity: f64, turns: u8) -> f64 {
    (gravity.min(400.) / 10. + 0.05 * f64::from(turns.saturating_sub(30))).min(40.)
}

// A cut long enough to travel N whole rows cannot stop in the air
// before row N. In the gap between natural and soft drop, only the
// natural rate (plus rotation boost) can produce an airborne exit.
struct Segment {
    natural: u32,
    soft: u32,
    min_travel: u32,
    min_soft: u32,
    soft_air_rows: u32,
    drift: u32,
}

// Within one branch, a natural lock must reach its target support.
// Before that, count only rows that really need gravity: a kick costs
// nothing, even when it changes both the column and the height.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ApproachRows {
    highest_target: i8,
    rows: u8,
    // On the last cut, can taps enter a goal on support? If the
    // final wait has to drop, how high can its target be?
    tapped: bool,
    contact: i8,
}

struct Natural {
    start_beat: usize,
    last_coast: u32,
    approach: Vec<ApproachRows>,
    setup: Vec<Vec<Need>>,
    hold_setup: Option<usize>,
    // Highest origin on each branch from which taps alone can finish
    // the approach, or from which a downward kick can start.
    ready: [i8; 2],
    kick: [i8; 2],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Need {
    fresh: u32,
    immune: u32,
    // With no kick reset left, turns add multiples of .05 per beat.
    // Bound the distance to the closest such grid point as well as
    // the absolute progress needed to cross a row.
    radius: u32,
}

impl Need {
    const NEVER: Self = Self {
        fresh: IMPOSSIBLE,
        immune: IMPOSSIBLE,
        radius: 0,
    };
    const ANY: Self = Self {
        fresh: 0,
        immune: 0,
        radius: HALF_STEP,
    };

    fn shifted(self, by: u32) -> Self {
        if by == 0 || self == Self::ANY || self == Self::NEVER {
            self
        } else {
            Self {
                fresh: self.fresh - by,
                immune: self.immune - by,
                radius: HALF_STEP,
            }
        }
    }

    fn relax(&mut self, alt: Self) -> bool {
        let old = *self;
        self.fresh = self.fresh.min(alt.fresh).min(alt.immune);
        self.immune = self.immune.min(alt.immune);
        self.radius = self.radius.max(alt.radius);
        *self != old
    }

    fn before(self, via: Edge, must_reset: bool) -> Self {
        match via {
            Edge::Turn | Edge::Shift | Edge::Slam => self,
            Edge::Kick if self.fresh <= KICK_PHASE => Self { fresh: 0, ..self },
            Edge::Kick if must_reset => Self::NEVER,
            Edge::Kick => self,
            Edge::Hold | Edge::HoldSlam if self.fresh <= HOLD_PHASE => Self::ANY,
            Edge::Hold | Edge::HoldSlam => Self::NEVER,
        }
    }

    fn ascent(self, rows: u32, speed: Self, contact: bool) -> Self {
        let start = |need: u32, step: u32| {
            // The first blocked probe ends the segment. On support the
            // last fractional step can never add to the incoming phase.
            let step = if contact {
                step.min(rows * ROW + 2)
            } else {
                step
            };
            let required = need.saturating_add(rows * ROW).saturating_sub(step);
            if required > ROW { IMPOSSIBLE } else { required }
        };
        let immune = start(self.immune, speed.immune);
        Self {
            fresh: start(self.fresh, speed.fresh),
            immune,
            // A near-integer departure is itself close to the grid.
            // An earlier cut can only widen that band by the drift of
            // base gravity and rounding, even if a new low clears boost.
            radius: HALF_STEP
                .min(ROW.saturating_sub(immune))
                .min(self.radius + speed.radius),
        }
    }
}

#[derive(Clone, Copy)]
enum Edge {
    Turn,
    Shift,
    Kick,
    Hold,
    Slam,
    HoldSlam,
}

impl Edge {
    fn resets(self, from: &Vertex, y: i8) -> bool {
        matches!(self, Self::Hold | Self::HoldSlam)
            || matches!(self, Self::Slam) && y < from.pose.0.y && y < from.highest_low
    }
}

type Pose = (PieceState, Spin, bool);

#[derive(Clone, Copy, PartialEq, Eq)]
struct Approach {
    low: i8,
    turns: u8,
    resets: u8,
    phase: u32,
    expiring: bool,
}

impl Approach {
    fn fresh(low: i8, phase: u32) -> Self {
        Self {
            low,
            phase,
            turns: 0,
            resets: 0,
            expiring: false,
        }
    }

    // The earlier approach must also survive every contact the other
    // one survives, including a first descent that clears the counters.
    fn dominates(self, other: Self) -> bool {
        self.low >= other.low
            && self.turns <= other.turns
            && self.resets <= other.resets
            && self.phase <= other.phase
            && (!self.expiring || other.expiring)
    }
}

// The geometry is independent of phase, charge and the chosen deadline.
#[derive(Default)]
pub(super) struct Controls {
    pub(super) turns: [Option<crate::movement::Rotation>; 3],
    pub(super) sides: [Option<i8>; 2],
    pub(super) clearance: u8,
}

impl Controls {
    pub(super) fn new(board: &crate::Board, map: &CollisionMap, p: PieceState, kick_y: i8) -> Self {
        Self {
            turns: [1, 2, 3].map(|d| {
                crate::movement::rotate_with(board, p, (p.rot + d) % 4, kick_y, |q| map.collides(q))
            }),
            sides: [-1, 1].map(|dx| {
                let next = p.offset(dx, 0);
                (!map.collides(&next)).then(|| map.drop_y(&next))
            }),
            clearance: (p.y - map.drop_y(&p)) as u8,
        }
    }
}

struct Vertex {
    pose: Pose,
    controls: Controls,
    // Open poses normally have three incoming turns and two shifts.
    incoming: smallvec::SmallVec<[(u16, Edge); 5]>,
    below: std::ops::Range<usize>,
    // One predecessor per Spin at the origin one row above.
    above: [u16; 3],
    target: Target,
    highest_low: i8,
    may_recharge: bool,
}

impl Vertex {
    fn above(&self) -> impl Iterator<Item = usize> {
        self.above
            .into_iter()
            .filter(|&i| i != u16::MAX)
            .map(usize::from)
    }
}

pub(super) struct Graph {
    vertices: Vec<Vertex>,
    rays: Vec<usize>,
    // Three turns, plus both shifts and Hold with or without a slam.
    outgoing: Vec<smallvec::SmallVec<[(u16, Edge); 9]>>,
    // Before the first lock each Hold flag identifies exactly one piece.
    index: Box<[[u16; PHASE_SLOTS]; 2]>,
    boundary: bool,
    open_start: bool,
    pub(super) free_rows: [u64; 2],
}

impl Graph {
    fn vertex(&mut self, pose: Pose) -> usize {
        let slot = &mut self.index[pose.2 as usize][phase_index(pose.0, pose.1)];
        if *slot == u16::MAX {
            *slot = self.vertices.len() as u16;
            self.vertices.push(Vertex {
                pose,
                controls: Controls::default(),
                incoming: smallvec::SmallVec::new(),
                below: 0..0,
                above: [u16::MAX; 3],
                target: (pose.2, output_key(&pose.0, pose.1)),
                highest_low: i8::MAX,
                may_recharge: false,
            });
        }
        usize::from(*slot)
    }

    fn below(&self, v: &Vertex) -> &[usize] {
        &self.rays[v.below.clone()]
    }

    fn link(&mut self, from: usize, to: Pose, via: Edge) {
        let j = self.vertex(to);
        self.vertices[j].incoming.push((from as u16, via));
        self.outgoing[from].push((j as u16, via));
    }

    // Every improved label goes through the queue. Record the highest
    // of these exits here, without scanning the closed level again.
    fn close(
        &self,
        costs: &mut [Need],
        instant: bool,
        mandatory: bool,
        forced_kick: &[bool],
        queue: &mut VecDeque<usize>,
    ) -> i8 {
        let mut highest = i8::MIN;
        while let Some(to) = queue.pop_front() {
            highest = highest.max(self.vertices[to].pose.0.y);
            for &(from, edge) in &self.vertices[to].incoming {
                if !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                    || mandatory && matches!(edge, Edge::Shift | Edge::Hold)
                {
                    continue;
                }
                let from = usize::from(from);
                let need = costs[to].before(edge, forced_kick[from]);
                if costs[from].relax(need) {
                    queue.push_back(from);
                }
            }
        }
        highest
    }
}

struct Level {
    base: Rc<Vec<Need>>,
    highest: i8,
    shift: u32,
    limit: u32,
    min_elapsed: usize,
}

impl Level {
    fn new(costs: Vec<Need>, min_elapsed: usize, highest: i8) -> Self {
        Self {
            base: Rc::new(costs),
            highest,
            shift: 0,
            limit: 0,
            min_elapsed,
        }
    }

    fn get(&self, i: usize) -> Need {
        self.base[i].shifted(self.shift)
    }

    fn materialize(&self) -> Vec<Need> {
        if self.shift == 0 {
            return self.base.as_ref().clone();
        }
        self.base.iter().map(|n| n.shifted(self.shift)).collect()
    }
}

struct Mandatory {
    first: usize,
    before: Vec<usize>,
    charged: Option<Vec<usize>>,
}

pub(super) struct Slice<'a> {
    pub(super) graph: &'a Graph,
    levels: Vec<Level>,
    pub(super) hold_only: Vec<bool>,
    turns: Vec<Vec<Option<u8>>>,
    floors: Vec<Vec<u8>>,
    forced_contact: Vec<bool>,
    pressure: Vec<Vec<pressure::Records>>,
    boundary_filter: bool,
    goal: Vec<bool>,
    last: last::Gates,
    natural: Option<Natural>,
    mandatory: Option<Mandatory>,
    segments: [Segment; 10],
    initial: [u32; 2],
    total: u64,
    excess: u8,
    first_slam: Option<usize>,
    hard: bool,
    buried: bool,
    one_row: bool,
    forced_kick: Vec<bool>,
    active: Vec<usize>,
    queue: VecDeque<usize>,
    shared: usize,
}

impl Graph {
    pub(super) fn new(g: &RealtimeGame, entries: &VisitSet<Entrance>) -> Self {
        let board = g.game.board();
        let mandatory = g.gravity >= 20.;
        let swap = g.game.branch_start(true);
        let current = g.game.active();
        let initial_hold = g.game.hold_used();
        let map = CollisionMap::new(board, current.piece);
        let replacement = swap.map(|s| CollisionMap::new(board, s.piece));
        let mut graph = Graph {
            vertices: Vec::new(),
            rays: Vec::new(),
            outgoing: Vec::new(),
            index: Box::new([[u16::MAX; PHASE_SLOTS]; 2]),
            boundary: !Body::read(g, initial_hold).regular(),
            open_start: false,
            free_rows: [u64::MAX; 2],
        };
        graph.vertex((current, g.spin, initial_hold));
        for entry in entries {
            graph.vertex((entry.pose, entry.spin, initial_hold));
        }
        let mut i = 0;
        while i < graph.vertices.len() {
            graph.outgoing.push(smallvec::SmallVec::new());
            let (p, spin, held) = graph.vertices[i].pose;
            let m = if held && !initial_hold {
                replacement.as_ref().unwrap()
            } else {
                &map
            };
            let controls = Controls::new(board, m, p, p.y);
            if controls.clearance == 0 || controls.turns.iter().flatten().any(|r| r.state.y != p.y)
            {
                graph.free_rows[held as usize] &= !(1 << (p.y + 3));
            }
            let rest = p.offset(0, -(controls.clearance as i8));
            graph.vertices[i].target = (held, output_key(&rest, spin));
            // The record low only decreases within a branch. Hold starts
            // a new record at the replacement's actual spawn height.
            graph.vertices[i].highest_low = if held && !initial_hold {
                swap.unwrap().y
            } else {
                g.lowest_y
            };
            let mut side = |q: PieceState, y: i8, used: bool, via: Edge| {
                if !mandatory {
                    graph.link(i, (q, Spin::None, used), via);
                }
                let via = if matches!(via, Edge::Hold) {
                    Edge::HoldSlam
                } else {
                    Edge::Slam
                };
                graph.link(i, (PieceState { y, ..q }, Spin::None, used), via);
            };
            if !held && let Some(q) = swap {
                side(
                    q,
                    replacement.as_ref().unwrap().drop_y(&q),
                    true,
                    Edge::Hold,
                );
            }
            for (dx, bottom) in [-1, 1].into_iter().zip(controls.sides) {
                if let Some(y) = bottom {
                    side(p.offset(dx, 0), y, held, Edge::Shift);
                }
            }
            for r in controls.turns.into_iter().flatten() {
                graph.link(
                    i,
                    (r.state, r.spin, held),
                    if r.test > 1 { Edge::Kick } else { Edge::Turn },
                );
            }
            // A fall erases Spin. Every lower pose on this ray has
            // the same support and can share the remaining suffix.
            if graph.vertices[i].below.is_empty() && controls.clearance != 0 {
                let start = graph.rays.len();
                let end = start + usize::from(controls.clearance);
                graph.vertices[i].below = start..end;
                for dy in 1..=p.y - rest.y {
                    let j = graph.vertex((p.offset(0, -dy), Spin::None, held));
                    graph.rays.push(j);
                    graph.vertices[j].below = graph.rays.len()..end;
                }
            }
            if let Some(&j) = graph.below(&graph.vertices[i]).first() {
                graph.vertices[j].above[spin as usize] = i as u16;
            }
            graph.vertices[i].controls = controls;
            i += 1;
        }

        // A zero-distance wait can keep the raw boundary height. If
        // taps stay on the opening row and both rows below it are free,
        // every positive first probe rejoins the ordinary graph.
        graph.open_start = graph.boundary
            && kick_row(current, g.falling_y, g.total_rotations) == current.y
            && graph.free_rows[initial_hold as usize] & (1 << (current.y + 3)) != 0
            && graph.vertices.iter().all(|v| {
                v.pose.2 != initial_hold || v.pose.0.y != current.y || v.controls.clearance >= 2
            });
        graph
    }

    // Overapproximate all future cuts, including future instant shifts.
    // Gravity never decreases. An airborne decision must cross at least
    // floor(g/10) rows; a shorter drop can only end on support.
    pub(super) fn reachable(
        &mut self,
        g: &RealtimeGame,
        entries: &VisitSet<Entrance>,
    ) -> HashSet<Target> {
        let mut possible = HashSet::new();
        let mut seen = vec![smallvec::SmallVec::<[Approach; 2]>::new(); self.vertices.len()];
        let mut descended = vec![false; self.vertices.len()];
        let initial = Approach {
            low: g.lowest_y,
            turns: g.rotation_resets,
            resets: g.lock_resets.min(MAX_LOCK_RESETS),
            phase: ((g.falling_y - g.falling_y.floor()) * f64::from(ROW) - 2.) as u32,
            expiring: expiring(g.lock_resets, g.locking),
        };
        let mut work = VecDeque::new();
        if self.boundary {
            // Give the original piece only the exits of its physical
            // prefix. A blocked first probe is not a geometric fall.
            for entry in entries {
                let i = usize::from(
                    self.index[g.game.hold_used() as usize][phase_index(entry.pose, entry.spin)],
                );
                let a = if entry.fresh {
                    Approach::fresh(entry.pose.y, 0)
                } else {
                    Approach {
                        phase: 0,
                        ..initial
                    }
                };
                seen[i].push(a);
                work.push_back((i, a));
            }
            // Hold resets the height and history identically from any
            // unheld pose. At natural 20G only HoldSlam is available.
            for &(j, edge) in &self.outgoing[0] {
                if matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    let j = usize::from(j);
                    let a = Approach::fresh(self.vertices[j].pose.0.y, 959_998);
                    seen[j].push(a);
                    work.push_back((j, a));
                }
            }
        } else {
            seen[0].push(initial);
            work.push_back((0, initial));
        }
        while let Some((i, a)) = work.pop_front() {
            // A better approach can arrive while this one is queued.
            if !seen[i].contains(&a) {
                continue;
            }
            let mut push = |j: usize, next: Approach| {
                let labels = &mut seen[j];
                if labels.iter().any(|old| old.dominates(next)) {
                    return;
                }
                labels.retain(|old| !next.dominates(*old));
                labels.push(next);
                work.push_back((j, next));
            };
            let v = &self.vertices[i];
            let p = v.pose.0;
            for &(j, edge) in &self.outgoing[i] {
                let j = usize::from(j);
                let q = self.vertices[j].pose.0;
                let mut moved = Approach {
                    resets: (a.resets + 1).min(MAX_LOCK_RESETS),
                    ..a
                };
                if matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    moved = Approach::fresh(q.y, 959_998);
                } else if matches!(edge, Edge::Slam) && q.y < p.y && q.y < a.low {
                    moved = Approach::fresh(q.y, a.phase);
                } else if matches!(edge, Edge::Turn | Edge::Kick) {
                    moved.turns = (a.turns + 1).min(63);
                    if matches!(edge, Edge::Kick) {
                        moved.phase = moved.phase.min(99_998);
                    }
                }
                push(j, moved);
            }
            // A later input can never choose a slower positive segment.
            // A kick below the record can earn a new low in the same row
            // only if gravity can still stop there.
            let travel = minimum_travel(g.gravity, a.turns);
            let minimum = (travel * f64::from(ROW) - 2.) as u32;
            if p.y < a.low && !v.below.is_empty() && travel < 1. && minimum + a.phase <= ROW {
                push(i, Approach::fresh(p.y, a.phase));
            }
            for &j in self.below(v) {
                let q = &self.vertices[j];
                let y = q.pose.0.y;
                let rows = (p.y - y) as u32;
                if !q.below.is_empty()
                    && (rows < travel.floor() as u32 || (rows + 1) * ROW < minimum + a.phase)
                {
                    continue;
                }
                if q.below.is_empty()
                    && minimum > rows * ROW
                    && (a.expiring || a.resets >= MAX_LOCK_RESETS && y >= a.low)
                {
                    // A first record clears pressure, but an expiring
                    // timer survives until the next successful tap.
                    possible.insert(q.target);
                } else if y < a.low {
                    // Once a descent sets a new low, every lower row
                    // also receives a fresh label, regardless of origin.
                    if descended[j] {
                        break;
                    }
                    descended[j] = true;
                    push(j, Approach::fresh(y, 0));
                } else {
                    push(j, Approach { phase: 0, ..a });
                }
            }
        }
        for (v, labels) in self.vertices.iter_mut().zip(seen) {
            if let Some(h) = labels.iter().map(|a| a.low).max() {
                if !self.boundary {
                    v.highest_low = h;
                }
                // Every airborne column has already visited its support
                // or reported a forced lock there. Only Spin can differ.
                if v.below.is_empty() || v.pose.1 != Spin::None {
                    possible.insert(v.target);
                }
            }
        }
        // If any path can erase the local charge without losing total
        // rotations, later kicks may be immune even at low local charge.
        let mut queue = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            // One-row links carry the first new low down the whole ray.
            // A restored first probe can also enter directly on support.
            if v.pose.0.y < v.highest_low && (self.boundary || !v.below.is_empty()) {
                queue.push_back(i);
            } else if let Some(&j) = self
                .below(v)
                .iter()
                .find(|&&j| self.vertices[j].pose.0.y < v.highest_low)
            {
                queue.push_back(j);
            }
            for &(j, e) in &self.outgoing[i] {
                let j = usize::from(j);
                if matches!(e, Edge::Slam) && self.vertices[j].pose.0.y < v.highest_low {
                    queue.push_back(j);
                }
            }
        }
        while let Some(i) = queue.pop_front() {
            if self.vertices[i].may_recharge {
                continue;
            }
            self.vertices[i].may_recharge = true;
            queue.extend(self.below(&self.vertices[i]).first().copied());
            queue.extend(self.outgoing[i].iter().filter_map(|&(j, e)| {
                (!matches!(e, Edge::Hold | Edge::HoldSlam)).then_some(usize::from(j))
            }));
        }
        possible
    }

    pub(super) fn len(&self) -> usize {
        self.vertices.len()
    }

    // The first fall or phase reset returns to a regular height. A
    // kick from an integer can also enter a different component; until
    // it joins the graph keep the full state and apply no labels.
    pub(super) fn vertex_of(&self, b: Body) -> Option<usize> {
        if self.boundary && !b.regular() {
            return None;
        }
        self.index_of(b)
    }

    fn index_of(&self, b: Body) -> Option<usize> {
        let i = self.index[b.held as usize][phase_index(b.pose, b.spin)];
        (i != u16::MAX).then_some(usize::from(i))
    }

    pub(super) fn controls(&self, b: Body) -> Option<&Controls> {
        self.vertex_of(b).map(|i| &self.vertices[i].controls)
    }

    // The outgoing turns and their return tests were resolved when the
    // graph was built. An in-place pair needs no phase reset allowance.
    pub(super) fn round_trip(
        &self,
        b: Body,
        controls: &Controls,
        allow_kick: bool,
    ) -> Option<[crate::movement::Rotation; 2]> {
        for d in [2, 1, 3] {
            let Some(out) = controls.turns[d - 1] else {
                continue;
            };
            if out.state.y != b.pose.y || !allow_kick && out.test != 1 {
                continue;
            }
            let via = self.index[b.held as usize][phase_index(out.state, out.spin)];
            if let Some(back) = self.vertices[via as usize].controls.turns[3 - d]
                && back.state == b.pose
            {
                return Some([out, back]);
            }
        }
        None
    }

    // Minimum lead time before natural 20G. Zero means the route still
    // works with compulsory slams. A plain shift or Hold requires at
    // least one beat of lead time, even when the taps themselves are free.
    fn productive(
        &self,
        g: &RealtimeGame,
        goals: &HashSet<Target>,
        charged_low: Option<i8>,
    ) -> Vec<usize> {
        let mut cost = vec![usize::MAX; self.len()];
        let mut pending = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if goals.contains(&v.target) || charged_low.is_some_and(|low| v.pose.0.y < low) {
                cost[i] = 0;
                pending.push_back(i);
            }
        }
        let soft = if g.timing.sdf == 41 {
            40.
        } else {
            (g.gravity / 10.).max(0.05) * f64::from(g.handling.sdf)
        };
        while let Some(i) = pending.pop_front() {
            let v = &self.vertices[i];
            let due = cost[i];
            let mut relax = |from: usize, beats| {
                if beats < cost[from] {
                    cost[from] = beats;
                    pending.push_back(from);
                }
            };
            for &(from, edge) in &v.incoming {
                let beats = match edge {
                    Edge::Shift | Edge::Hold if charged_low.is_some() => continue,
                    Edge::Shift | Edge::Hold => due.max(1),
                    Edge::Slam | Edge::HoldSlam if due > 0 && !g.handling.may_20g => continue,
                    _ => due,
                };
                relax(usize::from(from), beats);
            }
            if due == 0 && charged_low.is_none() {
                for from in v.above() {
                    relax(from, 0);
                }
                continue;
            }
            let contact = v.below.is_empty();
            // At 20G a saturated charge crosses at least three rows.
            // A shorter contact locks unless it establishes a new low.
            let skip = match charged_low {
                Some(low) if v.pose.0.y >= low && !goals.contains(&v.target) => {
                    if contact {
                        3
                    } else {
                        2
                    }
                }
                _ => 0,
            };
            let mut row = v;
            for gap in 1usize.. {
                if gap > skip {
                    // Before 20G, a soft drop that overshoots an airborne
                    // exit leaves only natural gravity. Even at full charge
                    // it crosses at most ceil(2 + 1.65) rows per beat.
                    let lead = if due == 0 {
                        0
                    } else if contact || soft <= gap as f64 + 1.000003 {
                        due + 1
                    } else {
                        due + gap.div_ceil(4)
                    };
                    for from in row.above() {
                        relax(from, lead);
                    }
                }
                let next = row.above[Spin::None as usize];
                if next == u16::MAX {
                    break;
                }
                row = &self.vertices[usize::from(next)];
            }
        }
        cost
    }

    // Maximal rotation count still compatible with a requested exit.
    // Carry each speed limit back through the turns leading into it.
    fn turn_limits(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        instant: bool,
        horizon: usize,
    ) -> Vec<Vec<Option<u8>>> {
        // Invert the minimum travel once for each clearance on the board.
        let mut turns = -1i16;
        let limit: [i16; 40] = std::array::from_fn(|rows| {
            while turns < 63
                && minimum_travel(g.gravity, (turns + 1) as u8) <= rows as f64 + 0.000003
            {
                turns += 1;
            }
            turns
        });
        let mut cap = goal
            .iter()
            .map(|&hit| if hit { 63i16 } else { -1 })
            .collect::<Vec<_>>();
        // An excess in a restored snapshot can postpone saturation, but
        // does not reduce the speed of an already charged flight.
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let unspent = i16::from(MAX_LOCK_RESETS - 1 + excess);
        let mut result = Vec::new();
        let mut queue = goal
            .iter()
            .enumerate()
            .filter_map(|(i, &hit)| hit.then_some(i))
            .collect::<VecDeque<_>>();
        for left in 0..=horizon {
            if left != 0 {
                let prev = cap.clone();
                for (i, v) in self.vertices.iter().enumerate() {
                    if prev[i] == 63 {
                        continue;
                    }
                    for (k, &j) in self.below(v).iter().enumerate() {
                        if prev[j] < 0 {
                            continue;
                        }
                        let rows = k + 1;
                        let keeps = self.vertices[j].pose.0.y >= v.highest_low && !goal[j];
                        let mut bound = if keeps { prev[j] } else { 63 };
                        if rows < v.below.len() {
                            // Even the lowest phase must stop before the next row.
                            bound = bound.min(limit[rows + 1]);
                        } else if keeps {
                            // Excess travel on support would force a different lock.
                            bound = bound.min(unspent.max(limit[rows]));
                        }
                        if cap[i] < bound {
                            if cap[i] == prev[i] {
                                queue.push_back(i);
                            }
                            cap[i] = bound;
                        }
                    }
                }
                // No new descent improved any limit: later layers reuse
                // this fixed point, regardless of how long a wait is.
                if queue.is_empty() {
                    break;
                }
            }
            while let Some(i) = queue.pop_front() {
                let v = &self.vertices[i];
                let y = v.pose.0.y;
                if y < v.highest_low && !v.below.is_empty() {
                    // A fractional fall can set a new low in this row.
                    cap[i] = cap[i].max(limit[1]);
                }
                for &(src, edge) in &v.incoming {
                    let src = usize::from(src);
                    if cap[src] == 63 || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam) {
                        continue;
                    }
                    let bound = if edge.resets(&self.vertices[src], y) {
                        63
                    } else if matches!(edge, Edge::Turn | Edge::Kick) && cap[i] < 63 {
                        cap[i] - 1
                    } else {
                        cap[i]
                    };
                    if bound > cap[src] {
                        cap[src] = bound;
                        queue.push_back(src);
                    }
                }
            }
            result.push(cap.iter().map(|&v| u8::try_from(v).ok()).collect());
        }
        result
    }

    // Fewest resets on arrival by the given cut. An infinite soft drop
    // to support cannot continue once every approach is already capped
    // and this landing cannot establish a new low.
    fn reset_floor(
        &self,
        g: &RealtimeGame,
        instant: bool,
        horizon: usize,
        rows: usize,
    ) -> Vec<Vec<u8>> {
        const CAP: u8 = MAX_LOCK_RESETS;
        let mut current = vec![u8::MAX; self.vertices.len()];
        // Expiring and capped paths both lock on excess. A new low or
        // Hold can release this pressure; both already reset the floor.
        current[0] = if !self.boundary && expiring(g.lock_resets, g.locking) {
            CAP
        } else {
            g.lock_resets.min(CAP)
        };
        let mut queue = VecDeque::from([0]);
        let mut result: Vec<Vec<u8>> = Vec::new();
        for elapsed in 0..=horizon {
            if elapsed > 0 {
                let prev = result.last().unwrap();
                for (i, v) in self.vertices.iter().enumerate() {
                    let count = prev[i];
                    // An unchanged source already offered this entire ray.
                    if count == u8::MAX || elapsed > 1 && result[elapsed - 2][i] == count {
                        continue;
                    }
                    if v.pose.0.y < v.highest_low && !v.below.is_empty() && current[i] != 0 {
                        current[i] = 0;
                        queue.push_back(i);
                    }
                    for (k, &j) in self.below(v).iter().enumerate() {
                        if k >= rows && k + 1 != v.below.len() {
                            continue;
                        }
                        let n = if self.vertices[j].pose.0.y < v.highest_low {
                            0
                        } else {
                            count
                        };
                        if n < current[j] {
                            current[j] = n;
                            queue.push_back(j);
                        }
                    }
                }
                if queue.is_empty() {
                    break;
                }
            }
            while let Some(from) = queue.pop_front() {
                let u = &self.vertices[from];
                for &(i, e) in &self.outgoing[from] {
                    let i = usize::from(i);
                    if current[i] == 0 || !instant && matches!(e, Edge::Slam | Edge::HoldSlam) {
                        continue;
                    }
                    let y = self.vertices[i].pose.0.y;
                    let n = if e.resets(u, y) {
                        0
                    } else {
                        (current[from] + 1).min(CAP)
                    };
                    if n < current[i] {
                        current[i] = n;
                        queue.push_back(i);
                    }
                }
            }
            result.push(current.clone());
        }
        result
    }

    pub(super) fn slice(&self, g: &RealtimeGame, goals: &HashSet<Target>, end: Time) -> Slice<'_> {
        let horizon = ((end - g.now).ticks() / 5) as usize;
        let hard = horizon >= usize::from(g.safe_lock_steps);
        // Gravity changes after the wait ending a frame. Without hard
        // drop, even an instant shift at the deadline is too late to lock.
        let last = if hard {
            end
        } else {
            end - crate::Duration::from_subframes(1)
        };
        let mut peak = g.gravity;
        let mut first_slam = g.is_20g(true).then_some(0);
        let mut mandatory = None;
        let first = g.now.logic_frame_floor().max(crate::rules::GRAVITY_MARGIN) + 1;
        for frame in first..=last.logic_frame_floor() {
            let before = peak;
            crate::rules::finish_gravity_frame(&mut peak, frame);
            let here = ((frame * 50 - g.now.ticks()) / 5) as usize;
            if first_slam.is_none() && g.handling.instant(peak, true) {
                first_slam = Some(here);
            }
            if before < 20. && peak >= 20. {
                mandatory = Some(Mandatory {
                    first: here,
                    before: self.productive(g, goals, None),
                    charged: g
                        .game
                        .hold_used()
                        .then(|| self.productive(g, goals, Some(g.lowest_y))),
                });
            }
        }
        let sdf = f64::from(g.handling.sdf);
        let infinite = g.timing.sdf == 41;
        let free = first_slam.is_some();
        let goal = self
            .vertices
            .iter()
            .map(|v| goals.contains(&v.target))
            .collect::<Vec<_>>();
        let segments: [Segment; 10] = std::array::from_fn(|i| {
            let span = (i + 1) as f64 / 10.;
            let upper = |d: f64| ((d + 0.000003).min(40.) * f64::from(ROW)).ceil() as u32;
            let minimum = |d: f64| ((d - 0.000003).min(40.) * f64::from(ROW)) as u32;
            let soft = |gravity: f64| (gravity * span).max(0.05) * sdf;
            let natural = upper(peak * span);
            let min_travel = minimum(g.gravity.min(400.) * span);
            let base = soft(g.gravity);
            let min_soft = minimum(base);
            let soft = if infinite { natural } else { upper(soft(peak)) };
            let deviation = |lo: u32, hi: u32| {
                let grid = (lo + HALF_STEP) / TURN_STEP * TURN_STEP;
                lo.abs_diff(grid).max(hi.abs_diff(grid)).clamp(3, HALF_STEP)
            };
            Segment {
                natural,
                soft,
                min_travel,
                min_soft,
                // An airborne final step within .1 microcell of the next
                // row rounds up, then nudges past the integer. Keep the
                // wider min_soft margin for actual contact tests.
                soft_air_rows: (base + 0.0000001) as u32,
                drift: if hard && !infinite && !free {
                    deviation(min_travel, natural).max(deviation(min_soft, soft))
                } else {
                    HALF_STEP
                },
            }
        });
        // A restored snapshot need not have turns <= total. Grant the
        // excess even if no further acceleration has been charged.
        let excess = g
            .rotation_resets
            .saturating_sub(g.total_rotations.min(63) as u8)
            .min(33);
        let one_row = if infinite {
            peak <= 1.
        } else {
            peak.max(0.05) * sdf <= 1.
        };
        // For a single wait the masks below already check turns, resets
        // and expiry together. Use the full range for the phase bounds.
        let single = horizon == 1 && !self.boundary;
        let turns = if single {
            vec![vec![Some(63); self.vertices.len()]]
        } else {
            self.turn_limits(g, &goal, free, horizon)
        };
        let floors = if single && infinite {
            vec![vec![0; self.vertices.len()]]
        } else if infinite {
            let rows = (segments[0].natural + MAX_BOOST).div_ceil(ROW);
            self.reset_floor(g, free, horizon, rows as usize)
        } else {
            Vec::new()
        };
        // The intermediate row is probed even on a two-row advance,
        // provided a kick cannot shift the raw projection away from the
        // pose. A failed slam can stop early, so include plain shifts too.
        let covered = !self.boundary
            || g.gravity < 20.
                && ((g.falling_y - g.falling_y.round()).abs() > 64. * f64::EPSILON
                    || g.total_rotations > 30 && g.falling_y.fract() == 0.);
        // Overshooting support without a new low can force the wrong
        // lock. Entering this column may itself spend the last resets.
        // During safe lock reserve a beat after any intermediate landing.
        let capped = covered && g.lock_resets >= MAX_LOCK_RESETS;
        let intermediate =
            !self.boundary && !hard && horizon > 1 && segments[horizon - 2].min_soft > ROW;
        let restored =
            self.boundary && !free && horizon > 1 && g.lock_resets + 1 >= MAX_LOCK_RESETS;
        let forced_contact = if !infinite && (capped || intermediate || restored) {
            let floors = (capped || intermediate)
                .then(|| self.reset_floor(g, free, horizon, 40).pop().unwrap());
            let root = g.game.active();
            let imminent = expiring(g.lock_resets, g.locking);
            self.vertices
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let j = self.below(v).last().copied().unwrap_or(i);
                    if goal[j] {
                        return false;
                    }
                    let keeps = self.vertices[j].pose.0.y >= v.highest_low;
                    if keeps && floors.as_ref().is_some_and(|f| f[i] >= MAX_LOCK_RESETS) {
                        return true;
                    }
                    // A lowered first kick may bypass the ordinary graph.
                    // Until Hold or a new low, a different column or turn
                    // still costs a reset. An expiring timer survives even
                    // a record set during this last descent.
                    let (p, _, held) = v.pose;
                    restored
                        && held == g.game.hold_used()
                        && !v.may_recharge
                        && (imminent
                            || keeps
                                && (g.lock_resets >= MAX_LOCK_RESETS
                                    || p.x != root.x
                                    || p.rot != root.rot))
                })
                .collect()
        } else {
            Vec::new()
        };
        let forced_kick = vec![false; self.vertices.len()];
        // In a short safety window, reaching the target's height and
        // actually locking there can require two different cuts. At ten
        // rows per beat even a full frame with boost stays below the
        // 128-row bound for rounding in ApproachHeight.
        let natural =
            (g.safe_lock_steps > 1 && !infinite && !free && (peak / 10.).max(0.05) * sdf <= 10.)
                .then(|| {
                    let mut pending = VecDeque::new();
                    let mut approach = vec![
                        ApproachRows {
                            highest_target: i8::MIN,
                            rows: u8::MAX,
                            tapped: false,
                            contact: i8::MIN,
                        };
                        self.vertices.len()
                    ];
                    let speed = segments[0].soft + MAX_BOOST;
                    for (i, v) in self.vertices.iter().enumerate() {
                        if goal[i] && v.below.is_empty() {
                            approach[i].highest_target = v.pose.0.y;
                            approach[i].rows = 0;
                            pending.push_back(i);
                        } else if !hard
                            && let Some(&bottom) = self.below(v).last()
                            && goal[bottom]
                            && v.below.len() as u32 * ROW <= speed
                        {
                            approach[i].contact = self.vertices[bottom].pose.0.y;
                            pending.push_back(i);
                        }
                    }
                    // Propagate the highest reachable target and the fewest
                    // paid rows to any pose already at or below such a target.
                    while let Some(i) = pending.pop_front() {
                        let next = approach[i];
                        let v = &self.vertices[i];
                        let mut relax = |from: usize, rows: u8| {
                            let old = approach[from];
                            let dest = &mut approach[from];
                            dest.highest_target = old.highest_target.max(next.highest_target);
                            dest.rows = if self.vertices[from].pose.0.y <= dest.highest_target {
                                0
                            } else {
                                old.rows.min(next.rows.saturating_add(rows))
                            };
                            if rows == 0 {
                                dest.tapped |= next.tapped || goal[i] && v.below.is_empty();
                                dest.contact = old.contact.max(next.contact);
                            }
                            if *dest != old {
                                pending.push_back(from);
                            }
                        };
                        for from in v.above() {
                            relax(from, 1);
                        }
                        for &(from, edge) in &v.incoming {
                            if matches!(edge, Edge::Turn | Edge::Kick | Edge::Shift) {
                                relax(usize::from(from), 0);
                            }
                        }
                    }
                    let mut ready = [i8::MIN; 2];
                    let mut kick = [i8::MIN; 2];
                    for (v, route) in self.vertices.iter().zip(&approach) {
                        let (p, _, held) = v.pose;
                        let branch = usize::from(held);
                        if route.rows == 0 {
                            ready[branch] = ready[branch].max(p.y);
                        }
                        if v.controls.turns.iter().flatten().any(|r| r.state.y < p.y) {
                            kick[branch] = kick[branch].max(p.y);
                        }
                    }
                    // A cold timer needs a setup cut before the impact.
                    // A first new low on that cut leaves zero resets: it
                    // must either reach support again by a tap or enter
                    // a column from which the last wait can force contact.
                    let mut setup = Vec::new();
                    if !hard {
                        setup.push(
                            self.vertices
                                .iter()
                                .zip(&approach)
                                .map(|(v, a)| {
                                    if a.tapped || v.pose.0.y <= a.contact {
                                        Need::ANY
                                    } else {
                                        Need::NEVER
                                    }
                                })
                                .collect::<Vec<_>>(),
                        );
                        let step = Need {
                            fresh: speed,
                            immune: speed,
                            radius: HALF_STEP,
                        };
                        for left in 1..horizon {
                            // Grant the full per-beat distance even in an
                            // uncut fall. Only actual rows along this ray
                            // can lead into the following layer.
                            let prev = &setup[left - 1];
                            let mut cost = vec![Need::NEVER; self.len()];
                            for (i, v) in self.vertices.iter().enumerate() {
                                let mut need = prev[i].ascent(0, step, false);
                                for (n, &j) in self
                                    .below(v)
                                    .iter()
                                    .take(speed.div_ceil(ROW) as usize)
                                    .enumerate()
                                {
                                    if need == Need::ANY {
                                        break;
                                    }
                                    need.relax(prev[j].ascent(n as u32 + 1, step, false));
                                }
                                if need != Need::NEVER {
                                    cost[i] = need;
                                    pending.push_back(i);
                                }
                            }
                            self.close(&mut cost, false, false, &forced_kick, &mut pending);
                            // An earlier successful fall may have earned
                            // the record already. A kick alone cannot.
                            for (i, v) in self.vertices.iter().enumerate() {
                                if v.pose.0.y <= approach[i].highest_target {
                                    cost[i] = Need::ANY;
                                }
                            }
                            setup.push(cost);
                        }
                    }
                    // A swap starts cold. Grant a whole row of phase in
                    // the travel bound, then test the actual .96 spawn
                    // against every setup length before the final beat.
                    let hold_setup = g.game.branch_start(true).map(|spawn| {
                        let i = usize::from(self.index[1][phase_index(spawn, Spin::None)]);
                        let rows = u32::from(approach[i].rows.saturating_sub(1));
                        let beats = (rows * ROW).div_ceil(speed + ROW / 10) as usize;
                        if spawn.y <= approach[i].highest_target {
                            return beats;
                        }
                        let blocked = setup
                            .iter()
                            .take_while(|cost| cost[i].fresh > HOLD_PHASE)
                            .count();
                        beats.max(blocked)
                    });
                    // After a new low, keeping the old timer rules out
                    // taps and boost. With one beat left the clearance
                    // must be strictly below the uncharged distance.
                    // Include a full row of phase for the crossing.
                    let coast = (peak * (0.1 + f64::EPSILON)).max(0.05) * sdf;
                    Natural {
                        start_beat: (g.now.ticks() % 50 / 5) as usize,
                        last_coast: coast.ceil() as u32 * ROW,
                        approach,
                        setup,
                        hold_setup,
                        ready,
                        kick,
                    }
                });
        // A blocked boundary probe can lock above support. Once those
        // signatures are settled, all remaining exits have a geometric
        // contact. A new Hold branch always starts at a regular height.
        let boundary_filter = self.boundary
            && (self.open_start && !free
                || !g.game.hold_used() && goals.iter().all(|key| key.0)
                || !hard
                    && covered
                    && goals.iter().all(|key| {
                        self.vertices
                            .iter()
                            .any(|v| v.below.is_empty() && v.target == *key)
                    }));
        let mut terminal = vec![Need::NEVER; self.vertices.len()];
        let mut hold_only = vec![hard && !self.boundary];
        // Keep the shortened prefix on one branch with regular falls.
        // A fall crossing a row always enters the plain Spin vertex.
        let mut buried = hard && g.game.hold_used() && !self.boundary && !free;
        let mut queue = VecDeque::new();
        let highest = if hard {
            for (i, &hit) in goal.iter().enumerate() {
                if hit {
                    terminal[i] = Need::ANY;
                    hold_only[0] &= self.vertices[i].pose.2;
                    buried &= self.vertices[i].above().next().is_none();
                    queue.push_back(i);
                }
            }
            // A one-beat window has a single possible terminal clock.
            // Crossing into natural 20G removes the unslammed shifts.
            self.close(
                &mut terminal,
                free,
                horizon == 1 && peak >= 20.,
                &forced_kick,
                &mut queue,
            )
        } else {
            i8::MIN
        };
        // Before the first positive segment, whole-row slams preserve
        // the fraction to rounding precision. Kicks can restart at .1,
        // and a replacement starts at .96. Later cuts may have any phase.
        let phase = ((g.falling_y - g.falling_y.floor()) * f64::from(ROW)) as u32;
        let initial = [false, true].map(|held| {
            if held && !g.game.hold_used() {
                // Hold starts on a fresh phase even if the previous
                // piece was restored exactly at a row boundary.
                ROW / 10
            } else if self.boundary {
                0
            } else if g.total_rotations > 30 {
                phase
            } else {
                phase.min(ROW / 10)
            }
        });
        Slice {
            graph: self,
            last: self.last_turns(g, peak, &goal, &terminal),
            natural,
            mandatory,
            levels: vec![Level::new(terminal, 0, highest)],
            hold_only,
            active: turns
                .last()
                .unwrap()
                .iter()
                .enumerate()
                .filter_map(|(i, cap)| cap.map(|_| i))
                .collect(),
            turns,
            floors,
            forced_contact,
            pressure: if hard {
                Vec::new()
            } else {
                self.pressure(g, peak, &goal, first_slam, &segments[..horizon])
            },
            boundary_filter,
            goal,
            segments,
            initial,
            total: g.total_rotations,
            excess,
            first_slam,
            hard,
            buried,
            one_row,
            forced_kick,
            queue,
            shared: 0,
        }
    }
}

impl Slice<'_> {
    // Levels after the opening, the last reset-floor change and the
    // activation of instant shifts depend only on time remaining.
    fn prefix(&self) -> usize {
        self.floors
            .len()
            .saturating_sub(1)
            .max(self.first_slam.unwrap_or(0))
            .max(1)
    }
    pub(super) fn next(
        &mut self,
        first: usize,
        end: usize,
        possible: impl Fn(&Self, usize) -> bool,
    ) -> Option<usize> {
        let prefix = self.prefix();
        for cut in first..=end {
            self.levels.truncate(self.shared + 1);
            self.hold_only.truncate(self.shared + 1);
            if cut < end {
                for _ in self.shared..cut {
                    self.extend(prefix);
                }
                self.shared = cut;
                if !possible(self, cut) {
                    continue;
                }
            }
            self.through(cut);
            if possible(self, cut) {
                return Some(cut);
            }
        }
        None
    }

    pub(super) fn through(&mut self, cut: usize) {
        // An optimistic layer still works earlier if every drop that
        // improved its labels remains legal. Keep the whole suffix up
        // to the first such dependency; the opening is always distinct.
        let prefix = self.prefix();
        let settled = cut.saturating_sub(prefix);
        self.shared = self.shared.min(cut.saturating_sub(1));
        for left in settled + 1..=self.shared {
            if self.levels[left].min_elapsed > cut - left {
                self.shared = left - 1;
                break;
            }
        }
        self.levels.truncate(self.shared + 1);
        self.hold_only.truncate(self.shared + 1);
        for elapsed in (0..cut - self.shared).rev() {
            self.extend(elapsed);
        }
        self.shared = self.shared.max(settled);
    }

    // In the interior of a row, waits subtract a constant and taps
    // propagate minima. If an entire frame of inputs has translated
    // by the same amount, so does the next level, until a gate changes.
    fn drift(&self) -> u32 {
        let n = self.levels.len();
        let frame = self.segments.len();
        if n < self.turns.len() + frame || !n.is_multiple_of(frame) {
            return 0;
        }
        let delta = self.segments[0].soft;
        let travel = self.segments[frame - 1].soft;
        let bottom = travel.max(KICK_PHASE);
        let top = ROW.saturating_sub(travel).min(HOLD_PHASE);
        let mut limit = ROW;
        let last = &self.levels[n - 1];
        let history = &self.levels[n - 1 - frame..n - 1];
        for (i, &cap) in self.turns.last().unwrap().iter().enumerate() {
            let need = last.get(i);
            if need != Need::ANY && cap.is_some_and(|c| c > 30) {
                return 0;
            }
            // A positive-row descent from a moving label is impossible;
            // one from ANY costs at least ROW-travel and cannot win.
            // Neither kicks nor Hold cross a threshold in this band.
            let moves = need != Need::ANY && need != Need::NEVER;
            if moves {
                if need.fresh <= bottom || need.immune >= top.saturating_sub(frame as u32 * delta) {
                    return 0;
                }
                limit = limit.min(need.fresh - bottom - 1);
            }
            let mut expected = need;
            for row in history.iter().rev() {
                if moves {
                    expected.fresh += delta;
                    expected.immune += delta;
                }
                if row.get(i) != expected {
                    return 0;
                }
            }
        }
        limit
    }

    fn extend(&mut self, elapsed: usize) {
        let left = self.levels.len();
        let graph = self.graph;
        let turns = &self.turns;
        let floors = &self.floors;
        let caps = &turns[left.min(turns.len() - 1)];
        // Once turn limits stop changing, a one-beat relaxation that
        // may stay in this row preserves every previous bound. That row
        // is already closed under taps; propagate only improvements.
        let phases = if elapsed == 0 { self.initial } else { [0; 2] };
        let activation = self.first_slam.filter(|&first| elapsed >= first);
        let instant = activation.is_some();
        let carry = left > 1
            && left >= turns.len()
            && (instant || self.first_slam.is_none())
            && self.segments[0].min_travel + phases[0].max(phases[1]) < ROW;
        let previous = &self.levels[left - 1];
        if carry && elapsed >= self.prefix() {
            let shift = previous.shift + self.segments[0].soft;
            let limit = if previous.shift == 0 {
                self.drift()
            } else {
                previous.limit
            };
            if shift <= limit {
                self.levels.push(Level {
                    base: previous.base.clone(),
                    highest: previous.highest,
                    shift,
                    limit,
                    min_elapsed: self.prefix(),
                });
                self.hold_only.push(self.hold_only[left - 1]);
                return;
            }
        }
        let mut cost = if carry {
            previous.materialize()
        } else {
            vec![Need::NEVER; graph.vertices.len()]
        };
        let mut hold_only = !graph.boundary;
        // A level using slams may move earlier only as far as the
        // activation cut, even after its reset floors have stabilised.
        let mut min_elapsed = activation.unwrap_or(0).max(1);
        for &i in &self.active {
            let Some(cap) = caps[i] else { continue };
            let v = &graph.vertices[i];
            if carry && previous.get(i) == Need::ANY {
                hold_only &= v.pose.2;
                continue;
            }
            self.forced_kick[i] = !graph.boundary
                && !v.may_recharge
                && self.total.saturating_add(u64::from(cap)) <= 30;
            // When a frame can cross only one row and both ends
            // remain airborne, one-beat bounds cover the whole
            // interval. Keep every cut into support: the residue of
            // an uncut fraction cannot accumulate after contact.
            let below = graph.below(v);
            let mut spans = if below.is_empty() || below.len() > 1 && self.one_row && cap <= 30 {
                1
            } else {
                left.min(10)
            };
            let phase = phases[v.pose.2 as usize];
            let max_boost = u32::from(cap.saturating_sub(30)) * TURN_STEP;
            if !self.hard {
                // A natural finish gets more range with a longer wait.
                // Check the longest span once, before looking for exits.
                let hit = self.goal[below.last().copied().unwrap_or(i)];
                let reach = self.segments[spans - 1].soft + spans as u32 * max_boost;
                if hit && (!floors.is_empty() || below.len() as u32 * ROW <= reach) {
                    cost[i] = Need::ANY;
                    spans = 0;
                } else {
                    // No hard drop: the terminal layer has no exits.
                    spans = spans.min(left - 1);
                }
            }
            for dt in 1..=spans {
                let prev = &self.levels[left - dt];
                let segment = &self.segments[dt - 1];
                let farthest = segment.soft + dt as u32 * max_boost;
                let rows = 1 + (farthest / ROW) as usize;
                // With finite soft drop the whole ray may end above
                // every exit, even after granting maximum acceleration.
                if floors.is_empty() && v.pose.0.y.saturating_sub(prev.highest) > rows as i8 {
                    continue;
                }
                if prev.get(i) == Need::ANY {
                    cost[i] = Need::ANY;
                    break;
                }
                let after = &turns[(left - dt).min(turns.len() - 1)];
                // A descent that cannot set a new low must carry its
                // acceleration into this particular exit. A looser cap
                // on another route from i cannot speed up this one.
                let min_rows = ((segment.min_travel + phase) / ROW) as usize;
                let soft_rows = ((segment.min_soft + phase) / ROW) as usize;
                let unit = dt as u32 * TURN_STEP;
                let mut admit = |j: usize, rows: usize| {
                    let contact = rows == below.len();
                    let exit = prev.get(j);
                    if exit == Need::NEVER || !contact && rows < min_rows {
                        return;
                    }
                    let stop = contact && self.forced_contact.get(i) == Some(&true);
                    let clearance = rows as u32 * ROW;
                    if stop && segment.min_travel > clearance {
                        return;
                    }
                    let base = if (contact
                        || rows >= soft_rows
                            && (rows == 0 || rows >= segment.soft_air_rows as usize))
                        && !(stop && segment.min_soft > clearance)
                    {
                        segment.soft
                    } else {
                        segment.natural
                    };
                    let Some(limit) = after[j] else { return };
                    let keep = graph.vertices[j].pose.0.y >= v.highest_low;
                    let charge = if keep { cap.min(limit) } else { cap };
                    let boost = charge.saturating_sub(30);
                    let step = Need {
                        fresh: base + u32::from(self.excess.min(boost)) * unit,
                        immune: base + u32::from(boost) * unit,
                        radius: segment.drift,
                    };
                    cost[i].relax(exit.ascent(rows as u32, step, contact));
                };
                admit(i, 0);
                for (k, &j) in below.iter().take(rows).enumerate() {
                    admit(j, k + 1);
                }
                if !floors.is_empty()
                    && let Some(&j) = below.last()
                {
                    if graph.vertices[j].pose.0.y < v.highest_low || self.goal[j] {
                        cost[i].relax(prev.get(j));
                    } else if floors[elapsed.min(floors.len() - 1)][i] < MAX_LOCK_RESETS
                        && cost[i].relax(prev.get(j))
                    {
                        // Floors only decrease. Earlier cuts can omit a
                        // drop that didn't improve either lane without
                        // changing the closure or the Hold-only flag.
                        while min_elapsed < elapsed.min(floors.len() - 1)
                            && floors[min_elapsed][i] >= MAX_LOCK_RESETS
                        {
                            min_elapsed += 1;
                        }
                    }
                }
                if cost[i] == Need::ANY {
                    break;
                }
            }
            // Only departures of waits constrain whether Hold is required
            // at this cut. Their same-time predecessors need not be held.
            if cost[i] != Need::NEVER {
                hold_only &= v.pose.2;
                if !carry || cost[i] != previous.get(i) {
                    self.queue.push_back(i);
                }
            }
        }
        let mut highest = graph.close(
            &mut cost,
            instant,
            false,
            &self.forced_kick,
            &mut self.queue,
        );
        if carry {
            highest = highest.max(previous.highest);
        }
        self.hold_only.push(hold_only);
        self.levels.push(Level::new(cost, min_elapsed, highest));
    }

    pub(super) fn can_charge(&self, turns: u8) -> bool {
        let last = (self.levels.len() - 1).min(self.turns.len() - 1);
        self.graph.boundary || self.turns[last][0].is_some_and(|limit| turns <= limit)
    }

    // This gate depends on the physical arrival time, not on which
    // deadline the shared suffix is currently testing.
    fn can_finish(&self, i: usize, here: usize, b: Body) -> bool {
        self.mandatory.as_ref().is_none_or(|m| {
            m.before[i] <= m.first.saturating_sub(here)
                && (here < m.first
                    || b.resets < MAX_LOCK_RESETS
                    || b.turns < 63
                    || m.charged.as_ref().is_none_or(|cost| cost[i] == 0))
        })
    }

    // At the horizon a live piece must still have some continuation.
    // Allow all future slams and propagate turn limits to a fixed point:
    // surviving in a loop at a speed that misses every exit is irrelevant.
    pub(super) fn productive(&self, g: &RealtimeGame) -> impl Fn(Body, usize) -> bool + '_ {
        let caps = self
            .graph
            .turn_limits(g, &self.goal, true, usize::MAX)
            .pop()
            .unwrap();
        move |b, here| {
            self.graph.vertex_of(b).is_none_or(|i| {
                caps[i].is_some_and(|cap| b.turns <= cap) && self.can_finish(i, here, b)
            })
        }
    }

    // A rejected cut delays the whole continuation by at least one
    // beat. Each successor inherits this bound. Two probes per edge
    // suffice regardless of the width of the window.
    pub(super) fn earliest(&self, b: Body, here: usize, bound: usize) -> Option<usize> {
        let cut = bound.max(here);
        let last = self.levels.len() - 1;
        if self.allows(b, here, cut) {
            Some(cut)
        } else if cut < last && self.allows(b, here, last) {
            Some(cut + 1)
        } else {
            None
        }
    }

    pub(super) fn allows(&self, b: Body, here: usize, cut: usize) -> bool {
        let boundary = self.graph.boundary && !b.regular();
        if boundary && !self.boundary_filter {
            return true;
        }
        let Some(i) = self.graph.index_of(b) else {
            return true;
        };
        let remaining = cut - here;
        if !self.hard && !self.pressure[remaining][i].allows(b, remaining) {
            return false;
        }
        if boundary {
            // Use only reachability on the open starting row, not its
            // raw phase. With only replacement goals left, all original
            // poses have the same Hold and HoldSlam exits.
            return !self.hard || self.levels[remaining].get(i) != Need::NEVER;
        }
        if !self.can_finish(i, here, b)
            || self.turns[remaining.min(self.turns.len() - 1)][i].is_none_or(|cap| b.turns > cap)
        {
            return false;
        }
        if remaining == 1 && !self.last.allows(i, b) {
            return false;
        }
        // A long wait spends only one safety step. If hard drop stays
        // closed and no goal has a vertical predecessor, the last wait
        // must start on the target itself. Reserve a beat to lock there.
        let reserve = self.buried && remaining < usize::from(b.safe);
        let need = self.levels[remaining.saturating_sub(usize::from(reserve))].get(i);
        let mut min = if b.total > 30 {
            need.immune
        } else {
            need.fresh
        };
        if remaining < usize::from(b.safe)
            && let Some(natural) = &self.natural
            && (b.held || natural.hold_setup.is_none_or(|needed| remaining <= needed))
        {
            let beats = remaining as u32;
            let charged = self.segments[0].soft + MAX_BOOST;
            let route = natural.approach[i];
            // A new low clears the counters. If contact needs another
            // successful tap at a low reset count, that tap also clears
            // the timer. In either case reserve the last wait for lock.
            let coast = self.segments[0].soft + u32::from(b.turns.saturating_sub(30)) * TURN_STEP;
            let branch = usize::from(b.held);
            // Above every downward kick the first new low needs a
            // fall. The next successful tap clears the old timer.
            // Only the crossing can carry boost below that low, and
            // the entire segment has to fit within one frame.
            let mut pressure_only = b.timer_cold(remaining);
            if !pressure_only && remaining > 0 && b.pose.y >= b.low && b.low > natural.kick[branch]
            {
                let first = remaining.min(10 - (natural.start_beat + here) % 10);
                let longest = first.max(remaining - first);
                let boosted = |dt: usize| self.segments[dt - 1].soft + dt as u32 * MAX_BOOST;
                // Immediate contact has to overshoot support. Otherwise
                // grant a row of phase and coast, but exclude airborne
                // time from the timer (Approach.Embargo.crossing).
                let mut travel = boosted(longest);
                for dt in 1..=longest.min(remaining - 1) {
                    let rest = remaining - dt;
                    if b.timer_cold(rest) {
                        break;
                    }
                    let coast = if rest == 1 {
                        natural.last_coast
                    } else {
                        rest as u32 * self.segments[0].soft + ROW
                    };
                    travel = travel.max(boosted(dt) + coast);
                }
                pressure_only = (i32::from(b.low) - i32::from(route.highest_target)) * ROW as i32
                    > travel as i32;
            }
            if pressure_only
                && b.low.min(b.pose.y) > route.highest_target
                && remaining != 0
                && let Some(setup) = natural.setup.get(remaining - 1)
            {
                let entry = setup[i];
                min = min.max(if b.total > 30 {
                    entry.immune
                } else {
                    entry.fresh
                });
            }
            let early = b.low > route.highest_target
                && (pressure_only
                    || b.resets + 1 < MAX_LOCK_RESETS
                        && (self.one_row && b.turns <= 30
                            || u32::from(self.graph.vertices[i].controls.clearance) * ROW
                                > ROW + beats * coast));
            // When local turns are covered by the lifetime count, any
            // wait that leaves a kick reset available had no boost.
            // Its unused speed covers the next .1 reset. Only a
            // restored surplus can earn both on the same segment.
            let tight = b.total > 30 || b.turns <= b.total;
            let rate = if tight { charged } else { charged + ROW / 10 };
            let n = beats.saturating_sub(u32::from(early));
            let travel = n * rate;
            let distance = (u32::from(route.rows) * ROW).saturating_sub(travel);

            // A zero-row approach cannot first become available by
            // tapping: its predecessors would already have zero cost.
            // Either fall to that band or reach the first downward kick
            // with at least one positive segment still to spend.
            let debt = |height: i8, budget| {
                let rows = (i32::from(b.pose.y) - i32::from(height)).max(0) as u32;
                (rows * ROW).saturating_sub(budget)
            };
            let direct = debt(natural.ready[branch], travel);
            let kicked = debt(natural.kick[branch], n.saturating_sub(1) * rate);
            let required = distance.max(direct.min(kicked));
            // The opening kick can supply .1 before the first wait.
            if !tight || b.total > 30 || required > KICK_PHASE {
                min = min.max(required);
            }
        }
        let y = f64::from_bits(b.y);
        let phase = (y - y.floor()) * f64::from(ROW);
        if b.total > 30
            && self.hard
            && self.floors.is_empty()
            && self.first_slam.is_none()
            && need.radius < HALF_STEP
        {
            let grid = (phase / f64::from(TURN_STEP)).round() * f64::from(TURN_STEP);
            if (phase - grid).abs() > f64::from(need.radius) + 2. {
                return false;
            }
        }
        min == 0 || (min != IMPOSSIBLE && phase + 2. >= f64::from(min))
    }
}
