//! Work backwards from unsettled signatures before expanding full physical
//! states. Each label is a necessary subrow height, not a proposed action.
//! The two lanes distinguish paths which can still reset a kick to .1 from
//! those that have already spent more than 30 rotations. A boosted flight
//! usually leaves only the second lane available.
use super::{
    Body, CollisionMap, HashSet, PieceState, RealtimeGame, Spin, Target, Time, output_key,
};
use crate::movegen::timed::{PHASE_SLOTS, phase_index};
use crate::realtime::{LOCK_DELAY_FRAMES, MAX_LOCK_RESETS};
use std::collections::VecDeque;

const ROW: u32 = 1_000_000;
const IMPOSSIBLE: u32 = u32::MAX;

// The smallest legal segment spans one beat. SDF infinity substitutes
// 400 G for base gravity; finite soft drop cannot slow the piece.
fn minimum_travel(gravity: f64, turns: u8) -> f64 {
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
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Need {
    fresh: u32,
    immune: u32,
}

impl Need {
    const NEVER: Self = Self {
        fresh: IMPOSSIBLE,
        immune: IMPOSSIBLE,
    };
    const ANY: Self = Self {
        fresh: 0,
        immune: 0,
    };

    fn relax(&mut self, alt: Self) -> bool {
        let old = *self;
        self.fresh = self.fresh.min(alt.fresh).min(alt.immune);
        self.immune = self.immune.min(alt.immune);
        *self != old
    }

    fn before(self, via: Edge, must_reset: bool) -> Self {
        match via {
            Edge::Turn | Edge::Shift | Edge::Slam => self,
            Edge::Kick if self.fresh <= 100_002 => Self { fresh: 0, ..self },
            Edge::Kick if must_reset => Self::NEVER,
            Edge::Kick => self,
            Edge::Hold | Edge::HoldSlam if self.fresh <= 960_002 => Self::ANY,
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
        Self {
            fresh: start(self.fresh, speed.fresh),
            immune: start(self.immune, speed.immune),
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

type Pose = (PieceState, Spin, bool);

#[derive(Clone, Copy)]
struct Approach {
    low: i8,
    turns: u8,
    resets: u8,
    phase: u32,
}

impl Approach {
    fn fresh(low: i8, phase: u32) -> Self {
        Self {
            low,
            phase,
            turns: 0,
            resets: 0,
        }
    }

    // In the time-independent relaxation only minimum speed constrains
    // a continuation. Smaller progress and fewer counters can only help.
    fn dominates(self, other: Self) -> bool {
        self.low >= other.low
            && self.turns <= other.turns
            && self.resets <= other.resets
            && self.phase <= other.phase
    }
}

struct Vertex {
    pose: Pose,
    incoming: Vec<(usize, Edge)>,
    below: Vec<usize>,
    target: Target,
    highest_low: i8,
    may_recharge: bool,
}

pub(super) struct Graph {
    vertices: Vec<Vertex>,
    // Before the first lock each Hold flag identifies exactly one piece.
    index: Box<[[u16; PHASE_SLOTS]; 2]>,
    boundary: bool,
}

impl Graph {
    fn vertex(&mut self, pose: Pose) -> usize {
        let slot = &mut self.index[pose.2 as usize][phase_index(pose.0, pose.1)];
        if *slot == u16::MAX {
            *slot = self.vertices.len() as u16;
            self.vertices.push(Vertex {
                pose,
                incoming: Vec::new(),
                below: Vec::new(),
                target: (pose.2, output_key(&pose.0, pose.1)),
                highest_low: i8::MAX,
                may_recharge: false,
            });
        }
        usize::from(*slot)
    }

    fn link(&mut self, from: usize, to: Pose, via: Edge) {
        let j = self.vertex(to);
        self.vertices[j].incoming.push((from, via));
    }

    // An early natural lock needs 15 resets, including *after* the last
    // step into the target. Give every pose its lowest reachable history
    // and its highest count, even if the two came from different paths.
    fn reset_ceiling(&self, g: &RealtimeGame) -> Vec<u8> {
        let mut low = vec![i16::MAX; self.vertices.len()];
        let mut resets = vec![0; self.vertices.len()];
        low[0] = i16::from(g.lowest_y);
        resets[0] = g.lock_resets.min(MAX_LOCK_RESETS);
        let mut changed = true;
        while changed {
            changed = false;
            for (i, v) in self.vertices.iter().enumerate() {
                let y = i16::from(v.pose.0.y);
                for &(src, edge) in &v.incoming {
                    if low[src] == i16::MAX {
                        continue;
                    }
                    let (bound, count) = if matches!(edge, Edge::Hold | Edge::HoldSlam)
                        || matches!(edge, Edge::Slam)
                            && i16::from(self.vertices[src].pose.0.y) > y
                            && y < low[src]
                    {
                        (y, 0)
                    } else {
                        (low[src], (resets[src] + 1).min(MAX_LOCK_RESETS))
                    };
                    changed |= bound < low[i] || count > resets[i];
                    low[i] = low[i].min(bound);
                    resets[i] = resets[i].max(count);
                }
                if low[i] == i16::MAX || v.below.is_empty() {
                    continue;
                }
                // A downward kick followed by a fractional fall may set
                // a new low without crossing another integer row.
                if y < low[i] {
                    low[i] = y;
                    changed = true;
                }
                for &j in &v.below {
                    let lower = i16::from(self.vertices[j].pose.0.y);
                    let count = if lower < low[i] { 0 } else { resets[i] };
                    let bound = lower.min(low[i]);
                    changed |= bound < low[j] || count > resets[j];
                    low[j] = low[j].min(bound);
                    resets[j] = resets[j].max(count);
                }
            }
        }
        resets
    }

    fn close(
        &self,
        costs: &mut [Need],
        instant: bool,
        mandatory: bool,
        forced_kick: &[bool],
    ) -> bool {
        let mut queue = VecDeque::new();
        // Before closing under taps these are exactly the places where
        // time can advance, or a requested lock can end this cut.
        let mut hold_only = !self.boundary;
        for (i, c) in costs.iter().enumerate() {
            if *c != Need::NEVER {
                hold_only &= self.vertices[i].pose.2;
                queue.push_back(i);
            }
        }
        while let Some(to) = queue.pop_front() {
            for &(from, edge) in &self.vertices[to].incoming {
                if !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                    || mandatory && matches!(edge, Edge::Shift | Edge::Hold)
                {
                    continue;
                }
                let need = costs[to].before(edge, forced_kick[from]);
                if costs[from].relax(need) {
                    queue.push_back(from);
                }
            }
        }
        hold_only
    }
}

pub(super) struct Slice<'a> {
    pub(super) graph: &'a Graph,
    levels: Vec<Vec<Need>>,
    pub(super) hold_only: Vec<bool>,
    turns: Vec<Vec<Option<u8>>>,
}

impl Graph {
    pub(super) fn new(g: &RealtimeGame) -> Self {
        let board = g.game.board();
        let mandatory = g.gravity >= 20.;
        let swap = g.game.branch_start(true);
        let current = g.game.active();
        let initial_hold = g.game.hold_used();
        let map = CollisionMap::new(board, current.piece);
        let replacement = swap.map(|s| CollisionMap::new(board, s.piece));
        let mut graph = Graph {
            vertices: Vec::new(),
            index: Box::new([[u16::MAX; PHASE_SLOTS]; 2]),
            boundary: !Body::read(g, initial_hold).regular(),
        };
        graph.vertex((current, g.spin, initial_hold));
        let mut i = 0;
        while i < graph.vertices.len() {
            let (p, spin, held) = graph.vertices[i].pose;
            let m = if held && !initial_hold {
                replacement.as_ref().unwrap()
            } else {
                &map
            };
            let rest = PieceState {
                y: m.drop_y(&p),
                ..p
            };
            graph.vertices[i].target = (held, output_key(&rest, spin));
            let mut side = |q: PieceState, m: &CollisionMap, used: bool, via: Edge| {
                if !mandatory {
                    graph.link(i, (q, Spin::None, used), via);
                }
                let via = if matches!(via, Edge::Hold) {
                    Edge::HoldSlam
                } else {
                    Edge::Slam
                };
                graph.link(
                    i,
                    (
                        PieceState {
                            y: m.drop_y(&q),
                            ..q
                        },
                        Spin::None,
                        used,
                    ),
                    via,
                );
            };
            if !held && let Some(q) = swap {
                side(q, replacement.as_ref().unwrap(), true, Edge::Hold);
            }
            for dx in [-1, 1] {
                let q = p.offset(dx, 0);
                if !m.collides(&q) {
                    side(q, m, held, Edge::Shift);
                }
            }
            for d in 1..4 {
                if let Some(r) = m.rotate(board, p, (p.rot + d) % 4) {
                    graph.link(
                        i,
                        (r.state, r.spin, held),
                        if r.test > 1 { Edge::Kick } else { Edge::Turn },
                    );
                }
            }
            for dy in 1..=p.y - rest.y {
                let j = graph.vertex((p.offset(0, -dy), Spin::None, held));
                graph.vertices[i].below.push(j);
            }
            i += 1;
        }

        graph
    }

    // Overapproximate all future cuts, including future instant shifts.
    // Gravity never decreases. An airborne decision must cross at least
    // floor(g/10) rows; a shorter drop can only end on support.
    pub(super) fn reachable(&mut self, g: &RealtimeGame) -> HashSet<Target> {
        let mut outgoing = vec![Vec::new(); self.vertices.len()];
        for (i, v) in self.vertices.iter().enumerate() {
            for &(from, edge) in &v.incoming {
                outgoing[from].push((i, edge));
            }
        }
        let mut possible = HashSet::new();
        let mut seen = vec![Vec::<Approach>::new(); self.vertices.len()];
        let initial = Approach {
            low: g.lowest_y,
            turns: g.rotation_resets,
            resets: g.lock_resets.min(MAX_LOCK_RESETS),
            phase: ((g.falling_y - g.falling_y.floor()) * f64::from(ROW) - 2.) as u32,
        };
        let mut work = VecDeque::from([(0usize, initial)]);
        while let Some((i, a)) = work.pop_front() {
            if seen[i].iter().any(|old| old.dominates(a)) {
                continue;
            }
            seen[i].retain(|&old| !a.dominates(old));
            seen[i].push(a);
            let v = &self.vertices[i];
            possible.insert(v.target);
            let p = v.pose.0;
            for &(j, edge) in &outgoing[i] {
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
                work.push_back((j, moved));
            }
            if p.y < a.low && !v.below.is_empty() {
                work.push_back((i, Approach::fresh(p.y, a.phase)));
            }
            // A later input can never choose a slower positive segment.
            // Leave room for rounding and allow any phase after a descent.
            let travel = minimum_travel(g.gravity, a.turns);
            let minimum = (travel * f64::from(ROW) - 2.) as u32;
            for &j in &v.below {
                let q = &self.vertices[j];
                let y = q.pose.0.y;
                let rows = (p.y - y) as u32;
                if !q.below.is_empty()
                    && (rows < travel.floor() as u32 || (rows + 1) * ROW < minimum + a.phase)
                {
                    continue;
                }
                if y < a.low {
                    work.push_back((j, Approach::fresh(y, 0)));
                } else if q.below.is_empty() && a.resets >= MAX_LOCK_RESETS && minimum > rows * ROW
                {
                    possible.insert(q.target);
                } else {
                    work.push_back((j, Approach { phase: 0, ..a }));
                }
            }
        }
        for (v, labels) in self.vertices.iter_mut().zip(seen) {
            if let Some(h) = labels.iter().map(|a| a.low).max() {
                v.highest_low = h;
            }
        }
        // If any path can erase the local charge without losing total
        // rotations, later kicks may be immune even at low local charge.
        let mut queue = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if v.pose.0.y < v.highest_low && !v.below.is_empty() {
                queue.push_back(i);
            }
            for &j in &v.below {
                if self.vertices[j].pose.0.y < v.highest_low {
                    queue.push_back(j);
                }
            }
            for &(j, e) in &outgoing[i] {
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
            queue.extend(self.vertices[i].below.iter().copied());
            queue.extend(
                outgoing[i]
                    .iter()
                    .filter_map(|&(j, e)| (!matches!(e, Edge::Hold | Edge::HoldSlam)).then_some(j)),
            );
        }
        possible
    }

    // After a successful fall the rounded height is regular. From that
    // point on, every move from a graph vertex stays in this graph. A
    // skipped obstacle can also leave the piece in a different component:
    // until it joins the graph keep the full state and apply no labels.
    fn vertex_of(&self, b: Body) -> Option<usize> {
        if self.boundary && !b.regular() {
            return None;
        }
        let i = self.index[b.held as usize][phase_index(b.pose, b.spin)];
        (i != u16::MAX).then_some(usize::from(i))
    }

    pub(super) fn clearance(&self, b: Body) -> Option<u8> {
        self.vertex_of(b)
            .map(|i| self.vertices[i].below.len() as u8)
    }

    // Co-reachability with time and all counter restrictions removed.
    // Immediate taps plus a single free row span every possible movement.
    pub(super) fn productive(&self, goals: &HashSet<Target>) -> impl Fn(Body) -> bool + '_ {
        let mut can = vec![false; self.vertices.len()];
        let mut rising = vec![Vec::new(); self.vertices.len()];
        let mut pending = Vec::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if goals.contains(&v.target) {
                pending.push(i);
            }
            if let Some(&below) = v.below.first() {
                rising[below].push(i);
            }
        }
        while let Some(i) = pending.pop() {
            if can[i] {
                continue;
            }
            can[i] = true;
            pending.extend(self.vertices[i].incoming.iter().map(|&(src, _)| src));
            pending.extend_from_slice(&rising[i]);
        }
        move |b| self.vertex_of(b).is_none_or(|i| can[i])
    }

    // Maximal rotation count still compatible with *some* route to a
    // requested output. A one-row gate spends the spare turns available
    // to the entire climb before it. A possible new low cancels that debt.
    fn turn_limits(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        instant: bool,
        horizon: usize,
    ) -> Vec<Vec<Option<u8>>> {
        let force = i16::from(
            (MAX_LOCK_RESETS..=51)
                .find(|&n| minimum_travel(g.gravity, n) > 1.000002)
                .unwrap(),
        );
        let mut cap = goal
            .iter()
            .map(|&hit| if hit { 63i16 } else { -1 })
            .collect::<Vec<_>>();
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let mut result = Vec::new();
        for left in 0..=horizon {
            if left != 0 {
                let prev = cap.clone();
                for (i, v) in self.vertices.iter().enumerate() {
                    for &j in &v.below {
                        if prev[j] < 0 {
                            continue;
                        }
                        let bound = if self.vertices[j].pose.0.y < v.highest_low || goal[j] {
                            63
                        } else if v.below.len() == 1 {
                            prev[j].min(force - 1)
                        } else {
                            prev[j]
                        };
                        cap[i] = cap[i].max(bound);
                    }
                }
                // No new descent improved any limit: later layers reuse
                // this fixed point, regardless of how long a wait is.
                if prev == cap {
                    break;
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (i, v) in self.vertices.iter().enumerate() {
                    let y = v.pose.0.y;
                    if cap[i] < 0 {
                        continue;
                    }
                    if y < v.highest_low && !v.below.is_empty() && cap[i] < 63 {
                        cap[i] = 63;
                        changed = true;
                    }
                    for &(src, edge) in &v.incoming {
                        if !instant && matches!(edge, Edge::Slam | Edge::HoldSlam) {
                            continue;
                        }
                        let p = &self.vertices[src];
                        let bound = if matches!(edge, Edge::Hold | Edge::HoldSlam)
                            || matches!(edge, Edge::Slam) && y < p.pose.0.y && y < p.highest_low
                        {
                            63
                        } else if matches!(edge, Edge::Turn | Edge::Kick) && cap[i] < 63 {
                            cap[i] - 1
                        } else {
                            cap[i]
                        };
                        if bound > cap[src] {
                            cap[src] = bound;
                            changed = true;
                        }
                    }
                }
            }
            // A negative limit rules out even a fresh arrival: the
            // remaining turns alone force a lock before any possible
            // new low. Extra charge in the snapshot cannot help there.
            result.push(
                cap.iter()
                    .map(|&v| (v >= 0).then(|| (v as u8 + excess).min(63)))
                    .collect(),
            );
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
        current[0] = g.lock_resets.min(CAP);
        let mut result: Vec<Vec<u8>> = Vec::new();
        for elapsed in 0..=horizon {
            if elapsed > 0 {
                let prev = result.last().unwrap();
                for (i, v) in self.vertices.iter().enumerate() {
                    let count = prev[i];
                    if count == u8::MAX {
                        continue;
                    }
                    if v.pose.0.y < v.highest_low && !v.below.is_empty() {
                        current[i] = 0;
                    }
                    for (k, &j) in v.below.iter().enumerate() {
                        if k >= rows && k + 1 != v.below.len() {
                            continue;
                        }
                        let n = if self.vertices[j].pose.0.y < v.highest_low {
                            0
                        } else {
                            count
                        };
                        current[j] = current[j].min(n);
                    }
                }
                if *prev == current {
                    break;
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (i, v) in self.vertices.iter().enumerate() {
                    for &(from, e) in &v.incoming {
                        if current[from] == u8::MAX
                            || !instant && matches!(e, Edge::Slam | Edge::HoldSlam)
                        {
                            continue;
                        }
                        let u = &self.vertices[from];
                        let y = v.pose.0.y;
                        let n = if matches!(e, Edge::Hold | Edge::HoldSlam)
                            || matches!(e, Edge::Slam) && y < u.pose.0.y && y < u.highest_low
                        {
                            0
                        } else {
                            (current[from] + 1).min(CAP)
                        };
                        if n < current[i] {
                            current[i] = n;
                            changed = true;
                        }
                    }
                }
            }
            result.push(current.clone());
        }
        result
    }

    pub(super) fn slice(&self, g: &RealtimeGame, goals: &HashSet<Target>, end: Time) -> Slice<'_> {
        let mut peak = g.gravity;
        for frame in g.now.logic_frame_floor() + 1..=end.logic_frame_floor() {
            crate::rules::finish_gravity_frame(&mut peak, frame);
        }
        let sdf = f64::from(g.handling.sdf);
        let infinite = g.timing.sdf == 41;
        let free = g.handling.instant(peak, true);
        let mut goal = self
            .vertices
            .iter()
            .map(|v| goals.contains(&v.target))
            .collect::<Vec<_>>();
        let horizon = ((end - g.now).ticks() / 5) as usize;
        let segments: [Segment; 10] = std::array::from_fn(|i| {
            let span = (i + 1) as f64 / 10.;
            let upper = |d: f64| ((d + 0.000003).min(40.) * f64::from(ROW)).ceil() as u32;
            let minimum = |d: f64| ((d - 0.000003).min(40.) * f64::from(ROW)) as u32;
            let soft = |gravity: f64| (gravity * span).max(0.05) * sdf;
            Segment {
                natural: upper(peak * span),
                soft: if infinite {
                    upper(peak * span)
                } else {
                    upper(soft(peak))
                },
                min_travel: minimum(g.gravity.min(400.) * span),
                min_soft: minimum(soft(g.gravity)),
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
        let turns = self.turn_limits(g, &goal, free, horizon);
        let floors = if infinite {
            let rows = (segments[0].natural + 33 * (ROW / 20)).div_ceil(ROW);
            self.reset_floor(g, free, horizon, rows as usize)
        } else {
            Vec::new()
        };
        // Without a regular root no forward reset bounds are available.
        // Grant the hard-drop exit even during the safety interval.
        let hard = self.boundary || horizon >= usize::from(g.safe_lock_steps);
        if !hard && g.locking + (horizon as f64) / 10.0 + 0.000001 < LOCK_DELAY_FRAMES {
            let ceiling = self.reset_ceiling(g);
            for (v, n) in goal.iter_mut().zip(ceiling) {
                *v &= n >= MAX_LOCK_RESETS;
            }
        }
        let mut terminal = vec![Need::NEVER; self.vertices.len()];
        let mut hold_only = vec![false; horizon + 1];
        if hard {
            for (i, &hit) in goal.iter().enumerate() {
                if hit {
                    terminal[i] = Need::ANY;
                }
            }
            // A one-beat window has a single possible terminal clock.
            // Crossing into natural 20G removes the unslammed shifts.
            hold_only[0] = self.close(
                &mut terminal,
                free,
                horizon == 1 && peak >= 20.,
                &vec![false; self.vertices.len()],
            );
        }
        // Before the first positive segment, whole-row slams preserve
        // the fraction to rounding precision. Kicks can restart at .1,
        // and a replacement starts at .96. Later cuts may have any phase.
        let phase = ((g.falling_y - g.falling_y.floor()) * f64::from(ROW)) as u32;
        let initial = [false, true].map(|held| {
            if self.boundary {
                0
            } else if held && !g.game.hold_used() {
                ROW / 10
            } else if g.total_rotations > 30 {
                phase
            } else {
                phase.min(ROW / 10)
            }
        });
        let mut levels = vec![terminal];
        let mut forced_kick = vec![false; self.vertices.len()];
        for left in 1..=horizon {
            let mut cost = vec![Need::NEVER; self.vertices.len()];
            let caps = &turns[left.min(turns.len() - 1)];
            for (i, v) in self.vertices.iter().enumerate() {
                let Some(cap) = caps[i] else { continue };
                forced_kick[i] = !self.boundary
                    && !v.may_recharge
                    && g.total_rotations.saturating_add(u64::from(cap)) <= 30;
                // When a frame can cross only one row and both ends
                // remain airborne, one-beat bounds cover the whole
                // interval. Keep every cut into support: the residue of
                // an uncut fraction cannot accumulate after contact.
                let spans = if v.below.is_empty() || v.below.len() > 1 && one_row && cap <= 30 {
                    1
                } else {
                    left.min(10)
                };
                for dt in 1..=spans {
                    let prev = &levels[left - dt];
                    if prev[i] == Need::ANY {
                        cost[i] = Need::ANY;
                        break;
                    }
                    let after = &turns[(left - dt).min(turns.len() - 1)];
                    // A descent that cannot set a new low must carry its
                    // acceleration into this particular exit. A looser cap
                    // on another route from i cannot speed up this one.
                    let segment = &segments[dt - 1];
                    let phase = if left == horizon {
                        initial[v.pose.2 as usize]
                    } else {
                        0
                    };
                    let min_rows = ((segment.min_travel + phase) / ROW) as usize;
                    let soft_rows = ((segment.min_soft + phase) / ROW) as usize;
                    let unit = dt as u32 * (ROW / 20);
                    let farthest = segment.soft + u32::from(cap.saturating_sub(30)) * unit;
                    let mut admit = |j: usize, rows: usize| {
                        let contact = rows == v.below.len();
                        if prev[j] == Need::NEVER || !contact && rows < min_rows {
                            return;
                        }
                        let base = if contact || rows >= soft_rows {
                            segment.soft
                        } else {
                            segment.natural
                        };
                        let Some(limit) = after[j] else { return };
                        let keep = self.vertices[j].pose.0.y >= v.highest_low;
                        let charge = if keep { cap.min(limit) } else { cap };
                        let boost = charge.saturating_sub(30);
                        let step = Need {
                            fresh: base + u32::from(excess.min(boost)) * unit,
                            immune: base + u32::from(boost) * unit,
                        };
                        cost[i].relax(prev[j].ascent(rows as u32, step, contact));
                    };
                    admit(i, 0);
                    for (k, &j) in v
                        .below
                        .iter()
                        .take(1 + (farthest / ROW) as usize)
                        .enumerate()
                    {
                        admit(j, k + 1);
                    }
                    if infinite
                        && let Some(&j) = v.below.last()
                        && (self.vertices[j].pose.0.y < v.highest_low
                            || goal[j]
                            || floors[(horizon - left).min(floors.len() - 1)][i] < MAX_LOCK_RESETS)
                    {
                        cost[i].relax(prev[j]);
                    }
                    if !hard {
                        let hit = v.below.last().map_or(goal[i], |&j| goal[j]);
                        if hit && (infinite || v.below.len() as u32 * ROW <= farthest) {
                            cost[i] = Need::ANY;
                        }
                    }
                    if cost[i] == Need::ANY {
                        break;
                    }
                }
            }
            let instant = if left == horizon {
                g.is_20g(true)
            } else {
                free
            };
            hold_only[left] = self.close(&mut cost, instant, false, &forced_kick);
            levels.push(cost);
        }
        Slice {
            graph: self,
            levels,
            hold_only,
            turns,
        }
    }
}

impl Slice<'_> {
    pub(super) fn allows(&self, b: Body, remaining: usize) -> bool {
        let Some(i) = self.graph.vertex_of(b) else {
            return true;
        };
        if self.turns[remaining.min(self.turns.len() - 1)][i].is_none_or(|cap| b.turns > cap) {
            return false;
        }
        let need = self.levels[remaining][i];
        let min = if b.total > 30 {
            need.immune
        } else {
            need.fresh
        };
        let y = f64::from_bits(b.y);
        min == 0 || (min != IMPOSSIBLE && (y - y.floor()) * f64::from(ROW) + 2.0 >= f64::from(min))
    }
}
