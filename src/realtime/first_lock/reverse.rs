//! Work backwards from unsettled signatures before expanding full physical
//! states. Each label is a necessary subrow height, not a proposed action.
//! The two lanes distinguish paths which can still reset a kick to .1 from
//! those that have already spent more than 30 rotations. A boosted flight
//! usually leaves only the second lane available.
use super::{
    Body, CollisionMap, Entrance, EntryStep, PieceState, RealtimeGame, Spin, Target, Time,
    VisitSet, expiring, output_key,
};
use crate::movegen::timed::{PHASE_SLOTS, ROW, TURN_STEP, phase_index};
use crate::realtime::{MAX_LOCK_RESETS, kick_row};
use std::cell::{OnceCell, RefCell};
use std::collections::VecDeque;
use std::rc::Rc;

mod aperture;
mod approach;
mod last;
mod launch;
mod orbit;
mod pair;
mod pressure;
mod square;

pub(super) use aperture::Crossing;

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

// Overrun uses the unrounded distance. The shortest difference between
// adjacent frame endpoints can be less than .1 even at a whole-row rate.
pub(super) fn minimum_probe(gravity: f64, turns: u8) -> f64 {
    const SPAN: f64 = {
        let mut i = 0;
        let mut shortest = 1.0f64;
        while i < 10 {
            shortest = shortest.min((i + 1) as f64 / 10. - i as f64 / 10.);
            i += 1;
        }
        shortest
    };
    (gravity.min(400.) * SPAN + 0.5 * SPAN * f64::from(turns.saturating_sub(30))).min(40.)
}

// The rounded height, not the raw distance, decides whether a
// fresh kick to .1 and two boosted turns can enter the next row.
fn kick_crosses(gravity: f64) -> bool {
    minimum_probe(gravity, 32) + 0.1 >= 1. - 0.4999 / f64::from(ROW)
}

fn charged_rim(b: Body) -> bool {
    b.safe == 1 && b.turns > 30 && !b.regular() && b.phase() >= 0.5
}

// Keep advance_motion's endpoint subtraction and process_gravity's
// multiplication order: either side of exactly one row can matter.
pub(super) fn flight(ticks: u64, gravity: f64, beats: u64) -> impl Fn(u8) -> f64 {
    let t = ticks % 50;
    let span = (t + 5 * beats) as f64 / 50. - t as f64 / 50.;
    move |turns| gravity * span + 0.5 * span * f64::from(turns.saturating_sub(30))
}

// Maximum height accumulator over every partition of the remaining
// frame at fixed charge. Each rounded fall is monotone in its starting
// height, so only the furthest arrival at a given cut can improve it.
fn split_height(g: &RealtimeGame, start: f64, turns: u8, beats: usize) -> f64 {
    let mut far = [start; 10];
    for end in 1..=beats {
        far[end] = (0..end)
            .map(|from| {
                let at = g.now.ticks() % 50 + 5 * from as u64;
                let dy = flight(at, g.gravity, (end - from) as u64)(turns);
                crate::realtime::free_fall_y(far[from], dy)
            })
            .fold(f64::NEG_INFINITY, f64::max);
    }
    far[beats]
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
    // Highest launch for a multi-beat impact, less the travel spent
    // on its extra beats. Safety leaves at most six beats before unlock.
    impact: [[i32; 2]; 7],
    approach: Vec<ApproachRows>,
    setup: Vec<Vec<Need>>,
    hold_setup: Option<usize>,
    // Highest origin on each branch from which taps alone can finish
    // the approach, or from which a downward kick can start.
    ready: [i8; 2],
    kick: [i8; 2],
    // Highest opening onto a goal ray. With no such ray the
    // penultimate fall must end inside the goal's tap closure.
    coast: [i8; 2],
    lowest_entry: [i8; 2],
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

#[derive(Clone, Copy)]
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

    fn label(self) -> ApproachKey {
        ApproachKey(
            u64::from(self.phase)
                | (u64::from(self.turns) << 32)
                | (u64::from(self.resets) << 40)
                | (u64::from(i8::MAX.abs_diff(self.low)) << 48)
                | (u64::from(self.expiring) << 57),
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct ApproachKey(u64);

impl ApproachKey {
    // A guard above each of the five fields catches its borrow before
    // it can reach the next field. A higher low means less pressure,
    // so it is stored as distance from the top of the signed range.
    const GUARDS: u64 = (1 << 31) | (1 << 39) | (1 << 47) | (1 << 56) | (1 << 63);
    // Maximum in every field: all real labels dominate an empty slot.
    const EMPTY: Self = Self(!Self::GUARDS);

    fn dominates(self, other: Self) -> bool {
        ((other.0 | Self::GUARDS) - self.0) & Self::GUARDS == Self::GUARDS
    }

    fn same_history(self, other: Self) -> bool {
        self.0 >> 32 == other.0 >> 32
    }

    fn low(self) -> i8 {
        i8::MAX.wrapping_sub((self.0 >> 48) as i8)
    }
}

// Most poses have one undominated approach. Probe that dense column
// first, and visit the remaining trade-offs only on a miss.
struct Approaches {
    first: Vec<ApproachKey>,
    more: Vec<smallvec::SmallVec<[ApproachKey; 1]>>,
}

impl Approaches {
    fn seed(&mut self, i: usize, key: ApproachKey) {
        if self.first[i] != ApproachKey::EMPTY {
            self.more[i].push(self.first[i]);
        }
        self.first[i] = key;
    }

    #[inline]
    fn admit(&mut self, i: usize, a: &mut Approach) -> bool {
        let mut key = a.label();
        let first = self.first[i];
        if first.dominates(key) {
            return false;
        }
        let more = &mut self.more[i];
        if more.iter().any(|old| old.dominates(key)) {
            return false;
        }
        // A saturated climbing loop can lose just one microcell
        // per lap. On a second improvement at the same counters,
        // grant the whole remaining phase range in this relaxation.
        if a.turns == 63
            && a.resets == MAX_LOCK_RESETS
            && a.phase > 1
            && (first.same_history(key) || more.iter().any(|old| old.same_history(key)))
        {
            a.phase = 1;
            key = a.label();
        }
        more.retain(|old| !key.dominates(*old));
        if !key.dominates(first) {
            more.push(first);
        }
        self.first[i] = key;
        true
    }
}

// The geometry is independent of phase, charge and the chosen deadline.
#[derive(Default, Clone, Copy)]
pub(super) struct Controls {
    pub(super) turns: [Option<crate::movement::Rotation>; 3],
    pub(super) sides: [Option<i8>; 2],
    pub(super) clearance: u8,
}

impl Controls {
    #[inline]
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

    // All O orientations share the same geometry. Restore the actual
    // angle for the tap, including both halves of a charging pair.
    pub(super) fn turn(&self, p: PieceState, delta: u8) -> Option<crate::movement::Rotation> {
        let mut r = self.turns[usize::from(delta - 1)]?;
        r.state.rot = (p.rot + delta) % 4;
        Some(r)
    }
}

struct Vertex {
    pose: Pose,
    controls: Controls,
    incoming: std::ops::Range<u32>,
    exits: std::ops::Range<u32>,
    below: std::ops::Range<u32>,
    // One predecessor per Spin at the origin one row above.
    above: [u16; 3],
    target: Target,
    highest_low: i8,
    may_recharge: bool,
    keeps_excess: bool,
    min_charge: u8,
    min_inherited_turns: u8,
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
    // Each source emits its taps once, in order.
    outgoing: Vec<(u16, Edge)>,
    incoming: Vec<(u16, Edge)>,
    // Before the first lock each Hold flag identifies exactly one piece.
    index: Box<[[u16; PHASE_SLOTS]; 2]>,
    boundary: bool,
    open_start: bool,
    forced_floors: [RefCell<Option<FloorPass>>; 2],
    paid: OnceCell<Vec<u8>>,
    lowered: Vec<usize>,
    pub(super) free_rows: [u64; 2],
}

impl Graph {
    #[inline]
    fn vertex(&mut self, pose: Pose) -> usize {
        let (p, spin, held) = pose;
        let key = phase_index(p, spin);
        let i = self.index[held as usize][key];
        if i != u16::MAX {
            return usize::from(i);
        }
        self.add_vertex(pose, key)
    }

    fn add_vertex(&mut self, (mut p, spin, held): Pose, key: usize) -> usize {
        let i = self.vertices.len();
        let index = &mut self.index[held as usize];
        if p.piece == crate::Piece::O {
            // Match the boundary projection, including stalled shifts.
            // The live node retains the actual orientation for replay.
            p.rot = 0;
            for rot in 0..4 {
                index[phase_index(PieceState { rot, ..p }, spin)] = i as u16;
            }
        } else {
            index[key] = i as u16;
        }
        self.vertices.push(Vertex {
            pose: (p, spin, held),
            controls: Controls::default(),
            incoming: 0..0,
            exits: 0..0,
            below: 0..0,
            above: [u16::MAX; 3],
            // Filled from the support, not the airborne pose.
            target: (held, (0, spin)),
            highest_low: i8::MAX,
            may_recharge: true,
            keeps_excess: true,
            min_charge: 0,
            min_inherited_turns: 0,
        });
        i
    }

    fn below(&self, v: &Vertex) -> &[usize] {
        &self.rays[v.below.start as usize..v.below.end as usize]
    }

    fn exits(&self, v: &Vertex) -> &[(u16, Edge)] {
        &self.outgoing[v.exits.start as usize..v.exits.end as usize]
    }

    fn incoming(&self, v: &Vertex) -> &[(u16, Edge)] {
        &self.incoming[v.incoming.start as usize..v.incoming.end as usize]
    }

    #[inline]
    fn link(&mut self, to: Pose, via: Edge) {
        let j = self.vertex(to);
        self.edge(j, via);
    }

    fn edge(&mut self, j: usize, via: Edge) {
        self.vertices[j].incoming.end += 1;
        self.outgoing.push((j as u16, via));
    }

    // Every improved label goes through the queue. Record the highest
    // of these exits here, without scanning the closed level again.
    fn close(
        &self,
        costs: &mut [Need],
        instant: bool,
        mandatory: bool,
        forced_kick: impl Fn(usize) -> bool,
        queue: &mut VecDeque<usize>,
    ) -> i8 {
        let mut highest = i8::MIN;
        while let Some(to) = queue.pop_front() {
            highest = highest.max(self.vertices[to].pose.0.y);
            let exit = costs[to];
            for &(from, edge) in self.incoming(&self.vertices[to]) {
                let from = usize::from(from);
                if costs[from] == Need::ANY
                    || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                    || mandatory && matches!(edge, Edge::Shift | Edge::Hold)
                {
                    continue;
                }
                // Even a mandatory kick reset or Hold satisfies a
                // phase-free exit. No lane comparison is needed.
                if exit == Need::ANY {
                    costs[from] = Need::ANY;
                } else if !costs[from].relax(exit.before(edge, forced_kick(from))) {
                    continue;
                }
                queue.push_back(from);
            }
        }
        highest
    }
}

#[derive(Clone, Copy)]
struct Refill {
    low: i8,
    left: u8,
    taps: u16,
    ascent_cap: u8,
}

// One witness route through the high stack, not a pruning bound.
// A one-row contact above the record low needs just enough charge
// to cross the row, but not enough to probe the next one.
#[derive(Clone, Copy)]
pub(super) struct Climb {
    pub(super) beats: usize,
    pub(super) taps: u16,
    pub(super) cap: u8,
    pub(super) one_row: bool,
    pub(super) airborne: bool,
    alternate: bool,
    refill: Option<Refill>,
}

impl Climb {
    fn wait(beats: usize, cap: u8) -> Self {
        Self {
            beats,
            taps: 0,
            cap,
            one_row: false,
            airborne: false,
            alternate: false,
            refill: None,
        }
    }

    // The ascent can revisit the very same pose after a new low.
    // Switch to its ordinary speed cap as soon as the charge clears.
    pub(super) fn guide(mut self, b: Body, left: usize) -> Self {
        if let Some(r) = self.refill {
            if b.low == r.low && left == usize::from(r.left) {
                self.beats = left;
                self.taps = r.taps;
                if r.taps != 0 {
                    self.cap = 63;
                }
            } else {
                self.cap = r.ascent_cap;
                self.refill = None;
            }
        }
        self
    }

    // With no spare beat, compare pressure at the next launch rather
    // than at the start of the tap chain. A detour or a new low still
    // uses the real counters on the node.
    pub(super) fn launch_resets(self, b: Body, left: usize) -> u8 {
        if self.beats == left {
            (u16::from(b.resets) + self.taps).min(u16::from(MAX_LOCK_RESETS)) as u8
        } else {
            b.resets
        }
    }

    // A boost here exceeds the guide's cap before it even takes
    // the first tap. Keep finer speed classes at the final gate.
    pub(super) fn detour(self) -> bool {
        self.beats > 1 && self.taps != 0 && self.cap <= 30
    }

    pub(super) fn advances(self, next: Self, turns: u8) -> bool {
        // Pairs may stop one turn short. At the intended speed also
        // allow an equally short approach in another orientation.
        let rank = (self.beats, self.taps);
        let step = (next.beats, next.taps);
        step < rank
            // A record-breaking slam switches to the ascent, whose
            // remaining tap count can be larger than the detour's.
            || self.refill.is_some() && turns == 0
            || step == rank && (turns == self.cap || turns <= 30 && turns <= next.cap)
            // At full speed the last airborne launch can miss its
            // opening. A kick and return can enter a neighbouring row.
            || turns == 63 && self.alternate && self.taps == 0 && step == (1, 1)
    }

    // An overcharged approach can still take a detour to set a new
    // low. That loses speed but keeps immunity to kick phase resets.
    pub(super) fn fits(self, b: Body) -> bool {
        b.turns <= self.cap
    }

    // Use a spare beat to set up a one-row airborne entry. Test the
    // phase on an actual launch row: half-microcell ties can change
    // sides under a translation. When even a fresh .1 kick would
    // overshoot, the first landing should supply the phase itself.
    pub(super) fn aperture(
        slice: &Slice<'_>,
        paths: &[Self],
        at: Time,
        gravity: f64,
    ) -> Option<impl Fn(Body) -> bool> {
        let step = flight(at.ticks(), gravity, 1)(30);
        if paths[0].beats != 1 || !(1.9..2.).contains(&step) {
            return None;
        }
        slice.shaft_floor()?;
        let i = paths.iter().position(|p| p.beats == 1 && p.taps == 0)?;
        let p = slice.graph.vertices[i].pose.0;
        let row = super::height_origin(p.piece) - f64::from(p.y) - 1.;
        Some(move |b: Body| crate::realtime::free_fall_y(row + b.phase(), step) < row + 2.)
    }

    pub(super) fn charge(
        self,
        b: Body,
        now: Time,
        gravity: f64,
        left: usize,
        tight_launch: bool,
    ) -> Option<u8> {
        // Charge before the first kick, then take a detour to reset
        // local speed without losing lifetime immunity or phase.
        if b.total < 31
            && b.turns + (31 - b.total) > self.cap
            && (tight_launch && b.phase() > 0.100002
                || left == self.beats && b.phase() < 0.099998
                || left > self.beats
                    && b.turns > self.cap
                    && gravity >= 20.
                    && b.phase() <= 0.100002)
        {
            return Some((31 - b.total).next_multiple_of(2));
        }
        // A long approach with no upper speed limit can spend the
        // spare beat at full speed. Bank the resulting fraction for
        // the last descent instead of aiming for an integer now.
        if left > self.beats
            && self.beats >= 2
            && self.cap == 63
            && b.total == 31
            && b.turns > 30
            && gravity < 10.
        {
            return (b.turns < 63).then_some((63 - b.turns).next_multiple_of(2));
        }
        let phase = b.phase() + gravity / 10.;
        let distance = phase + f64::from(b.turns.saturating_sub(30)) * 0.05;
        let target = if distance >= 1. && left > self.beats {
            // Use the extra beat to enter the lowest microcell of
            // a full row. The following climb can keep that residue.
            let target = 30 + ((distance.ceil() - phase) * 20.).round() as u8;
            // At a capped launch the crossing itself would overshoot.
            // Bank phase on this beat and leave two turns for an
            // upward kick and the return into the original shaft.
            if self.taps == 0 && target > self.cap && (32..63).contains(&self.cap) {
                let turns = (self.cap - 2).saturating_sub(b.turns) & !1;
                return (turns != 0).then_some(turns);
            }
            // Rounding at the absolute row decides the half-microcell
            // tie. A further twenty turns can reach the same residue
            // one row down even when the shorter launch rounds short.
            if b.turns < target && target < 63 {
                let step = flight(now.ticks(), gravity, 1);
                let y = f64::from_bits(b.y);
                let row = y.ceil() - 1. + distance.ceil();
                let landed = |t| crate::realtime::free_fall_y(y, step(t));
                if landed(target) <= row {
                    if target + 20 <= 63 && landed(target + 20) > row + 1. {
                        return Some((target + 20 - b.turns) & !1);
                    }
                    return Some((target + 1 - b.turns).next_multiple_of(2));
                }
            }
            if b.turns + 2 > target || target > 63 {
                let turns = (63 - b.turns).max(31 - b.total).next_multiple_of(2);
                return (turns != 0).then_some(turns);
            }
            target
        } else if left == self.beats {
            self.cap
        } else {
            // Use the spare beat to build phase without crossing a row.
            let room = 1. - phase;
            let turns = 30 + (room * 20.) as u8;
            if b.pose.y > b.low {
                turns.min(self.cap)
            } else {
                turns
            }
        };
        let turns = target.saturating_sub(b.turns) & !1;
        (turns != 0).then_some(turns)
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

// Reset counts decrease with the arrival budget. Keep only the first
// cut with an uncapped approach and the end of the changing prefix.
#[derive(Clone)]
struct Floors {
    uncapped: Vec<usize>,
    stable: usize,
}

// The last horizon's tap closure is complete. Its departures, with
// counters sampled before any further descent, seed the next cut.
struct FloorPass {
    rows: usize,
    current: Vec<u8>,
    falls: Vec<(u16, u8)>,
    result: Rc<Floors>,
    settled: bool,
}

struct Mandatory {
    first: usize,
    tail: usize,
    before: Vec<usize>,
    spent: Option<Vec<usize>>,
    force_two: bool,
}

// Earliest approach to each O pose and the largest fractional
// height available after t natural beats.
struct PhaseGrid {
    first: Vec<usize>,
    first_lock: usize,
    upper: [u32; 10],
}

pub(super) struct Slice<'a> {
    game: &'a RealtimeGame,
    peak: f64,
    finish_gravity: f64,
    horizon: usize,
    pub(super) graph: &'a Graph,
    levels: Vec<Level>,
    pub(super) hold_only: Vec<bool>,
    pub(super) need_hold: bool,
    turns: Vec<Vec<Option<u8>>>,
    before_record: Option<Vec<Option<u8>>>,
    paid: Option<&'a [u8]>,
    first_flight: usize,
    floors: Option<Rc<Floors>>,
    // First departure that could survive an overshoot on each ray.
    contact: Floors,
    pressure: OnceCell<Vec<Vec<pressure::Records>>>,
    safety: bool,
    boundary_filter: bool,
    two_falls: bool,
    goal: Vec<bool>,
    last: last::Gates,
    openings: approach::Openings,
    natural: Option<OnceCell<Natural>>,
    mandatory: Option<Mandatory>,
    segments: [Segment; 10],
    phase_ceiling: Option<PhaseGrid>,
    min_phase: Option<[u32; 10]>,
    settled_after_wait: bool,
    initial: [u32; 2],
    excess: u8,
    excess_floor: i8,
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
    pub(super) fn new(g: &RealtimeGame, entries: &VisitSet<Entrance>, beats: u64) -> Self {
        let board = g.game.board();
        let mandatory = g.gravity >= 20.;
        // A slam at the deadline can only contribute via hard drop.
        // For long windows retain the full graph without walking the clock.
        let last = beats - u64::from(beats < u64::from(g.safe_lock_steps));
        let instant = match u16::try_from(last) {
            Ok(t) => g.clock().first_slam(t, g.handling).is_some(),
            Err(_) => true,
        };
        let swap = g.game.branch_start(true);
        let current = g.game.active();
        let initial_hold = g.game.hold_used();
        let map = CollisionMap::new(board, current.piece);
        let replacement = swap.map(|s| CollisionMap::new(board, s.piece));
        // Plan for one plain pose per column and row through spawn.
        // Kicks and Spin can still extend either branch.
        let size = |p: PieceState| {
            let turns = if p.piece == crate::Piece::O { 1 } else { 4 };
            (p.y + 4) as usize * board.cols.len() * turns
        };
        let poses = size(current) + swap.map_or(0, size);
        let mut graph = Graph {
            vertices: Vec::with_capacity(poses),
            rays: Vec::with_capacity(poses),
            outgoing: Vec::with_capacity(poses * 5),
            incoming: Vec::new(),
            index: Box::new([[u16::MAX; PHASE_SLOTS]; 2]),
            boundary: !Body::read(g, initial_hold).regular(),
            open_start: false,
            forced_floors: Default::default(),
            paid: OnceCell::new(),
            lowered: Vec::new(),
            free_rows: [u64::MAX; 2],
        };
        graph.vertex((current, g.spin, initial_hold));
        // Ordinary taps and every row on their rays already come from
        // the root. Only a lowered kick or a blocked compulsory slam
        // can require a seed outside that closure.
        if mandatory || kick_row(current, g.falling_y, g.total_rotations) != current.y {
            for entry in entries {
                graph.vertex((entry.pose, entry.spin, initial_hold));
            }
        }
        // Every Hold enters the same branch at the same height.
        let hold = swap
            .filter(|_| !mandatory)
            .map(|q| graph.vertex((q, Spin::None, true)));
        let hold_slam = swap.filter(|_| instant).map(|mut q| {
            q.y = replacement.as_ref().unwrap().drop_y(&q);
            graph.vertex((q, Spin::None, true))
        });
        let mut i = 0;
        while i < graph.vertices.len() {
            let start = graph.outgoing.len() as u32;
            let (p, spin, held) = graph.vertices[i].pose;
            let m = if held && !initial_hold {
                replacement.as_ref().unwrap()
            } else {
                &map
            };
            let controls = Controls::new(board, m, p, p.y);
            let rest = p.offset(0, -(controls.clearance as i8));
            graph.vertices[i].target = (held, output_key(&rest, spin));
            // The record low only decreases within a branch. Hold starts
            // a new record at the replacement's actual spawn height.
            graph.vertices[i].highest_low = if held && !initial_hold {
                swap.unwrap().y
            } else {
                g.lowest_y
            };
            if !held {
                if let Some(j) = hold {
                    graph.edge(j, Edge::Hold);
                }
                if let Some(j) = hold_slam {
                    graph.edge(j, Edge::HoldSlam);
                }
            }
            for (dx, bottom) in [-1, 1].into_iter().zip(controls.sides) {
                let Some(y) = bottom else { continue };
                let q = p.offset(dx, 0);
                // At a restored height the first whole probe can cross
                // two rows. With just one free row, a mandatory slam
                // can leave the shifted piece at its original height.
                if !mandatory
                    || graph.boundary
                        && held == initial_hold
                        && q.y == y + 1
                        && entries.contains(&Entrance {
                            pose: q,
                            spin: Spin::None,
                            via: EntryStep::BlockedShift,
                        })
                {
                    graph.link((q, Spin::None, held), Edge::Shift);
                }
                if instant {
                    graph.link((PieceState { y, ..q }, Spin::None, held), Edge::Slam);
                }
            }
            let mut free = controls.clearance != 0;
            for r in controls.turns.into_iter().flatten() {
                free &= r.state.y == p.y;
                graph.link(
                    (r.state, r.spin, held),
                    if r.test > 1 { Edge::Kick } else { Edge::Turn },
                );
                if p.piece == crate::Piece::O {
                    break;
                }
            }
            if !free {
                graph.free_rows[held as usize] &= !(1 << (p.y + 3));
            }
            graph.vertices[i].exits = start..graph.outgoing.len() as u32;
            // A fall erases Spin. Every lower pose on this ray has
            // the same support and can share the remaining suffix.
            if graph.vertices[i].below.is_empty() && controls.clearance != 0 {
                let start = graph.rays.len() as u32;
                let end = start + u32::from(controls.clearance);
                graph.vertices[i].below = start..end;
                for dy in 1..=p.y - rest.y {
                    let j = graph.vertex((p.offset(0, -dy), Spin::None, held));
                    graph.rays.push(j);
                    let tail = &graph.vertices[j].below;
                    if !tail.is_empty() {
                        graph
                            .rays
                            .extend_from_within(tail.start as usize..tail.end as usize);
                        break;
                    }
                    graph.vertices[j].below = graph.rays.len() as u32..end;
                }
            }
            if let Some(&j) = graph.below(&graph.vertices[i]).first() {
                graph.vertices[j].above[spin as usize] = i as u16;
            }
            graph.vertices[i].controls = controls;
            i += 1;
        }

        // Transpose each source's taps in their original order. Hold
        // and instant drops can have many predecessors at one landing.
        let mut offset = 0;
        for v in &mut graph.vertices {
            let count = v.incoming.end;
            v.incoming = offset..offset;
            offset += count;
        }
        graph.incoming = vec![(0, Edge::Shift); graph.outgoing.len()];
        for i in 0..graph.vertices.len() {
            let exits = &graph.vertices[i].exits;
            for &(to, edge) in &graph.outgoing[exits.start as usize..exits.end as usize] {
                let next = &mut graph.vertices[to as usize].incoming.end;
                graph.incoming[*next as usize] = (i as u16, edge);
                *next += 1;
            }
        }

        // Just above an integer the only risk is losing the fraction
        // during a translation. On a free row every tap keeps the height
        // or regularizes it. Otherwise check representability at each
        // whole probe, including kicks before the first successful fall.
        let phase = g.falling_y.fract();
        let free = graph.free_rows[initial_hold as usize] & (1 << (current.y + 3)) != 0;
        if graph.boundary
            && phase > 0.
            && phase < 0.5
            && (free
                || graph.vertices.iter().all(|v| {
                    let (p, _, held) = v.pose;
                    let probe = super::height_origin(p.piece) - f64::from(p.y);
                    held != initial_hold || probe >= 1. && (probe + phase) - probe == phase
                }))
        {
            graph.boundary = false;
        }
        // At the upper edge, whole-row translations preserve the ceil
        // projection. With hard drop open a blocked probe can only lock
        // an already settled signature or wait in place. Below one row
        // per beat the finite-drop labels admit such idle beats.
        let idle = g.safe_lock_steps == 0
            && g.falling_y.round() == g.falling_y.ceil()
            && g.gravity < 10.
            && g.timing.sdf != 41;
        // Otherwise require that all ordinary taps stay on the opening
        // row and every positive first probe has room to cross two rows.
        graph.open_start = graph.boundary
            && (idle
                || free
                    && graph.vertices.iter().all(|v| {
                        v.pose.2 != initial_hold
                            || v.pose.0.y != current.y
                            || v.controls.clearance >= 2
                    }));
        graph
    }

    pub(super) fn high_stack(g: &RealtimeGame) -> bool {
        let spawn = g.game.active().piece.spawn().y;
        g.timing.sdf == 41
            && g.handling.may_20g
            && g.safe_lock_steps == 0
            && g.game.hold_used()
            && g.game.board().cols.iter().any(|col| col >> spawn != 0)
    }

    // The initial low is an upper bound at every vertex. It already
    // suffices to exclude a recharge on some climbs. Longer searches
    // refine both labels with the actual approach to each vertex.
    pub(super) fn prepare(
        &mut self,
        search: &super::Search<'_>,
        entries: &VisitSet<Entrance>,
        climb: bool,
    ) {
        let g = search.initial;
        // A kick from an integer can enter a separate component.
        // Short climbs can price those seeds directly without a
        // full traversal of all later falls.
        let p = g.game.active();
        if self.boundary && kick_row(p, g.falling_y, g.total_rotations) != p.y {
            for entry in entries {
                if entry.via == EntryStep::Turn {
                    self.lowered.push(usize::from(
                        self.index[g.game.hold_used() as usize]
                            [phase_index(entry.pose, entry.spin)],
                    ));
                }
            }
            if climb {
                self.mark_recharge(g, &mut vec![false; self.len()]);
            }
            return;
        }
        if !climb {
            return;
        }
        // Compare the physical first step of every raw tap to its
        // column before reusing geometric clearance.
        if self.boundary && !search.boundary.is_empty() {
            let phase = Body::read(g, true).phase();
            // At the lower edge a rounded translation can leave the
            // auxiliary probe on the same row. With a compulsory whole
            // step the destination itself checks the row below.
            let whole = minimum_probe(g.gravity, g.rotation_resets) >= 1.;
            let aligned = search.boundary.iter().all(|(&(_, bits, _), (probe, _))| {
                let y = f64::from_bits(bits);
                probe.steps.unwrap_or(0) == probe.controls.clearance
                    && (phase > 0.5 || whole || y.fract() != 0. && (y + 1.).ceil() == y.ceil() + 1.)
            });
            self.boundary = !aligned;
        }
        if g.total_rotations <= 30 || g.rotation_resets > 30 && g.gravity < 20. {
            self.mark_recharge(g, &mut vec![false; self.len()]);
        }
        // Only paths without a new low can retain a restored surplus.
        // Count taps and turns independently: the former may spend the
        // lock budget, the latter may use up all kick phase resets.
        if g.rotation_resets > g.lock_resets || u64::from(g.rotation_resets) > g.total_rotations {
            // Once charge saturates and the lifetime cap is exceeded,
            // additional turns cannot change either bound.
            let immune = 31 - g.total_rotations.min(31) as u8;
            let cap = (63 - g.rotation_resets).max(immune).min(31);
            let mut best = vec![(MAX_LOCK_RESETS, cap); self.len()];
            let mut queue = VecDeque::from([0]);
            best[0] = (g.lock_resets.min(MAX_LOCK_RESETS), 0);
            while let Some(i) = queue.pop_front() {
                let v = &self.vertices[i];
                let (resets, turns) = best[i];
                let mut offer = |j: usize, r, t| {
                    let (old_r, old_t) = &mut best[j];
                    if r < *old_r || t < *old_t {
                        *old_r = (*old_r).min(r);
                        *old_t = (*old_t).min(t);
                        queue.push_back(j);
                    }
                };
                if let Some(&j) = self.below(v).first()
                    && self.vertices[j].pose.0.y >= g.lowest_y
                {
                    offer(j, resets, turns);
                }
                for &(j, edge) in self.exits(v) {
                    let j = usize::from(j);
                    if !edge.resets(v, self.vertices[j].pose.0.y) {
                        let turn = matches!(edge, Edge::Turn | Edge::Kick);
                        offer(j, resets + 1, turns + u8::from(turn));
                    }
                }
            }
            for (v, (resets, turns)) in self.vertices.iter_mut().zip(best) {
                v.keeps_excess = resets < MAX_LOCK_RESETS;
                v.min_charge = (g.rotation_resets + turns).min(63);
                v.min_inherited_turns = if turns >= immune {
                    u8::MAX
                } else {
                    v.min_charge
                };
            }
        }
    }

    // Can we rule out even the last viable launch? A fall ending
    // the frame uses its old rate, so count setup waits separately.
    fn misses_launch(
        &self,
        g: &RealtimeGame,
        first_y: f64,
        i: usize,
        a: Approach,
        beats: u64,
        forced: &OnceCell<bool>,
    ) -> bool {
        // Without instant shifts the current piece's tap closure
        // is exactly the set of unpaid poses. Hold has its own origin.
        let v = &self.vertices[i];
        if v.pose.2 != g.game.hold_used() {
            return false;
        }
        // A new low discards the expiring label. Until then charge
        // cannot decrease. After kick immunity, taps preserve phase.
        if beats != 0 && (!a.expiring || g.total_rotations <= 30) {
            return false;
        }
        let paid = u32::from(self.paid.get_or_init(|| self.paid_rows(i8::MIN))[i]);
        if paid == 0 {
            return false;
        }
        if beats == 0 {
            return true;
        }
        // Any viable launch caps the earlier natural rate at the
        // support gap. If the last row needs a boosted, unsaturated
        // turn afterwards, no earlier flight can use its .05 bonus.
        let rows = u32::from(v.controls.clearance);
        let turn = a.turns > 30
            && minimum_probe(g.gravity, 63) > f64::from(rows)
            && v.above().next().is_none()
            && !self
                .incoming(v)
                .iter()
                .any(|&(_, e)| matches!(e, Edge::Shift));
        let step = rows * ROW - u32::from(turn) * TURN_STEP;
        // The cap is integral in microcells. Splitting it into
        // beats only adds possible nudges across exact integers.
        let reach = |mut y: u32, beats| {
            for _ in 0..beats {
                y += u32::from(y.is_multiple_of(ROW)) + step;
            }
            y / ROW
        };
        // A later first contact gets a full phase but loses a beat.
        if beats > 1 && reach(ROW, beats - 1) >= paid {
            return false;
        }
        let root = g.game.active();
        let base = super::height_origin(root.piece) - 1.;
        let phase = first_y - (base - f64::from(root.y));
        let start = (phase * f64::from(ROW) + 0.5001) as u32;
        if reach(start, beats) >= paid {
            // On the exact grid limit, losing any boosted turn for
            // even one beat costs more than all rounding margins.
            if !turn
                || a.turns < 32
                || a.turns > g.rotation_resets + 2
                || minimum_probe(g.gravity, a.turns + 1) <= f64::from(rows)
                || beats * 5 >= g.clock().stable_ticks()
                || start + step * beats as u32 != paid * ROW
            {
                return false;
            }
            // All waits therefore share the full earlier charge.
            // At most one turn precedes them, and exactly one follows.
            // Preserve the absolute height and every possible split.
            for &(j, edge) in self.incoming(v) {
                if !matches!(edge, Edge::Kick | Edge::Turn) {
                    continue;
                }
                let y = self.vertices[usize::from(j)].pose.0.y;
                let start = first_y + f64::from(root.y - y - paid as i8);
                if split_height(g, start, a.turns - 1, beats as usize) > base - f64::from(y) {
                    return false;
                }
            }
        }
        // Soft drop cannot help if it would expire on every ray.
        *forced.get_or_init(|| {
            let soft = g.fall_rates(g.gravity, 0.1 - f64::EPSILON)[1];
            self.vertices
                .iter()
                .all(|p| p.pose.2 != g.game.hold_used() || soft > f64::from(p.controls.clearance))
        })
    }

    // Overapproximate the reachable targets. Report whether any
    // exclusion holds only through `last`, not for all future cuts.
    pub(super) fn reachable(
        &mut self,
        g: &RealtimeGame,
        entries: &VisitSet<Entrance>,
        first_y: f64,
        last: u64,
    ) -> (VisitSet<Target>, bool) {
        // A deferred climb may already have priced these floors while
        // every vertex still had the initial low as its upper bound.
        self.forced_floors = Default::default();
        let mut possible = VisitSet::default();
        let mut seen = Approaches {
            first: vec![ApproachKey::EMPTY; self.len()],
            more: vec![smallvec::SmallVec::new(); self.len()],
        };
        let mut descended = vec![false; self.vertices.len()];
        let root = Body::read(g, true);
        let carry = Self::high_stack(g)
            && minimum_probe(g.gravity, 0) >= 1.
            && g.gravity < 20.
            && (root.regular() || root.phase() > 0.5)
            && (root.total == 31 || g.falling_y.fract() != 0.)
            && self.lowered.is_empty();
        let initial = Approach {
            low: g.lowest_y,
            turns: g.rotation_resets,
            resets: g.lock_resets.min(MAX_LOCK_RESETS),
            phase: if carry {
                (root.phase() * f64::from(ROW) + 0.4999) as u32
            } else {
                ((g.falling_y - g.falling_y.floor()) * f64::from(ROW) - 2.) as u32
            },
            expiring: expiring(g.lock_resets, g.locking),
        };
        let mut work = VecDeque::with_capacity(self.len());
        if self.boundary && !carry {
            // A kick through turn 30 can leave an integer height on a
            // lowered test row outside the ordinary tap closure. Keep
            // these exits even if the graph was built before the prefix.
            let p = g.game.active();
            for entry in entries {
                if entry.via == EntryStep::BlockedShift {
                    continue;
                }
                let i = usize::from(
                    self.index[g.game.hold_used() as usize][phase_index(entry.pose, entry.spin)],
                );
                let a = if matches!(entry.via, EntryStep::Fall { fresh: true }) {
                    Approach::fresh(entry.pose.y, 0)
                } else {
                    // Until the first record, each tap consumed a reset.
                    // Only the I can move two columns in a single turn.
                    let turns = if p.piece != crate::Piece::O && entry.pose.rot != p.rot {
                        1
                    } else if entry.via == EntryStep::Turn {
                        2
                    } else {
                        0
                    };
                    let width = if p.piece == crate::Piece::I { 2 } else { 1 };
                    let taps = p.x.abs_diff(entry.pose.x).div_ceil(width).max(turns);
                    Approach {
                        turns: (initial.turns + turns).min(63),
                        resets: (initial.resets + taps).min(MAX_LOCK_RESETS),
                        phase: 0,
                        ..initial
                    }
                };
                seen.seed(i, a.label());
                work.push_back((i, a));
            }
            // Hold resets the height and history identically from any
            // unheld pose. At natural 20G only HoldSlam is available.
            for &(j, edge) in self.exits(&self.vertices[0]) {
                if matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    let j = usize::from(j);
                    let a = Approach::fresh(self.vertices[j].pose.0.y, 959_998);
                    seen.seed(j, a.label());
                    work.push_back((j, a));
                }
            }
        } else {
            seen.seed(0, initial.label());
            work.push_back((0, initial));
        }
        let mut raised = g.gravity;
        if !self.boundary && !g.is_20g(true) {
            crate::rules::finish_gravity_frame(&mut raised, g.now.logic_frame_floor() + 1);
        }
        let forced = OnceCell::new();
        let stable = g.clock().stable_ticks().div_ceil(5);
        // Keep the support itself below. Before hard drop opens,
        // any other target needs another wait after landing there.
        let approach = last.saturating_sub(u64::from(last < u64::from(g.safe_lock_steps)));
        // A wait ending exactly on the frame still pays the old rate.
        let rate = if stable < approach { raised } else { g.gravity };
        let final_probe =
            (approach > 1 && approach <= stable + 10 && !g.handling.instant(rate, true))
                .then(|| flight(g.now.ticks() + 5 * (approach - 1), rate, 1));
        let mut used_deadline = false;
        let mut overrun = |i, a: Approach, rows| {
            let gap = f64::from(rows);
            if minimum_probe(g.gravity, a.turns) > gap {
                return true;
            }
            if raised <= g.gravity {
                return false;
            }
            if minimum_probe(raised, a.turns) > gap {
                // A path that could launch before the raise may still
                // miss an earlier deadline. Keep those bounds separate.
                let permanent = self.misses_launch(g, first_y, i, a, stable - 1, &forced);
                if permanent || stable < approach {
                    return permanent;
                }
            }
            let Some(probe) = &final_probe else {
                return false;
            };
            let latest = approach - 1 - u64::from(probe(a.turns) > gap);
            let late = self.misses_launch(g, first_y, i, a, latest, &forced);
            used_deadline |= late;
            late
        };
        let mut deferred = VecDeque::new();
        let mut best = if self.boundary && carry {
            vec![u32::MAX; self.len()]
        } else {
            Vec::new()
        };
        while let Some((i, a)) = work.pop_front().or_else(|| {
            // On the raw boundary the graph retains the original low.
            // Once every support and Spin is covered, no further label
            // can change either the returned set or the recharge pass.
            if deferred.is_empty()
                || self.boundary
                    && self.vertices.iter().zip(&seen.first).all(|(v, &first)| {
                        first != ApproachKey::EMPTY
                            || !v.below.is_empty() && v.pose.1 == Spin::None
                            || possible.contains(&v.target)
                    })
            {
                return None;
            }
            std::mem::swap(&mut work, &mut deferred);
            work.pop_front()
        }) {
            // A better approach can arrive while this one is queued.
            if seen.first[i] != a.label() && !seen.more[i].contains(&a.label()) {
                continue;
            }
            let mut push = |j: usize, mut next: Approach| {
                if !seen.admit(j, &mut next) {
                    return;
                }
                // Try the smallest phase first at narrow airborne exits,
                // breaking ties by the six-bit charge. Else finish the
                // current record before propagating a lower one. Both
                // queues retain every undominated trade-off.
                let lead = if let Some(rank) = best.get_mut(j) {
                    let score = (next.phase << 6) | u32::from(next.turns);
                    let better = score < *rank;
                    *rank = (*rank).min(score);
                    better
                } else {
                    next.low >= a.low
                };
                if lead {
                    work.push_back((j, next));
                } else {
                    deferred.push_back((j, next));
                }
            };
            let v = &self.vertices[i];
            let p = v.pose.0;
            for &(j, edge) in self.exits(v) {
                // These labels start after leaving the raw height.
                if g.gravity >= 20. && matches!(edge, Edge::Shift) {
                    continue;
                }
                let j = usize::from(j);
                let q = self.vertices[j].pose.0;
                let mut moved = Approach {
                    resets: (a.resets + 1).min(MAX_LOCK_RESETS),
                    ..a
                };
                if matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    moved = Approach::fresh(q.y, 959_998);
                } else if matches!(edge, Edge::Slam) && q.y < p.y {
                    if carry && q.y < p.y - 1 {
                        moved.phase = 1;
                    }
                    if q.y < a.low {
                        moved = Approach::fresh(q.y, moved.phase);
                    }
                } else if matches!(edge, Edge::Turn | Edge::Kick) {
                    moved.turns = (a.turns + 1).min(63);
                    if matches!(edge, Edge::Kick) && (!carry || root.total < 31) {
                        moved.phase = moved.phase.min(if carry { ROW / 10 } else { 99_998 });
                    }
                }
                push(j, moved);
            }
            // A later input can never choose a slower positive segment.
            // A kick below the record can earn a new low in the same row
            // only if gravity can still stop there.
            let travel = minimum_travel(g.gravity, a.turns);
            let minimum = if carry {
                (travel * f64::from(ROW) + 0.4999) as u32
            } else {
                (travel * f64::from(ROW) - 2.) as u32
            };
            if p.y < a.low && !v.below.is_empty() && travel < 1. && minimum + a.phase <= ROW {
                push(i, Approach::fresh(p.y, a.phase));
            }
            for &j in self.below(v) {
                let q = &self.vertices[j];
                let y = q.pose.0.y;
                let rows = (p.y - y) as u32;
                let phase = if carry {
                    // A full first step rounds even a restored height.
                    // Later remainders spend the charge sampled on launch,
                    // before this descent can clear either counter.
                    let next = (minimum + a.phase).saturating_sub(rows * ROW).max(1);
                    if q.below.is_empty() {
                        if rows > 1 { 1 } else { next.min(a.phase) }
                    } else if next >= ROW {
                        continue;
                    } else {
                        next
                    }
                } else {
                    if !q.below.is_empty()
                        && (rows < travel.floor() as u32 || (rows + 1) * ROW < minimum + a.phase)
                    {
                        continue;
                    }
                    0
                };
                if q.below.is_empty()
                    && (a.expiring || a.resets >= MAX_LOCK_RESETS && y >= a.low)
                    && overrun(i, a, rows)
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
                    descended[j] = phase <= 1;
                    push(j, Approach::fresh(y, phase));
                } else {
                    push(j, Approach { phase, ..a });
                }
            }
        }
        for (i, v) in self.vertices.iter_mut().enumerate() {
            let first = seen.first[i];
            if first != ApproachKey::EMPTY {
                if !self.boundary {
                    v.highest_low = seen.more[i].iter().fold(first.low(), |h, a| h.max(a.low()));
                }
                // Every airborne column has already visited its support
                // or reported a forced lock there. Only Spin can differ.
                if v.below.is_empty() || v.pose.1 != Spin::None {
                    possible.insert(v.target);
                }
            }
        }
        // A new record can make a kick immune, remove the restored
        // contact pressure, or discard a boost before natural lock.
        if self.boundary || g.total_rotations <= 30 || g.safe_lock_steps > 1 {
            self.mark_recharge(g, &mut descended);
        }
        (possible, used_deadline)
    }

    // A fresh local charge need not mean a fresh lifetime count.
    fn mark_recharge(&mut self, g: &RealtimeGame, marked: &mut [bool]) {
        let upper = g.falling_y.round() == g.falling_y.ceil();
        marked.fill(false);
        let mut stack = Vec::with_capacity(self.len());
        let mut push = |j: usize, stack: &mut Vec<usize>| {
            if !marked[j] {
                marked[j] = true;
                stack.push(j);
            }
        };
        for (i, v) in self.vertices.iter().enumerate() {
            // One-row links carry the first new low down the whole ray.
            // A restored first probe can enter directly on support.
            // At the upper edge it must cross a row to do so, erasing
            // Spin. Kicking onto support alone never sets a new low.
            let direct = self.boundary && (!upper || v.pose.1 == Spin::None);
            let y = v.pose.0.y;
            if y < v.highest_low && (direct || !v.below.is_empty()) {
                push(i, &mut stack);
            } else if let Some(&j) = self.below(v).get(usize::from(y.abs_diff(v.highest_low))) {
                push(j, &mut stack);
            }
            if v.below.is_empty()
                && self.incoming(v).iter().any(|&(from, e)| {
                    matches!(e, Edge::Slam) && y < self.vertices[usize::from(from)].highest_low
                })
            {
                push(i, &mut stack);
            }
        }
        while let Some(i) = stack.pop() {
            let v = &self.vertices[i];
            if let Some(&j) = self.below(v).first() {
                push(j, &mut stack);
            }
            for &(j, edge) in self.exits(v) {
                if !matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    push(usize::from(j), &mut stack);
                }
            }
        }
        for (v, &flag) in self.vertices.iter_mut().zip(marked.iter()) {
            v.may_recharge = flag;
        }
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

    pub(super) fn index_of(&self, b: Body) -> Option<usize> {
        let i = self.index[b.held as usize][phase_index(b.pose, b.spin)];
        (i != u16::MAX).then_some(usize::from(i))
    }

    pub(super) fn controls(&self, b: Body) -> Option<&Controls> {
        self.vertex_of(b).map(|i| &self.vertices[i].controls)
    }

    pub(super) fn double_probe(&self, b: Body) -> Option<super::Probe> {
        if b.phase() < Body::DOUBLE_PROBE
            || kick_row(b.pose, f64::from_bits(b.y), b.total.into()) != b.pose.y
        {
            return None;
        }
        let controls = self.vertices[self.index_of(b)?].controls;
        let steps = (controls.clearance >= 2).then(|| controls.clearance - 1);
        Some(super::Probe { controls, steps })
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
            let Some(out) = controls.turn(b.pose, d) else {
                continue;
            };
            if out.state.y != b.pose.y || !allow_kick && out.test != 1 {
                continue;
            }
            let via = self.index[b.held as usize][phase_index(out.state, out.spin)];
            if let Some(back) = self.vertices[via as usize].controls.turn(out.state, 4 - d)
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
    fn productive(&self, g: &RealtimeGame, goal: &[bool], spent_low: Option<i8>) -> Vec<usize> {
        let mut cost = vec![usize::MAX; self.len()];
        let mut pending = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if goal[i] || spent_low.is_some_and(|low| v.pose.0.y < low) {
                cost[i] = 0;
                pending.push_back(i);
            }
        }
        let soft = if g.timing.sdf == 41 {
            40.
        } else {
            (g.gravity / 10.).max(0.05) * f64::from(g.handling.sdf)
        };
        let minimum = minimum_travel(g.gravity, 0);
        while let Some(i) = pending.pop_front() {
            let v = &self.vertices[i];
            let due = cost[i];
            let mut relax = |from: usize, beats| {
                if beats < cost[from] {
                    cost[from] = beats;
                    pending.push_back(from);
                }
            };
            for &(from, edge) in self.incoming(v) {
                let beats = match edge {
                    Edge::Shift | Edge::Hold => due.max(1),
                    Edge::Slam | Edge::HoldSlam if due > 0 && !g.handling.may_20g => continue,
                    _ => due,
                };
                relax(usize::from(from), beats);
            }
            if due == 0 && spent_low.is_none() {
                for from in v.above() {
                    relax(from, 0);
                }
                continue;
            }
            // Above 20G even the shortest fall spans two rows. With
            // full pressure and strictly more than two rows of travel,
            // landing in either row locks unless this is a new record.
            let contact = v.below.is_empty();
            let blocked = contact && spent_low.is_some_and(|low| v.pose.0.y >= low && !goal[i]);
            let skip = if blocked { 2 } else { usize::from(!contact) };
            let mut row = v;
            for gap in 1usize.. {
                if !blocked || gap as f64 + 0.0000001 >= minimum {
                    // Before 20G, a soft drop that overshoots an airborne
                    // exit leaves only natural gravity. Even at full charge
                    // it crosses at most ceil(2 + 1.65) rows per beat.
                    let lead = if due == 0 && gap > skip {
                        0
                    } else if contact && !blocked || soft <= gap as f64 + 1.000003 {
                        due + 1
                    } else {
                        // A restored whole probe can cross one extra row.
                        due + (gap - usize::from(self.boundary)).div_ceil(4).max(1)
                    };
                    for from in row.above() {
                        relax(from, lead);
                    }
                }
                // The first two free predecessors cover both parities.
                // All higher ones follow by further two-row descents.
                if due == 0 && gap >= skip + 2 {
                    break;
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

    // Without instant shifts the only way down through these rows is
    // gravity. An integer launch can use a different kick test row.
    fn open_above(&self, g: &RealtimeGame, y: i8) -> bool {
        let root = g.game.active();
        let blocked = !self.free_rows[g.game.hold_used() as usize];
        kick_row(root, g.falling_y, g.total_rotations) == root.y
            && y >= -3
            && blocked >> (y + 3) == 0
    }

    // Maximal rotation count still compatible with a requested exit.
    // Carry each speed limit back through the turns leading into it.
    fn turn_limits(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        instant: bool,
        horizon: usize,
        finish: Option<(Time, f64)>,
        after_record: Option<&[Option<u8>]>,
    ) -> Vec<Vec<Option<u8>>> {
        // Invert the minimum travel once for each clearance on the board.
        // Excess is tested against the unrounded clearance. Whole
        // probes cannot cross fewer rows even when the phase rounds up.
        let limits = |gravity| -> [i16; 40] {
            let mut turns = -1i16;
            std::array::from_fn(|rows| {
                while turns < 63 && minimum_probe(gravity, (turns + 1) as u8) <= rows as f64 {
                    turns += 1;
                }
                turns
            })
        };
        let limit = limits(g.gravity);
        // Even one ulp of excess can force a capped landing before
        // the terminal taps. Use the slowest final step in the window.
        let mut last = limit;
        if let Some((first, gravity)) = finish {
            let wait = first.ticks() - 5;
            let span = (g.now.ticks() + 5 * horizon as u64 - first.ticks()).min(45);
            let duration = (0..=span)
                .step_by(5)
                .map(|dt| {
                    let sub = (wait + dt) % 50;
                    (sub + 5) as f64 / 50. - sub as f64 / 50.
                })
                .fold(1., f64::min);
            for (rows, cap) in last.iter_mut().enumerate() {
                while *cap >= 0
                    && gravity * duration + 0.5 * duration * f64::from((*cap - 30).max(0))
                        > rows as f64
                {
                    *cap -= 1;
                }
            }
        }
        let root = g.game.active();
        // If this is the final beat of a frame and the opening taps
        // cannot leave their row, all other rows start after its raise.
        let later = if !instant
            && g.game.hold_used()
            && g.now.ticks() % 50 == 45
            && self.open_above(g, root.y)
        {
            let mut next = g.gravity;
            crate::rules::finish_gravity_frame(&mut next, g.now.logic_frame_floor() + 1);
            limits(next)
        } else {
            limit
        };
        let mut cap = goal
            .iter()
            .map(|&hit| if hit { 63i16 } else { -1 })
            .collect::<Vec<_>>();
        // An excess in a restored snapshot can postpone saturation, but
        // does not reduce the speed of an already charged flight.
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let unspent = i16::from(MAX_LOCK_RESETS - 1 + excess);
        // With an expiring timer the first descent below the record
        // still has to survive its own excess. Only a later tap can
        // release that timer. Grant any live continuation after the fall.
        if let Some(after) = after_record {
            for (i, v) in self.vertices.iter().enumerate() {
                if v.pose.0.y < g.lowest_y && !v.below.is_empty() && after[i].is_some() {
                    cap[i] = cap[i].max(limit[1]);
                }
            }
        }
        let mut result: Vec<Vec<Option<u8>>> = Vec::new();
        let mut queue = VecDeque::with_capacity(self.len());
        queue.extend(
            cap.iter()
                .enumerate()
                .filter_map(|(i, &speed)| (speed >= 0).then_some(i)),
        );
        // Reverse Hold only leaves the replacement. With no exit on
        // that branch, none of its columns can acquire a speed limit.
        let held = g.game.hold_used()
            || after_record.is_some()
            || queue.iter().any(|&i| self.vertices[i].pose.2);
        for left in 0..=horizon {
            if let Some(prev) = result.last() {
                for (i, v) in self.vertices.iter().enumerate() {
                    let mut best = cap[i];
                    if best == 63 || !held && v.pose.2 {
                        continue;
                    }
                    let limit = if v.pose.0.y == root.y { &limit } else { &later };
                    // Deeper exits have more room for boost and may
                    // reset the charge entirely. Stop at saturation.
                    for (k, &j) in self.below(v).iter().enumerate().rev() {
                        let y = self.vertices[j].pose.0.y;
                        let record =
                            after_record.is_some_and(|after| y < g.lowest_y && after[j].is_some());
                        let speed = prev[j].map_or(-1, i16::from);
                        if speed < 0 && !record {
                            continue;
                        }
                        let rows = k + 1;
                        let keeps = y >= v.highest_low && !goal[j] && !record;
                        let mut bound = if keeps { speed } else { 63 };
                        if rows < v.below.len() {
                            // Even the lowest phase must stop before the next row.
                            bound = bound.min(limit[rows + 1]);
                        } else if keeps || after_record.is_some() && !goal[j] {
                            // Excess travel on support would force a different lock.
                            let budget = if after_record.is_some() {
                                -1
                            } else if v.keeps_excess {
                                unspent
                            } else {
                                i16::from(MAX_LOCK_RESETS - 1)
                            };
                            let stop = if left == 1 {
                                last[rows].min(limit[rows])
                            } else {
                                limit[rows]
                            };
                            bound = bound.min(budget.max(stop));
                        }
                        best = best.max(bound);
                        if best == 63 {
                            break;
                        }
                    }
                    if cap[i] < best {
                        cap[i] = best;
                        queue.push_back(i);
                    }
                }
                // Earlier segments use the whole window, even if the
                // stricter final-contact layer made no improvement.
                if queue.is_empty() && (left > 1 || last == limit) {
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
                let speed = cap[i];
                for &(src, edge) in self.incoming(v) {
                    let src = usize::from(src);
                    if cap[src] == 63 || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam) {
                        continue;
                    }
                    let bound = if speed == 63 || edge.resets(&self.vertices[src], y) {
                        63
                    } else if matches!(edge, Edge::Turn | Edge::Kick) {
                        speed - 1
                    } else {
                        speed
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
    ) -> Rc<Floors> {
        // Every prefix depends on the permitted slams and row range,
        // not on the remaining targets. Only a fixed point can also
        // serve a shorter window without changing its prefix bound.
        let mut cached = self.forced_floors[instant as usize].borrow_mut();
        if let Some(p) = cached.as_ref() {
            if p.rows == rows && (p.settled || p.result.stable == horizon) {
                return p.result.clone();
            }
            if p.rows != rows || p.result.stable > horizon {
                *cached = None;
            }
        }
        const CAP: u8 = MAX_LOCK_RESETS;
        let mut queue = VecDeque::with_capacity(self.len());
        let first = cached.as_ref().map_or(0, |p| p.result.stable + 1);
        let pass = cached.get_or_insert_with(|| {
            let mut current = vec![u8::MAX; self.len()];
            // Expiring and capped paths both lock on excess. A new low or
            // Hold can release this pressure; both already reset the floor.
            current[0] = if !self.boundary && expiring(g.lock_resets, g.locking) {
                CAP
            } else {
                g.lock_resets.min(CAP)
            };
            queue.push_back(0);
            for &i in &self.lowered {
                current[i] = current[i].min((g.lock_resets + 1).min(CAP));
                queue.push_back(i);
            }
            FloorPass {
                rows,
                current,
                falls: Vec::with_capacity(self.len()),
                result: Rc::new(Floors {
                    uncapped: vec![usize::MAX; self.len()],
                    stable: 0,
                }),
                settled: false,
            }
        });
        let current = &mut pass.current;
        let falls = &mut pass.falls;
        // A refined target set can be priced while its caller still
        // needs the old horizon's uncapped times.
        let result = Rc::make_mut(&mut pass.result);
        for elapsed in first..=horizon {
            // Only improvements need a new descent. Keep their counts
            // from the preceding cut so a fall cannot feed another here.
            for (i, count) in falls.drain(..) {
                let i = usize::from(i);
                let v = &self.vertices[i];
                if v.pose.0.y < v.highest_low && current[i] != 0 {
                    current[i] = 0;
                    queue.push_back(i);
                }
                let ray = self.below(v);
                let mut descend = |j: usize| {
                    let n = if self.vertices[j].pose.0.y < v.highest_low {
                        0
                    } else {
                        count
                    };
                    if n < current[j] {
                        current[j] = n;
                        queue.push_back(j);
                    }
                };
                for &j in ray.iter().take(rows) {
                    descend(j);
                }
                // Infinite soft drop reaches support even when the
                // intervening airborne rows cannot be reached in a beat.
                if ray.len() > rows {
                    descend(ray[ray.len() - 1]);
                }
            }
            if queue.is_empty() {
                break;
            }
            result.stable = elapsed;
            while let Some(from) = queue.pop_front() {
                let u = &self.vertices[from];
                if current[from] < CAP {
                    result.uncapped[from] = result.uncapped[from].min(elapsed);
                }
                if !u.below.is_empty() {
                    falls.push((from as u16, current[from]));
                }
                for &(i, e) in self.exits(u) {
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
        }
        pass.settled = result.stable < horizon;
        pass.result.clone()
    }

    // The O cannot kick. Slams, blocked waits and infinite soft drop
    // translate by whole rows. Round up the maximum natural travel
    // per beat to cover every intermediate row of an uncut wait.
    fn o_grid(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        phase: u32,
        peak: f64,
        segments: &[Segment; 10],
    ) -> PhaseGrid {
        let rows = |gravity: f64| ((gravity + 16.5) / 10.).ceil() as usize;
        let opening = rows(g.gravity);
        let later = rows(peak);
        let boundary = 10 - (g.now.ticks() % 50 / 5) as usize;
        let mut first = vec![usize::MAX; self.len()];
        let mut work = VecDeque::from([0]);
        first[0] = 0;
        while let Some(i) = work.pop_front() {
            let v = &self.vertices[i];
            let t = first[i];
            let column = self.below(v);
            let taps = self.exits(v).iter().map(|&(j, _)| usize::from(j));
            for j in taps.chain(column.last().copied()) {
                if t < first[j] {
                    first[j] = t;
                    work.push_front(j);
                }
            }
            // The wait ending the frame still uses the opening rate.
            // Reaching i earlier never costs more: two beats already
            // allow four rows, the largest single step below 20G.
            let reach = if t < boundary { opening } else { later };
            for &j in column.iter().take(reach) {
                if t + 1 < first[j] {
                    first[j] = t + 1;
                    work.push_back(j);
                }
            }
        }
        // Rotation boost contributes a multiple of .05. Bound the
        // residue of all full waits together by the min/peak gravity,
        // allowing for a rounded step and an integer nudge per beat.
        let mut upper: [u32; 10] = std::array::from_fn(|t| {
            if t == 0 {
                return phase + 3;
            }
            let span = &segments[t - 1];
            let error = 3 * t as u32;
            let lo = phase + span.min_travel;
            let hi = phase + span.natural + error;
            if lo >= error && (lo - error) / TURN_STEP == hi / TURN_STEP {
                ROW - TURN_STEP + hi % TURN_STEP
            } else {
                ROW
            }
        });
        if opening != later {
            // Waiting for the rise may use fewer phase-changing beats
            // than the geometric first-arrival time.
            for i in 1..upper.len() {
                upper[i] = upper[i].max(upper[i - 1]);
            }
        }
        let first_lock = first
            .iter()
            .zip(goal)
            .filter_map(|(&t, &hit)| hit.then_some(t))
            .min()
            .unwrap_or(usize::MAX);
        PhaseGrid {
            first,
            first_lock,
            upper,
        }
    }

    // The infinite soft drop changes only whole rows. An airborne
    // wait adds natural travel plus a multiple of .05; a kick can
    // restart that sum at .1. Bound the residue after at most t
    // moving beats, including those paid in one uncut interval.
    fn phase_floor(&self, g: &RealtimeGame, peak: f64) -> Option<[u32; 10]> {
        if self.boundary || !Self::high_stack(g) || peak > 400. {
            return None;
        }
        let y = g.falling_y * f64::from(ROW);
        let start = (y.round() as i64).rem_euclid(i64::from(ROW)) as u32;
        // A compulsory whole probe rounds the launch before applying any
        // fraction. At the upper edge Regular already proves that even
        // a translated height rounds into the last microcell of the row.
        let error = y - y.round();
        if start == 0
            || error.abs() >= 0.00001
                && (minimum_probe(g.gravity, 0) < 1.
                    || error.abs() >= 0.4999 && !(start == ROW - 1 && error > 0.))
        {
            return None;
        }
        let mut lo = u32::MAX;
        let mut hi = 0;
        for beats in 1..=10 {
            let dt = f64::from(beats) / 10.;
            let least = (g.gravity * dt * f64::from(ROW) + 0.4999) as u32;
            let most = (peak * dt * f64::from(ROW) + 0.5001) as u32 + 1;
            lo = lo.min(least / beats);
            hi = hi.max(most.div_ceil(beats));
        }
        let mut least = if g.total_rotations <= 30 {
            start.min(ROW / 10)
        } else {
            start
        };
        Some(std::array::from_fn(|t| {
            if t != 0 {
                let residue = |x: u32| {
                    let a = x + lo * t as u32;
                    // The last integer nudge moves from residue zero
                    // to one microcell, never into a new .05 interval.
                    let b = x + hi * t as u32 - 1;
                    if a / TURN_STEP == b / TURN_STEP {
                        a % TURN_STEP
                    } else {
                        0
                    }
                };
                least = least.min(residue(start));
                if g.total_rotations <= 30 {
                    least = least.min(residue(ROW / 10));
                }
            }
            least
        }))
    }

    fn paid_rows(&self, floor: i8) -> Vec<u8> {
        let mut steps = vec![u8::MAX; self.len()];
        let mut queue = VecDeque::from([0]);
        steps[0] = 0;
        while let Some(i) = queue.pop_front() {
            let v = &self.vertices[i];
            let d = steps[i];
            for &(j, edge) in self.exits(v) {
                let j = usize::from(j);
                if steps[j] > d && matches!(edge, Edge::Turn | Edge::Kick | Edge::Shift) {
                    steps[j] = d;
                    queue.push_front(j);
                }
            }
            if let Some(&j) = self.below(v).first()
                && self.vertices[j].pose.0.y >= floor
                && steps[j] > d + 1
            {
                steps[j] = d + 1;
                queue.push_back(j);
            }
        }
        steps
    }

    // Before the first new low, a soft drop locks on its ray unless
    // it took the untouched entry already priced by run().
    // Otherwise gravity must pay for a path to a goal ray, or to a
    // launch that can set a record with one more positive wait.
    pub(super) fn pressure_prices<'a>(
        &'a self,
        g: &'a RealtimeGame,
        deadline: u64,
    ) -> impl Fn(Target) -> u16 + 'a {
        let steps = self.paid_rows(g.lowest_y);
        let root = g.game.active();
        let base = super::height_origin(root.piece) - f64::from(root.y) - 1.;
        let mut release = u8::MAX;
        for (v, &d) in self.vertices.iter().zip(&steps) {
            if let Some(&j) = self.below(v).last()
                && self.vertices[j].pose.0.y < g.lowest_y
            {
                release = release.min(d);
            }
        }
        move |key| {
            let mut direct = u8::MAX;
            for (v, &d) in self.vertices.iter().zip(&steps) {
                // A hard drop keeps Spin; a row crossing erases it.
                if d < direct
                    && (v.target == key
                        || self
                            .below(v)
                            .last()
                            .is_some_and(|&j| self.vertices[j].target == key))
                {
                    direct = d;
                }
            }
            // Ignore integer translations. In this coordinate a fresh
            // kick can raise the phase to .1. Grant it before every
            // beat: max(y, floor(y)+.1) is monotone and the initial
            // integer includes the extra row of a lowered kick.
            let mut far = g.falling_y;
            let mut clock = g.clock();
            let mut due = 1u16;
            while u64::from(due) <= deadline && far < base + f64::from(release) {
                far = far.max(far.floor() + 0.1)
                    + clock.gravity / 10.
                    + 1.65
                    + 2. * crate::movegen::timed::ROUNDING;
                clock.advance(1);
                if g.handling.instant(clock.gravity, true) {
                    break;
                }
                if far >= base + f64::from(direct) {
                    // A natural lock with Spin must already be on its
                    // target ray before the last wait. A crossing erases it.
                    due += u16::from(key.1.1 != Spin::None && due < u16::from(g.safe_lock_steps));
                    break;
                }
                due += 1;
            }
            due
        }
    }

    pub(super) fn slice<'a>(
        &'a self,
        g: &'a RealtimeGame,
        goals: &VisitSet<Target>,
        earliest: Time,
        end: Time,
    ) -> Slice<'a> {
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
        let mut finish_gravity = g.gravity;
        let mut first_slam = g.is_20g(true).then_some(0);
        let mut mandatory_at = None;
        let first = g.now.logic_frame_floor().max(crate::rules::GRAVITY_MARGIN) + 1;
        for frame in first..=last.logic_frame_floor() {
            let before = peak;
            crate::rules::finish_gravity_frame(&mut peak, frame);
            if frame * 50 < earliest.ticks() {
                finish_gravity = peak;
            }
            let here = ((frame * 50 - g.now.ticks()) / 5) as usize;
            if first_slam.is_none() && g.handling.instant(peak, true) {
                first_slam = Some(here);
            }
            if before < 20. && peak >= 20. {
                mandatory_at = Some((here, peak));
            }
        }
        let sdf = f64::from(g.handling.sdf);
        let infinite = g.timing.sdf == 41;
        let free = first_slam.is_some();
        // A plain airborne pose and its support project to the same
        // lock. Only Spin needs a separate target lookup on that ray.
        let mut goal = self
            .vertices
            .iter()
            .map(|v| (v.below.is_empty() || v.pose.1 != Spin::None) && goals.contains(&v.target))
            .collect::<Vec<_>>();
        for (i, v) in self.vertices.iter().enumerate() {
            if v.pose.1 == Spin::None
                && let Some(&j) = self.below(v).last()
            {
                goal[i] = goal[j];
            }
        }
        let mandatory = mandatory_at.map(|(first, gravity)| Mandatory {
            first,
            tail: (((earliest - g.now).ticks() / 5) as usize).saturating_sub(first),
            before: self.productive(g, &goal, None),
            spent: g
                .game
                .hold_used()
                .then(|| self.productive(g, &goal, Some(g.lowest_y))),
            // Keep equality: a whole landing with no excess does not lock.
            force_two: gravity > 20.000001,
        });
        // On the microcell grid, whole steps and translations keep the
        // fraction. A natural wait rounds only its final partial step;
        // boost adds an integer multiple of 50,000 microcells. Reserve
        // one more for the client's nudge across an exact integer.
        let min_phase = self.phase_floor(g, peak);
        let quantized = min_phase.is_some();
        let segments: [Segment; 10] = std::array::from_fn(|i| {
            let span = (i + 1) as f64 / 10.;
            let upper = |d: f64| ((d + 0.000003).min(40.) * f64::from(ROW)).ceil() as u32;
            let minimum = |d: f64| ((d - 0.000003).min(40.) * f64::from(ROW)) as u32;
            let soft = |gravity: f64| (gravity * span).max(0.05) * sdf;
            let natural = if quantized {
                (peak * span * f64::from(ROW) + 0.5001) as u32 + 1
            } else {
                upper(peak * span)
            };
            let min_travel = if quantized {
                (g.gravity * span * f64::from(ROW) + 0.4999) as u32
            } else {
                minimum(g.gravity.min(400.) * span)
            };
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
        // Below an open record the first fall has cleared the restored
        // surplus. Charging beyond 30 now rules out any later .1 reset.
        let low = g.lowest_y.min(g.game.active().y);
        let excess_floor = if !free && self.open_above(g, low) {
            low
        } else {
            i8::MIN
        };
        let one_row = if infinite {
            peak <= 1.
        } else {
            peak.max(0.05) * sdf <= 1.
        };
        // The last-wait masks usually suffice for a single wait. On a
        // high stack also couple the pressure cap to the launch phase.
        let single = horizon == 1 && !self.boundary && !Self::high_stack(g);
        let turns = if single {
            vec![vec![Some(63); self.vertices.len()]]
        } else {
            self.turn_limits(
                g,
                &goal,
                free,
                horizon,
                (hard && !free).then_some((earliest, finish_gravity)),
                None,
            )
        };
        let before_record = (!hard
            && !free
            && !self.boundary
            && horizon > 1
            && expiring(g.lock_resets, g.locking)
            && goals.iter().all(|key| key.0 == g.game.hold_used()))
        .then(|| {
            self.turn_limits(
                g,
                &goal,
                false,
                horizon,
                None,
                turns.last().map(Vec::as_slice),
            )
            .pop()
            .unwrap()
        });
        let floors = infinite.then(|| {
            if single {
                Rc::new(Floors {
                    uncapped: vec![0; self.len()],
                    stable: 0,
                })
            } else {
                let rows = (segments[0].natural + MAX_BOOST).div_ceil(ROW);
                self.reset_floor(g, free, horizon, rows as usize)
            }
        });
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
        let intermediate = horizon > 1
            && (!self.boundary && !hard || covered && !free && g.safe_lock_steps > 1)
            && segments[(horizon - 2).min(9)].min_soft > ROW;
        let restored =
            self.boundary && !free && horizon > 1 && g.lock_resets + 1 >= MAX_LOCK_RESETS;
        let mut contact = Floors {
            uncapped: Vec::new(),
            stable: 0,
        };
        if !infinite && (capped || intermediate || restored) {
            // For finite soft drop every descent is admitted here.
            let mut floors = None;
            let root = g.game.active();
            let imminent = expiring(g.lock_resets, g.locking);
            contact.uncapped = self
                .vertices
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let j = self.below(v).last().copied().unwrap_or(i);
                    if goal[j] || turns.last().unwrap()[i].is_none() {
                        return 0;
                    }
                    let keeps = self.vertices[j].pose.0.y >= v.highest_low;
                    // A lowered first kick may bypass the ordinary graph.
                    // Until Hold or a new low, a different column or turn
                    // still costs a reset. An expiring timer survives even
                    // a record set during this last descent.
                    let (p, _, held) = v.pose;
                    let carries = held == g.game.hold_used() && !v.may_recharge;
                    let forced = restored
                        && carries
                        && (imminent
                            || keeps
                                && (g.lock_resets >= MAX_LOCK_RESETS
                                    || p.x != root.x
                                    || p.piece != crate::Piece::O && p.rot != root.rot));
                    if forced {
                        usize::MAX
                    } else if keeps && (capped || intermediate) {
                        let f =
                            floors.get_or_insert_with(|| self.reset_floor(g, free, usize::MAX, 40));
                        let first = f.uncapped[i];
                        if first <= horizon {
                            contact.stable = contact.stable.max(first);
                        }
                        first
                    } else {
                        0
                    }
                })
                .collect();
        }
        let forced_kick = vec![false; self.vertices.len()];
        // In a short safety window, reaching the target's height and
        // actually locking there can require two different cuts. At ten
        // rows per beat even a full frame with boost stays below the
        // 128-row bound for rounding in ApproachHeight.
        let natural =
            (g.safe_lock_steps > 1 && !infinite && !free && (peak / 10.).max(0.05) * sdf <= 10.)
                .then(OnceCell::new);
        // A blocked boundary probe can lock above support. Once those
        // signatures are settled, all remaining exits have a geometric
        // contact. A new Hold branch always starts at a regular height.
        let need_hold = !g.game.hold_used() && goals.iter().all(|key| key.0);
        // Without a slam, a blocked upper probe can keep its pose
        // until hard drop opens. Grant that idle step on one-row rays.
        // Unsupported targets still need the raw search.
        let upper = g.falling_y.round() == g.falling_y.ceil();
        let supported = || {
            goals.iter().all(|target| {
                self.vertices
                    .iter()
                    .any(|v| v.below.is_empty() && v.target == *target)
            })
        };
        let boundary_filter = self.boundary
            && (self.open_start && !free
                || need_hold
                || (!hard || !free && upper || Self::high_stack(g) && g.gravity < 20.)
                    // Whole translations at the upper edge can round
                    // to an integer but cannot change its ceil. Grant
                    // the lowered kick separately in allows.
                    && (covered || upper)
                    && supported());
        let mut terminal = vec![Need::NEVER; self.vertices.len()];
        let mut hold_only = vec![hard && !self.boundary];
        // Hold cannot contribute if every outstanding signature is on
        // the original branch. A regular row crossing enters plain Spin.
        let current_only = goals.iter().all(|key| key.0 == g.game.hold_used());
        let mut buried = hard && current_only && !self.boundary && !free;
        let mut queue = VecDeque::with_capacity(self.len());
        let mut highest = i8::MIN;
        if hard {
            // The zero-wait turn layer is the same tap closure: every
            // reachable exit accepts all turns and either phase. Rebuild
            // it only if skipped or if natural 20G removes plain shifts.
            let mandatory = horizon == 1 && peak >= 20.;
            let rebuild = single || mandatory;
            for (i, &hit) in goal.iter().enumerate() {
                if hit {
                    hold_only[0] &= self.vertices[i].pose.2;
                    buried &= self.vertices[i].above().next().is_none();
                }
                if rebuild {
                    if hit {
                        terminal[i] = Need::ANY;
                        queue.push_back(i);
                    }
                } else if turns[0][i].is_some() {
                    terminal[i] = Need::ANY;
                    highest = highest.max(self.vertices[i].pose.0.y);
                }
            }
            if rebuild {
                highest = self.close(&mut terminal, free, mandatory, |_| false, &mut queue);
            }
        }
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
        let phase_ceiling = (g.game.active().piece == crate::Piece::O
            && peak < 20.
            && Self::high_stack(g)
            && Body::read(g, true).regular())
        .then(|| self.o_grid(g, &goal, phase, peak, &segments));
        // Without Hold, instant shifts or lowered kick tests, every
        // descent follows this graph. Only gravity pays for rows;
        // even a kick across two rows costs zero.
        let paid = (hard
            && !free
            && !infinite
            && horizon > 1
            && g.safe_lock_steps > 1
            && g.lowest_y < g.game.active().y
            && current_only
            && (!self.boundary || upper && g.falling_y.fract() != 0.))
            .then(|| self.paid.get_or_init(|| self.paid_rows(i8::MIN)).as_slice());
        // After kick immunity, taps preserve the fraction. Track paid
        // progress on the microcell grid over every legal split. Full
        // charge guarantees a whole first step in the relaxed flight.
        let mut first_flight = 0;
        if let Some(dist) = paid
            && g.total_rotations > 30
            && (!self.boundary || supported())
            && let Some(required) = dist
                .iter()
                .zip(&goal)
                .filter_map(|(&d, &hit)| hit.then_some(u32::from(d) * ROW))
                .min()
        {
            let mut far = [0u32; 11];
            let end = horizon.min(10);
            let mut clock = g.clock();
            let phase = Body::read(g, g.game.hold_used()).phase();
            // Round toward the upper side of a tie. The nudge belongs
            // only to integer endpoints, not to every elapsed beat.
            let nudge = |y: u32| y + u32::from(y.is_multiple_of(ROW));
            far[0] = nudge((phase * f64::from(ROW) + 0.5001) as u32);
            for i in 0..end {
                if far[i] >= required {
                    break;
                }
                let sub = (clock.now.ticks() % 50 / 5) as usize;
                for dt in 1..=(end - i).min(10 - sub) {
                    let span = (sub + dt) as f64 / 10. - sub as f64 / 10.;
                    let distance = g.fall_rates(clock.gravity, span)[1] + 16.5 * span;
                    let y = far[i] + (distance * f64::from(ROW) + 0.5001) as u32;
                    far[i + dt] = far[i + dt].max(nudge(y));
                }
                clock.advance(1);
            }
            first_flight = far[..=end].iter().take_while(|&&y| y < required).count();
        }
        let mut active = Vec::with_capacity(self.len());
        active.extend(
            turns
                .last()
                .unwrap()
                .iter()
                .enumerate()
                .filter_map(|(i, cap)| cap.map(|_| i)),
        );
        Slice {
            graph: self,
            game: g,
            peak,
            finish_gravity,
            horizon,
            last: last::Gates::default(),
            openings: approach::Openings::default(),
            natural,
            mandatory,
            levels: vec![Level::new(terminal, 0, highest)],
            hold_only,
            need_hold,
            active,
            turns,
            before_record,
            paid,
            first_flight,
            floors,
            contact,
            pressure: OnceCell::new(),
            // If every goal is on the current branch, Hold can never
            // return to it. Every supported lock must enter a goal ray;
            // leave stalled raw locks above support to the ordinary search.
            safety: g.safe_lock_steps != 0
                && (horizon >= 2 || g.safe_lock_steps == 1)
                && (earliest - g.now).ticks() <= 15
                && current_only
                // Price each segment independently. A slam from the
                // upper edge can clear an inherited charge; without
                // it a boosted opening can overrun every one-row ray.
                && (kick_crosses(g.gravity)
                    || first_slam == Some(0) && charged_rim(Body::read(g, true))
                    || g.safe_lock_steps == 1
                        && horizon <= 2
                        && !free
                        && !infinite
                        && minimum_probe(g.gravity, g.rotation_resets) > 1.)
                && g.spin == Spin::None
                && (!self.boundary || supported()),
            boundary_filter,
            two_falls: false,
            goal,
            segments,
            phase_ceiling,
            min_phase,
            // The first whole probe either fixes the microcell or
            // locks the spent piece. No raw height can survive it.
            settled_after_wait: self.boundary
                && peak <= 400.
                && Self::high_stack(g)
                && g.lock_resets >= MAX_LOCK_RESETS
                && minimum_probe(g.gravity, g.rotation_resets) >= 1.,
            initial,
            excess,
            excess_floor,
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
    // Pressure and phase often rule out every approach in a window.
    // Compute the more expensive setup bounds only for survivors.
    fn build_natural(&self) -> Natural {
        let graph = self.graph;
        let g = self.game;
        let goal = &self.goal;
        let speed = self.segments[0].soft + MAX_BOOST;
        let sdf = f64::from(g.handling.sdf);
        let mut pending = VecDeque::new();
        let mut approach = vec![
            ApproachRows {
                highest_target: i8::MIN,
                rows: u8::MAX,
                tapped: false,
                contact: i8::MIN,
            };
            graph.len()
        ];
        let mut impact = [[i32::from(i8::MIN) * ROW as i32; 2]; 7];
        let mut needs_setup = false;
        let mut coast = [i8::MIN; 2];
        for (i, v) in graph.vertices.iter().enumerate() {
            if goal[i] && v.below.is_empty() {
                needs_setup |= v.pose.2 != g.game.hold_used() || v.pose.0.y < g.lowest_y;
                approach[i].highest_target = v.pose.0.y;
                approach[i].rows = 0;
                pending.push_back(i);
            } else if !self.hard
                && let Some(&bottom) = graph.below(v).last()
                && goal[bottom]
            {
                let y = &mut coast[usize::from(v.pose.2)];
                *y = (*y).max(v.pose.0.y);
                let gap = v.below.len() as u32 * ROW;
                if gap <= speed {
                    approach[i].contact = graph.vertices[bottom].pose.0.y;
                    pending.push_back(i);
                }
                // Contact needs a probe past the whole clearance.
                let dt = gap.div_ceil(speed).max(2);
                if let Some(layer) = impact.get_mut(dt as usize) {
                    let bound = &mut layer[v.pose.2 as usize];
                    let y = i32::from(v.pose.0.y) * ROW as i32;
                    *bound = (*bound).max(y - ((dt - 1) * speed) as i32);
                }
            }
        }
        for t in 3..impact.len() {
            let previous = impact[t - 1];
            for (height, earlier) in impact[t].iter_mut().zip(previous) {
                *height = (*height).max(earlier);
            }
        }
        // Propagate the highest reachable target and the fewest
        // paid rows to any pose already at or below such a target.
        while let Some(i) = pending.pop_front() {
            let next = approach[i];
            let v = &graph.vertices[i];
            let mut relax = |from: usize, rows: u8| {
                let old = approach[from];
                let dest = &mut approach[from];
                dest.highest_target = old.highest_target.max(next.highest_target);
                dest.rows = if graph.vertices[from].pose.0.y <= dest.highest_target {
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
            for &(from, edge) in graph.incoming(v) {
                if matches!(edge, Edge::Turn | Edge::Kick | Edge::Shift) {
                    relax(usize::from(from), 0);
                }
            }
        }
        let mut ready = [i8::MIN; 2];
        let mut kick = [i8::MIN; 2];
        let mut lowest_entry = [i8::MAX; 2];
        for (v, route) in graph.vertices.iter().zip(&approach) {
            let (p, _, held) = v.pose;
            let branch = usize::from(held);
            if route.rows == 0 {
                ready[branch] = ready[branch].max(p.y);
            }
            // A supported entrance can catch any faster descent.
            // Without a vertical predecessor it cannot end a fall.
            if route.tapped && v.above != [u16::MAX; 3] {
                let bottom = if v.below.is_empty() { i8::MIN } else { p.y };
                lowest_entry[branch] = lowest_entry[branch].min(bottom);
            }
            if v.controls.turns.iter().flatten().any(|r| r.state.y < p.y) {
                kick[branch] = kick[branch].max(p.y);
            }
        }
        // A cold timer needs a setup cut before the impact.
        // A first new low on that cut leaves zero resets: it
        // must either reach support again by a tap or enter
        // a column from which the last wait can force contact.
        // If every goal is on this branch at or above the initial
        // record, no viable approach can need the new-low reservation.
        // A branch without a goal already fails the paid-row bound.
        let mut setup = Vec::new();
        if !self.hard && needs_setup {
            let mut initial = vec![Need::NEVER; graph.len()];
            let mut highest = i8::MIN;
            for (i, (v, a)) in graph.vertices.iter().zip(&approach).enumerate() {
                if a.tapped || v.pose.0.y <= a.contact {
                    highest = highest.max(v.pose.0.y);
                    initial[i] = Need::ANY;
                    pending.push_back(i);
                }
            }
            setup.push(initial);
            let step = Need {
                fresh: speed,
                immune: speed,
                radius: HALF_STEP,
            };
            for left in 1..self.horizon {
                // Grant the full per-beat distance even in an
                // uncut fall. Only actual rows along this ray
                // can lead into the following layer.
                let prev = &setup[left - 1];
                // The zero-row wait retains every previous exit. Its
                // taps were closed already, except for pending records.
                let mut cost = prev.clone();
                let reach = speed.div_ceil(ROW) as usize;
                let top = highest.saturating_add(reach as i8);
                for (i, v) in graph.vertices.iter().enumerate() {
                    if v.pose.0.y > top || prev[i] == Need::ANY {
                        continue;
                    }
                    let mut need = prev[i].ascent(0, step, false);
                    for (n, &j) in graph.below(v).iter().take(reach).enumerate() {
                        if need == Need::ANY {
                            break;
                        }
                        need.relax(prev[j].ascent(n as u32 + 1, step, false));
                    }
                    if need != prev[i] {
                        cost[i] = need;
                        pending.push_back(i);
                    }
                }
                highest =
                    highest.max(graph.close(&mut cost, false, false, |_| false, &mut pending));
                // An earlier successful fall may have earned the record
                // already. A kick alone cannot. Close these new exits
                // only on the following beat, retaining them thereafter.
                if left == 1 {
                    for (i, v) in graph.vertices.iter().enumerate() {
                        if v.pose.0.y <= approach[i].highest_target && cost[i] != Need::ANY {
                            highest = highest.max(v.pose.0.y);
                            cost[i] = Need::ANY;
                            pending.push_back(i);
                        }
                    }
                }
                setup.push(cost);
            }
        }
        // A swap starts cold. Grant a whole row of phase in
        // the travel bound, then test the actual .96 spawn
        // against every setup length before the final beat.
        let hold_setup = g.game.branch_start(true).map(|spawn| {
            let i = usize::from(graph.index[1][phase_index(spawn, Spin::None)]);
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
        let last = (self.peak * (0.1 + f64::EPSILON)).max(0.05) * sdf;
        Natural {
            start_beat: (g.now.ticks() % 50 / 5) as usize,
            last_coast: last.ceil() as u32 * ROW,
            coast,
            lowest_entry,
            impact,
            approach,
            setup,
            hold_setup,
            ready,
            kick,
        }
    }

    // Levels after the opening, the last reset-floor change and the
    // activation of instant shifts depend only on time remaining.
    fn prefix(&self) -> usize {
        self.floors
            .as_ref()
            .map_or(0, |f| f.stable)
            .max(self.contact.stable)
            .max(if self.paid.is_some() { 10 } else { 0 })
            .max(self.first_slam.unwrap_or(0))
            .max(self.min_phase.as_ref().map_or(0, |p| p.len()))
            .max(
                self.phase_ceiling
                    .as_ref()
                    .map_or(0, |grid| grid.upper.len()),
            )
            .max(1)
    }
    pub(super) fn next(
        &mut self,
        first: usize,
        end: usize,
        possible: impl Fn(&Self, usize) -> bool,
    ) -> Option<usize> {
        let first = self
            .phase_ceiling
            .as_ref()
            .map_or(first, |g| first.max(g.first_lock))
            .max(self.first_flight);
        if first > end {
            return None;
        }
        let entry = self.early_entry(end);
        if entry == Some(false) {
            return None;
        }
        let prefix = self.prefix();
        let full = self.paid.is_some()
            || self.hard && self.floors.is_some() && self.turns.last().unwrap()[0] == Some(63);
        for cut in first..=end {
            self.levels.truncate(self.shared + 1);
            self.hold_only.truncate(self.shared + 1);
            // A full-speed approach can pass the optimistic probe before
            // reset floors stabilise, leaving no reusable suffix. In steady
            // drift even the end cut may need just one translation.
            // A settled suffix has a tighter rounding budget than
            // the raw opening. Always price its first layer at zero.
            if cut < end && (!full || cut > prefix) && !self.settled_after_wait
                || self.levels[self.shared].shift != 0
            {
                for _ in self.shared..cut {
                    self.extend(prefix);
                }
                self.shared = cut;
                if !possible(self, cut) {
                    continue;
                }
            }
            self.through(cut);
            if possible(self, cut)
                && (cut == end && entry.is_some() || self.capped_entry(cut))
                && self.launch_live(cut)
                && self.live_record(cut)
            {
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
        let mut top = ROW.saturating_sub(travel);
        if !self.game.game.hold_used() {
            top = top.min(HOLD_PHASE);
        }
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
        let phases = if let Some(&floor) = self.min_phase.as_ref().and_then(|p| p.get(elapsed)) {
            [floor; 2]
        } else if elapsed == 0 {
            self.initial
        } else {
            [0; 2]
        };
        let activation = self.first_slam.filter(|&first| elapsed >= first);
        let instant = activation.is_some();
        let paid = self.paid.filter(|_| elapsed < 10);
        let carry = left > 1
            && paid.is_none()
            && left >= turns.len()
            && (instant || self.first_slam.is_none())
            && self.segments[0].min_travel + phases[0].max(phases[1]) < ROW;
        let previous = &self.levels[left - 1];
        // ANY propagates through every tap. If all those departures
        // remain active and no tap is added, their closure still holds.
        // At the terminal every such vertex has a turn cap already;
        // only compulsory slams can have removed ordinary shifts.
        let any_closed = !carry
            && paid.is_none()
            && if left == 1 {
                self.hard && !(self.horizon == 1 && self.peak >= 20.)
            } else {
                self.phase_ceiling.is_none()
                    && (!instant || activation == Some(0))
                    && previous
                        .base
                        .iter()
                        .zip(caps)
                        .all(|(need, cap)| cap.is_some() || *need != Need::ANY)
            };
        let mut retained = if carry { previous.highest } else { i8::MIN };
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
        if self.paid.is_some() {
            min_elapsed = min_elapsed.max(elapsed.min(10));
        }
        if let Some(grid) = &self.min_phase {
            min_elapsed = min_elapsed.max(grid.len());
        }
        let launch = if elapsed == 0 && self.excess != 0 && Graph::high_stack(self.game) {
            self.game.game.active().y
        } else {
            i8::MAX
        };
        // Above this band no finite wait can reach a previous exit,
        // even using a full row of phase and the fastest charge.
        let highest_departure = if floors.is_none() {
            self.levels
                .iter()
                .rev()
                .zip(&self.segments)
                .enumerate()
                .map(|(k, (prev, segment))| {
                    let reach = segment.soft + (k as u32 + 1) * MAX_BOOST;
                    prev.highest.saturating_add((reach / ROW) as i8 + 1)
                })
                .max()
                .unwrap()
        } else {
            i8::MAX
        };
        let mut full = VecDeque::new();
        for &i in &self.active {
            let Some(cap) = caps[i] else { continue };
            let v = &graph.vertices[i];
            // Until a record, no earlier wait can have had more boost
            // than this departure. Subtract the base travel first.
            let debt = if let Some(paid) = paid
                && !v.may_recharge
            {
                let need = (u32::from(paid[i]) * ROW)
                    .saturating_sub(elapsed as u32 * (self.segments[0].soft + 4));
                if need
                    > ROW
                        + elapsed as u32
                            * (u32::from(cap.saturating_sub(30)) * TURN_STEP + KICK_PHASE)
                {
                    continue;
                }
                need
            } else {
                0
            };
            let old = previous.get(i);
            if carry && old == Need::ANY {
                hold_only &= v.pose.2;
                continue;
            }
            if !graph.boundary && !v.may_recharge && self.game.total_rotations <= 30 {
                // Before a record and below saturation, the increase in
                // local speed counts exactly the turns since the snapshot.
                let earned = if cap < 63 && v.pose.2 == self.game.game.hold_used() {
                    cap.saturating_sub(self.game.rotation_resets)
                } else {
                    cap
                };
                self.forced_kick[i] = self.game.total_rotations + u64::from(earned) <= 30;
            }
            if cost[i] == Need::ANY {
                continue;
            }
            if old == Need::ANY {
                // The one-beat relaxation accepts this departure
                // immediately, even when turn caps are still changing.
                cost[i] = Need::ANY;
                hold_only &= v.pose.2;
                if any_closed {
                    retained = retained.max(v.pose.0.y);
                } else {
                    self.queue.push_back(i);
                }
                continue;
            }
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
            if self.boundary_filter && self.hard && below.len() <= 1 {
                cost[i].relax(old);
            }
            let phase = phases[v.pose.2 as usize];
            let max_boost = u32::from(cap.saturating_sub(30)) * TURN_STEP;
            let excess = if v.pose.0.y < self.excess_floor {
                0
            } else {
                self.excess
            };
            if !self.hard {
                // A natural finish gets more range with a longer wait.
                // Check the longest span once, before looking for exits.
                let hit = self.goal[below.last().copied().unwrap_or(i)];
                let reach = self.segments[spans - 1].soft + spans as u32 * max_boost;
                if hit && (floors.is_some() || below.len() as u32 * ROW <= reach) {
                    cost[i] = Need::ANY;
                    spans = 0;
                } else {
                    // No hard drop: the terminal layer has no exits.
                    spans = spans.min(left - 1);
                }
            }
            if v.pose.0.y > highest_departure && cost[i] == Need::NEVER {
                continue;
            }
            // Until Hold or a new low, the restored boost applies to
            // both rates for the whole segment, even on a descent that
            // clears it. Only use the recharge map when computed.
            let min_boost = if self.game.safe_lock_steps > 1
                && self.horizon > 1
                && !v.may_recharge
                && v.pose.2 == self.game.game.hold_used()
            {
                u32::from(self.game.rotation_resets.saturating_sub(30))
            } else {
                0
            };
            for dt in 1..=spans {
                let prev = &self.levels[left - dt];
                let segment = &self.segments[dt - 1];
                let farthest = segment.soft + dt as u32 * max_boost;
                // Strip the three-microcell pad in `upper` only for
                // counting whole probes. From a regular height the first
                // whole step rounds to a nonzero microcell; a vanishing
                // residue after N steps cannot cross row N+1.
                let rows = if graph.boundary {
                    1 + (farthest / ROW) as usize
                } else {
                    let pad = if self.min_phase.is_some() { 0 } else { 3 };
                    farthest.saturating_sub(pad).div_ceil(ROW).max(1) as usize
                };
                // No higher row has an exit. Infinite soft drop
                // can reach support, but cannot go below it.
                let gap = v.pose.0.y.saturating_sub(prev.highest).max(0) as usize;
                if gap > below.len() || gap > rows && floors.is_none() {
                    continue;
                }
                if dt > 1 && gap == 0 && prev.get(i) == Need::ANY {
                    cost[i] = Need::ANY;
                    break;
                }
                let after = &turns[(left - dt).min(turns.len() - 1)];
                // A descent that cannot set a new low must carry its
                // acceleration into this particular exit. A looser cap
                // on another route from i cannot speed up this one.
                let unit = dt as u32 * TURN_STEP;
                let floor = min_boost * unit;
                let min_rows = ((segment.min_travel + floor + phase) / ROW) as usize;
                let soft_rows = ((segment.min_soft + floor + phase) / ROW) as usize;
                let natural = segment.natural + dt as u32 * max_boost;
                // A short column still admits contact even if the
                // slowest fall would pass every airborne exit.
                let start = gap.max(min_rows.min(below.len()));
                for rows in start..=rows.min(below.len()) {
                    let j = if rows == 0 { i } else { below[rows - 1] };
                    let contact = rows == below.len();
                    let exit = prev.get(j);
                    if exit == Need::NEVER {
                        continue;
                    }
                    let keep = graph.vertices[j].pose.0.y >= v.highest_low;
                    // Even the natural rate can overshoot. A spent
                    // approach then locks on this contact just as an
                    // infinite soft drop would, unless it sets a record.
                    if contact
                        && keep
                        && !graph.boundary
                        && !self.goal[j]
                        && segment.min_travel + floor > rows as u32 * ROW
                        && floors.as_ref().is_some_and(|f| f.uncapped[i] > elapsed)
                    {
                        continue;
                    }
                    let first = if contact {
                        self.contact.uncapped.get(i).copied().unwrap_or(0)
                    } else {
                        0
                    };
                    let soft = if first > elapsed {
                        let clearance = rows as u32 * ROW;
                        if segment.min_travel + floor > clearance {
                            continue;
                        }
                        segment.min_soft + floor <= clearance
                    } else {
                        min_elapsed = min_elapsed.max(first);
                        contact
                            || rows >= soft_rows
                                && (rows == 0 || rows >= segment.soft_air_rows as usize)
                    };
                    // A long soft drop may pass this airborne row.
                    // No charge can bridge a gap above natural travel.
                    if !soft && !self.settled_after_wait && rows as u32 * ROW > natural + ROW {
                        continue;
                    }
                    let Some(limit) = after[j] else { continue };
                    let charge = if keep { cap.min(limit) } else { cap };
                    let mut boost = charge.saturating_sub(30);
                    let mut base = if self.settled_after_wait && elapsed > 0 {
                        (self.peak * (dt as f64 / 10.) * f64::from(ROW) + 0.5001) as u32 + 1
                    } else if soft {
                        segment.soft
                    } else {
                        segment.natural
                    };
                    if debt > 0 {
                        let surplus = self
                            .game
                            .rotation_resets
                            .saturating_sub(self.game.lock_resets);
                        let ceiling = |n: u8| {
                            let mut extra = u32::from(n) * TURN_STEP;
                            if self.game.total_rotations <= 30 {
                                extra = extra
                                    .max(u32::from(n.min(self.excess)) * TURN_STEP + KICK_PHASE);
                            }
                            ROW + elapsed as u32 * extra
                        };
                        let fits = |n: u8, speed: u32| {
                            // Paid rows stay on the original branch. A
                            // new low may clear boost but cannot restore
                            // a lifetime kick reset on the way to this exit.
                            let phase = if self.game.total_rotations > 30 {
                                exit.immune
                            } else {
                                exit.fresh
                            };
                            let req = phase
                                .saturating_add(rows as u32 * ROW)
                                .saturating_sub(speed + u32::from(n) * unit);
                            ceiling(n) >= debt.saturating_add(req)
                        };
                        if contact && keep && !self.goal[j] {
                            // A charge that can pay for the approach may
                            // overshoot this landing. Unless a reset is
                            // still free, try the slower rate instead.
                            let clearance = rows as u32 * ROW;
                            let max = |min| {
                                let free = (MAX_LOCK_RESETS - 1 + surplus).saturating_sub(30);
                                boost.min(
                                    free.max((clearance.saturating_sub(min) / unit).min(33) as u8),
                                )
                            };
                            let fast = max(segment.min_soft);
                            if !soft || !fits(fast, segment.soft) {
                                boost = max(segment.min_travel);
                                base = segment.natural;
                                if !fits(boost, base) {
                                    continue;
                                }
                            }
                        } else if !fits(boost, base) {
                            continue;
                        }
                    }
                    // If the speed limit rules out every inherited
                    // boost, charging above 30 also rules out a later
                    // kick reset. Only the immune lane gets the boost.
                    let step = Need {
                        fresh: if charge < v.min_inherited_turns {
                            base
                        } else {
                            base + u32::from(excess.min(boost)) * unit
                        },
                        immune: base + u32::from(boost) * unit,
                        radius: segment.drift,
                    };
                    cost[i].relax(exit.ascent(rows as u32, step, contact));
                    if cost[i] == Need::ANY {
                        break;
                    }
                }
                if let Some(floors) = floors
                    && let Some(&j) = below.last()
                {
                    if graph.vertices[j].pose.0.y < v.highest_low || self.goal[j] {
                        cost[i].relax(prev.get(j));
                    } else if floors.uncapped[i] <= elapsed && cost[i].relax(prev.get(j)) {
                        // Floors only decrease. Earlier cuts can omit a
                        // drop that didn't improve either lane without
                        // changing the closure or the Hold-only flag.
                        min_elapsed = min_elapsed.max(floors.uncapped[i]);
                    }
                }
                if cost[i] == Need::ANY {
                    break;
                }
            }
            // Getting above the initial row requires a kick. If it
            // left another phase reset available, the fraction is
            // still .1 on the first departure, even with excess turns.
            if v.pose.0.y > launch && cost[i].fresh > KICK_PHASE {
                cost[i].fresh = cost[i].immune;
            }
            // Only departures of waits constrain whether Hold is required
            // at this cut. Their same-time predecessors need not be held.
            if cost[i] != Need::NEVER {
                hold_only &= v.pose.2;
                // A phase-free exit settles every tap predecessor, even
                // before its kick status is known. Price the other columns
                // only if Hold might still be the sole departure.
                if cost[i] == Need::ANY
                    && floors.is_none()
                    && (!hold_only || self.game.game.hold_used())
                {
                    full.push_back(i);
                    retained =
                        retained.max(graph.close(&mut cost, instant, false, |_| false, &mut full));
                } else if !carry || cost[i] != old {
                    self.queue.push_back(i);
                }
            }
        }
        let highest = graph
            .close(
                &mut cost,
                instant,
                false,
                |i| self.forced_kick[i],
                &mut self.queue,
            )
            .max(retained);
        if let Some(grid) = &self.phase_ceiling {
            // Earlier cuts have fewer possible residues. Only share a
            // relaxed suffix beyond the opening grid.
            min_elapsed = min_elapsed.max(grid.upper.len());
            if elapsed < grid.upper.len() {
                let mut upper = grid.upper;
                for t in (1..=elapsed).rev() {
                    upper[t - 1] = upper[t - 1].max(upper[t]);
                }
                for (need, &first) in cost.iter_mut().zip(&grid.first) {
                    if first > elapsed || need.fresh > upper[first] {
                        *need = Need::NEVER;
                    }
                }
            }
        }
        self.hold_only.push(hold_only);
        self.levels.push(Level::new(cost, min_elapsed, highest));
    }

    // Once gravity crosses a row threshold, even a one-beat flight
    // may overshoot every entrance. A longer flight could have started
    // before that frame; charge it only at the initial speed.
    pub(super) fn sealed(&self, root: Body) -> bool {
        let g = self.game;
        if self.finish_gravity <= 10.
            || self.finish_gravity <= g.gravity
            || !root.regular()
            || self.levels[0].get(0) != Need::NEVER
        {
            return false;
        }
        let speed = minimum_probe(self.finish_gravity, 0).min(2. * minimum_probe(g.gravity, 0));
        if speed <= 1. {
            return false;
        }
        let graph = self.graph;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let mut floors = None;
        for (i, v) in graph.vertices.iter().enumerate() {
            if terminal(i) {
                continue;
            }
            for (n, &j) in graph.below(v).iter().enumerate() {
                if !terminal(j) {
                    continue;
                }
                let landing = &graph.vertices[j];
                // An earlier entrance would already have settled a
                // target then, even if ordinary shifts were unavailable.
                if n != 0
                    || !self.goal[j]
                        && !graph.exits(landing).iter().any(|&(h, edge)| {
                            matches!(edge, Edge::Turn | Edge::Kick) && self.goal[usize::from(h)]
                        })
                {
                    return false;
                }
                if !landing.below.is_empty() {
                    if speed < 2. {
                        return false;
                    }
                } else if self.goal[j]
                    || landing.pose.0.y < v.highest_low
                    || floors
                        .get_or_insert_with(|| graph.reset_floor(g, true, usize::MAX, 40))
                        .uncapped[i]
                        != usize::MAX
                {
                    return false;
                }
            }
        }
        true
    }

    // Between two airborne gates seek the fewest turns. A fresh
    // record or a charged launch uses the same route builder, but
    // replays only to the entrance, then settles every instant exit.
    pub(super) fn pair_flight(
        &self,
        search: &mut super::Search<'_>,
        start: usize,
        length: usize,
        chamber: &aperture::Chamber,
    ) {
        use aperture::Chamber;
        let graph = self.graph;
        let width = graph.len();
        // A slam may clear the charge without advancing the clock.
        // Give it a separate layer so its return path stays acyclic.
        let reset = usize::from(matches!(chamber, Chamber::Record { .. }));
        let hold_first = matches!(chamber, Chamber::Record { hold_first: true });
        let length = length + reset;
        let time = |beat: usize| {
            Time::from_ticks(
                self.game.now.ticks() + 5 * (start + beat.saturating_sub(reset)) as u64,
            )
        };
        let at = time(0);
        let (root, prefix) = if hold_first {
            let Some(&(i, _)) = graph
                .exits(&graph.vertices[0])
                .iter()
                .find(|(_, edge)| matches!(edge, Edge::Hold))
            else {
                return;
            };
            (usize::from(i), None)
        } else if let Chamber::Airborne(chamber) = chamber {
            let Some(lock) = graph.vertices.iter().enumerate().find_map(|(i, v)| {
                if !chamber[i] {
                    return None;
                }
                search.locks.get(&v.target).filter(|l| l.at == at)
            }) else {
                return;
            };
            let mut prefix = lock.inputs.clone();
            let inputs = &search.out.inputs[prefix.clone()];
            prefix.end = prefix.start + inputs.partition_point(|event| event.at < at) + 1;
            let mut game = self.game.clone();
            for &event in &search.out.inputs[prefix.clone()] {
                if !game.input(event).unwrap().is_empty() {
                    return;
                }
            }
            let Some(root) = graph.index_of(Body::read(&game, true)) else {
                return;
            };
            if !chamber[root] {
                return;
            }
            (root, Some(prefix))
        } else if start != 0 {
            let mut game = self.game.clone();
            Body::read(self.game, true).load(&mut game, self.game.now, false);
            if game.advance_motion(at, Some(graph.vertices[0].controls.clearance)) {
                return;
            }
            let Some(root) = graph.index_of(Body::read(&game, true)) else {
                return;
            };
            (root, None)
        } else {
            (0, None)
        };
        let inside = |t, j: usize| {
            if t == length {
                return self.levels[0].get(j) != Need::NEVER;
            }
            match chamber {
                Chamber::Airborne(room) => room[j],
                Chamber::Charged(_) => !graph.vertices[j].may_recharge,
                Chamber::Record { .. } | Chamber::Metered { .. } => {
                    self.levels[0].get(j) == Need::NEVER
                }
            }
        };
        let mut cost = vec![u16::MAX; width * (length + 1)];
        let mut prev = vec![0; cost.len()];
        cost[root] = 0;
        let metered = matches!(chamber, Chamber::Metered { .. });
        let mut phases = if metered {
            vec![0u32; cost.len()]
        } else {
            Vec::new()
        };
        let opening = Body::read(self.game, self.game.game.hold_used());
        // A double probe spends the high fraction on its first slam.
        // Minimize lifetime turns instead of just the climb, leaving
        // a kick to restart at .1 between two live contacts.
        let fresh = self.safety
            && reset != 0
            && !hold_first
            && opening.phase() >= Body::DOUBLE_PROBE
            && opening.total <= 30;
        if metered {
            phases[root] = (opening.phase() * f64::from(ROW)).round() as u32;
        }
        let mut clock = self.game.clock();
        let mut queue = VecDeque::new();
        for t in 0..length + usize::from(prefix.is_some()) {
            let base = t * width;
            queue.extend((0..width).filter(|&i| cost[base + i] < u16::MAX));
            let left = match chamber {
                Chamber::Airborne(_) => (length - t).min(10 - (time(t).ticks() % 50 / 5) as usize),
                _ => usize::from(t >= reset),
            };
            let travel = flight(clock.now.ticks(), clock.gravity, 1);
            while let Some(i) = queue.pop_front() {
                let r = cost[base + i];
                let v = &graph.vertices[i];
                let phase = if metered { phases[base + i] } else { 0 };
                let kick = fresh && t + 1 == length && prev[base + i] < base && v.below.is_empty();
                // From an integral opening the first kick is tested
                // one row lower. Reuse the actual raw tap probe.
                let lowered =
                    if fresh && t == 0 && !graph.lowered.is_empty() && v.pose.0.y == opening.pose.y
                    {
                        let b = Body {
                            pose: v.pose.0,
                            spin: v.pose.1,
                            ..opening
                        };
                        search.probe(b, Some(graph))
                    } else {
                        None
                    };
                // Keep one candidate per pose and beat. Once immune,
                // break ties by projecting the current rate to the gate
                // and preferring a low fraction there. Replay decides.
                let mut offer = |at: usize, j: usize, mut turns: u16, cell: u32| {
                    if metered {
                        turns = turns.min(u16::from(63 - opening.turns));
                    }
                    let pos = at * width + j;
                    if turns > cost[pos]
                        || !inside(at, j)
                        || metered && self.limit(j, length - at) < Some(opening.turns + turns as u8)
                    {
                        return false;
                    }
                    if turns == cost[pos] {
                        if !metered || u16::from(opening.total) + turns <= 30 || cell == phases[pos]
                        {
                            return false;
                        }
                        let left = (length - 1).saturating_sub(at) as u32;
                        let step = self.segments[0].natural
                            + u32::from(opening.turns + turns as u8 - 30) * TURN_STEP;
                        let height = |p| (p + step * left) % ROW;
                        if height(cell) >= height(phases[pos]) {
                            return false;
                        }
                    }
                    cost[pos] = turns;
                    if metered {
                        phases[pos] = cell;
                    }
                    prev[pos] = base + i;
                    true
                };
                for &(j, e) in graph.exits(v) {
                    let j = usize::from(j);
                    if kick && !matches!(e, Edge::Kick)
                        || lowered.is_some() && matches!(e, Edge::Kick)
                    {
                        continue;
                    }
                    if t < reset && e.resets(v, graph.vertices[j].pose.0.y) {
                        offer(t + 1, j, if fresh { r } else { 0 }, 0);
                        continue;
                    }
                    let turn = matches!(e, Edge::Kick | Edge::Turn);
                    if let Chamber::Metered { first_turn } = chamber
                        && (turn && t < *first_turn
                            || matches!(e, Edge::Kick) && u16::from(opening.total) + r <= 30)
                    {
                        continue;
                    }
                    if offer(t, j, r + u16::from(turn), phase) {
                        if turn {
                            queue.push_back(j)
                        } else {
                            queue.push_front(j)
                        }
                    }
                }
                if let Some(probe) = lowered {
                    for out in probe.controls.turns.iter().flatten() {
                        if out.test > 1
                            && let Some(j) = graph.index_of(Body {
                                pose: out.state,
                                spin: out.spin,
                                ..opening
                            })
                            && offer(t, j, r + 1, phase)
                        {
                            queue.push_back(j);
                        }
                    }
                }
                if matches!(chamber, Chamber::Charged(_))
                    && t == 0
                    && r + u16::from(self.game.rotation_resets) < 63
                {
                    continue;
                }
                for dt in 1..=left {
                    let end = t + dt;
                    let mut residue = 0;
                    let rows = match chamber {
                        Chamber::Charged(stride) => stride + usize::from(end == length),
                        Chamber::Airborne(_) => 2 * dt - usize::from(end == length),
                        // After a reset the first wait may stay on the
                        // launch row. Keep that split in the tape and
                        // spend the last two waits on the two contacts.
                        Chamber::Record { .. } => usize::from(t + 2 >= length),
                        Chamber::Metered { .. } => {
                            let step = travel(opening.turns + r as u8);
                            if step > f64::from(v.controls.clearance) {
                                break;
                            }
                            let sum = phase + (step * f64::from(ROW)).round() as u32;
                            residue = (sum % ROW).max(1);
                            (sum / ROW) as usize
                        }
                    };
                    let j = if rows == 0 {
                        i
                    } else if let Some(&j) = graph.below(v).get(rows - 1) {
                        j
                    } else {
                        break;
                    };
                    // At unlock a partial step can reach support
                    // without an overrun, then turn into the next gate.
                    if prefix.is_none()
                        && end < length
                        && graph.vertices[j].below.is_empty()
                        && !self.safety
                        && !hold_first
                    {
                        continue;
                    }
                    // With speed and immunity saturated, the number
                    // of prior turns cannot improve another launch.
                    let spent = if matches!(chamber, Chamber::Charged(_)) {
                        0
                    } else {
                        r
                    };
                    offer(end, j, spent, residue);
                }
            }
            if metered {
                clock.advance(1);
            }
        }
        let Some(pos) = (0..width)
            .filter(|&i| prefix.is_none() || self.goal[i])
            .map(|i| length * width + i)
            .filter(|&i| cost[i] < u16::MAX)
            .min_by_key(|&i| cost[i])
        else {
            return;
        };
        self.play_flight(search, &prev, pos, root, time, prefix);
    }

    fn play_flight(
        &self,
        search: &mut super::Search<'_>,
        prev: &[usize],
        mut pos: usize,
        root: usize,
        time: impl Fn(usize) -> Time,
        prefix: Option<std::ops::Range<usize>>,
    ) {
        use super::{Action, InputKey, Link, rotation_key};
        let graph = self.graph;
        let width = graph.len();
        let at = time(0);
        let key = graph.vertices[pos % width].target;
        // Build the suffix backwards, then replay the whole tape.
        let mark = search.links.len();
        while pos != root {
            let parent = prev[pos];
            let p = graph.vertices[parent % width].pose.0;
            let q = graph.vertices[pos % width].pose.0;
            let action = if time(pos / width) != time(parent / width) {
                Action::Wait { soft: false }
            } else if p.rot != q.rot {
                Action::Tap(rotation_key(p.rot, q.rot))
            } else {
                let key = if p.x < q.x {
                    InputKey::MoveRight
                } else {
                    InputKey::MoveLeft
                };
                if p.y == q.y {
                    Action::Tap(key)
                } else {
                    Action::Slam(key)
                }
            };
            search
                .links
                .push(Link::new(search.links.len() + 1, time(pos / width), action));
            pos = parent;
        }
        if let Some(prefix) = prefix {
            search.links.push(Link::new(0, at, Action::Start));
            let inputs = search.tape(mark, true, Some(prefix));
            if let Some(hit) =
                self.game
                    .verify_path(key.1, key.0, &search.out.inputs[inputs.clone()], None, &[])
            {
                search.locks.insert(key, hit.lock.map_inputs(|_| inputs));
                search.possible.remove(&key);
            } else {
                search.out.inputs.truncate(inputs.start);
            }
        } else {
            if at != self.game.now {
                search.links.push(Link::new(
                    search.links.len() + 1,
                    at,
                    Action::Wait { soft: false },
                ));
            }
            // Preserve a high launch fraction through kicks. The new
            // low can clear this extra speed without losing immunity.
            let entry = &graph.vertices[root];
            let hold_first = entry.pose.2 && !self.game.game.hold_used();
            let b = if hold_first {
                // Start releases soft drop before the Hold tap.
                let mut game = self.game.clone();
                game.soft_drop_held = false;
                game.game.active = entry.pose.0;
                game.reset_piece_timing();
                Body::read(&game, true)
            } else {
                Body::read(self.game, self.game.game.hold_used())
            };
            if (self.safety || hold_first)
                && b.total <= 30
                && b.phase() > 0.1
                && b.phase() < Body::DOUBLE_PROBE
                && let Some([out, back]) = graph.round_trip(b, &entry.controls, false)
            {
                let pair = [
                    rotation_key(b.pose.rot, out.state.rot),
                    rotation_key(out.state.rot, back.state.rot),
                ];
                let charge = Action::Charge(pair, (31 - b.total).next_multiple_of(2));
                search
                    .links
                    .push(Link::new(search.links.len() + 1, at, charge));
            }
            if hold_first {
                search.links.push(Link::new(
                    search.links.len() + 1,
                    at,
                    Action::Tap(InputKey::Hold),
                ));
            }
            self.finish_entrance(search, mark);
        }
        search.links.truncate(mark);
    }

    // Only a live replay can supply the common prefix to the instant
    // tap closure. The caller owns the tentative links from `mark`.
    fn finish_entrance(&self, search: &mut super::Search<'_>, mark: usize) {
        use super::{Action, Link};
        search
            .links
            .push(Link::new(0, self.game.now, Action::Start));
        let inputs = search.tape(mark, false, None);
        let mut game = self.game.clone();
        let live = search.out.inputs[inputs.clone()]
            .iter()
            .all(|&event| game.input(event).is_ok_and(|locks| locks.is_empty()));
        if live {
            // Copy the verified tape at each exit rather than
            // decoding the same links again. Longer tapes keep
            // the original chain without widening ordinary links.
            if let Ok(len) = u16::try_from(inputs.len()) {
                search.links[mark] = Link::new(inputs.start, game.now(), Action::Replayed(len));
            }
            let node = super::Node {
                body: Body::read(&game, game.game.hold_used()),
                link: mark,
            };
            let gravity = search.scratch.gravity;
            search.scratch.gravity = game.gravity;
            search.instant(node, Some(self.graph), None);
            search.scratch.gravity = gravity;
        }
        if search.out.inputs.len() == inputs.end {
            search.out.inputs.truncate(inputs.start);
        }
    }

    pub(super) fn phase_access(&self, last: usize) -> impl Fn(Body, usize) -> bool + '_ {
        let g = self.game;
        let graph = self.graph;
        // With a single airborne row left to enter, every earlier
        // natural beat drifts backwards modulo .05. A .1 kick restarts
        // on the grid. Even an integer nudge cannot move past cell one.
        let drift = ((2. - minimum_probe(g.gravity, 0)) * f64::from(ROW)).ceil() as usize + 1;
        let narrow = g.gravity < 20. && drift < TURN_STEP as usize && self.shaft_floor().is_some();
        let approach = self.short_approach(last);
        let full = OnceCell::new();
        let air = self.air_gate(last);
        move |b: Body, here: usize| {
            let Some(i) = graph.index_of(b) else {
                return true;
            };
            if let Some(check) = &air {
                return check(i, b, here);
            }
            if let Some(check) = &approach {
                return check(i, b, here);
            }
            if last == 2
                && here == 1
                && g.gravity < 10.
                && g.rotation_resets > 30
                && b.turns == 63
                && b.regular()
                && self.levels[0].get(i) == Need::NEVER
            {
                return full
                    .get_or_init(|| self.full_gate())
                    .as_ref()
                    .is_none_or(|reset| reset[i]);
            }
            if narrow && self.levels[0].get(i) == Need::NEVER && b.regular() {
                let budget = drift.saturating_mul(last - here);
                if budget < TURN_STEP as usize {
                    let phase = b.phase() * f64::from(ROW);
                    let inside = |pad| {
                        let cell = ((phase + pad) as u32).max(1);
                        (((cell - 1) % TURN_STEP) as usize) < budget
                    };
                    return inside(0.4999) || inside(0.5001);
                }
            }
            true
        }
    }

    // First find taps to a record-breaking slam. Then find the
    // closest launch whose column can reach that tap sequence.
    fn guide_refill(&self, paths: &mut [Climb], launch_cap: u8) {
        let graph = self.graph;
        let low = self.game.lowest_y;
        let beats = paths[0].beats;
        let mut queue = VecDeque::new();
        for left in [beats, beats + 1] {
            let label = |path: &mut Climb, taps| {
                path.refill = Some(Refill {
                    low,
                    left: left as u8,
                    taps,
                    ascent_cap: path.cap,
                });
                if taps == 0 {
                    // Keep the partial launch visible in the visit
                    // table before reverting to the ascent's cap.
                    path.cap = launch_cap;
                }
            };
            for (i, v) in graph.vertices.iter().enumerate() {
                if paths[i].beats != beats || paths[i].refill.is_some() {
                    continue;
                }
                let reaches = if left == beats {
                    graph.exits(v).iter().any(|&(j, edge)| {
                        let j = usize::from(j);
                        matches!(edge, Edge::Slam)
                            && paths[j].beats == beats
                            && graph.vertices[j].pose.0.y < low.min(v.pose.0.y)
                    })
                } else {
                    graph.below(v).iter().any(|&j| {
                        paths[j]
                            .refill
                            .is_some_and(|r| usize::from(r.left) == beats)
                    })
                };
                if reaches {
                    let taps = u16::from(left == beats);
                    label(&mut paths[i], taps);
                    queue.push_back((i, taps));
                }
            }
            while let Some((i, taps)) = queue.pop_front() {
                for &(j, _) in graph.incoming(&graph.vertices[i]) {
                    let j = usize::from(j);
                    if paths[j].beats == beats && paths[j].refill.is_none() {
                        label(&mut paths[j], taps + 1);
                        queue.push_back((j, taps + 1));
                    }
                }
            }
        }
    }

    // Walk up the launch column from each exit, then close under
    // taps in breadth-first order. Carry the first narrow contact's
    // speed limit back through the turns on that route.
    pub(super) fn climb(&self, cut: usize) -> Option<Vec<Climb>> {
        let graph = self.graph;
        let opening = self.opening_limit()?;
        let mut paths = vec![Climb::wait(usize::MAX, 0); graph.len()];
        let mut queue = Vec::with_capacity(graph.len());
        for (i, need) in self.levels[0].base.iter().enumerate() {
            if *need != Need::NEVER {
                paths[i] = Climb::wait(0, 63);
                queue.push(i);
            }
        }
        let clock = self.game.clock();
        // A one-row airborne exit must stop before crossing a second
        // row. With kick immunity the launch taps retain this phase.
        let phase = Body::read(self.game, true).phase();
        let airborne = 29 + ((2. - phase - self.game.gravity / 10.) * 20.).ceil() as u8;
        let settled = if graph.boundary {
            0.000001
        } else {
            phase.max(0.000001)
        };
        let mut start = 0;
        let mut floor = None;
        for beats in 1..=cut {
            let end = queue.len();
            if start == end {
                break;
            }
            // The wait that reaches a frame boundary still uses the
            // preceding gravity. One more legal turn can open a shaft.
            let dt = (cut - beats) as u64 * 5;
            let gravity = if dt < clock.stable_ticks() {
                clock.gravity
            } else {
                self.peak
            };
            let step = flight(clock.now.ticks() + dt, gravity, 1);
            // On approach a fresh kick can supply .1. After an
            // earlier flight, prefer a route that can still make
            // the crossing when one charge pair is lost.
            let reach = if beats == cut {
                let kick = if self.game.total_rotations <= 30 {
                    0.1
                } else {
                    phase.min(0.1)
                };
                (step(63) + kick + 0.000002) as usize
            } else {
                (step(61) - 0.0000005).ceil() as usize
            };
            // On a single-beat launch the original fraction can
            // cross an extra row before the first whole step settles.
            let extra = graph.boundary && cut == 1 && phase >= Body::DOUBLE_PROBE;
            let highest = if extra {
                reach.max(step(63) as usize + 1)
            } else {
                reach
            };
            let cap = |rows: usize| {
                (31..=63)
                    .rev()
                    .find(|&n| step(n) <= rows as f64)
                    .unwrap_or(30)
            };
            let first = cap(1);
            // A short flight may need the intact double probe. With
            // immunity already earned, every successful slam spends it.
            let preserve = graph.boundary
                && cut == 1
                && self.game.total_rotations > 30
                && gravity < 10.
                && step(first) < 1. - 0.0000015001;
            for k in start..end {
                let j = queue[k];
                let v = &graph.vertices[j];
                let limit = paths[j].cap;
                let mut offer = |i: usize, cap| {
                    if paths[i].beats > beats {
                        paths[i] = Climb {
                            one_row: graph.vertices[i].pose.0.y == v.pose.0.y + 1,
                            airborne: !v.below.is_empty(),
                            alternate: beats == 1
                                && cut >= 2
                                && gravity < 10.
                                && !v.below.is_empty(),
                            ..Climb::wait(beats, cap)
                        };
                        queue.push(i);
                    }
                };
                let one = if v.below.is_empty() {
                    first.min(limit)
                } else if beats == cut && cut == 2 && gravity < 10. && phase < Body::DOUBLE_PROBE {
                    // Reach the first gate with a small residue. The taps
                    // between gates still have to fit the second flight.
                    let cross = 30 + ((1. - phase - step(30)) * 20.).ceil() as u8;
                    limit.min(cross + 1)
                } else if beats == cut && (cut == 1 || self.game.total_rotations > 30)
                    || self.game.total_rotations <= 30
                        && (31..63).contains(&self.game.rotation_resets)
                        && step(63) >= 2.
                        && gravity < 10.
                {
                    airborne.min(limit)
                } else if cut == 2
                    && beats == 1
                    && self.game.rotation_resets > 30
                    && gravity < 10.
                    && step(63) + settled >= 2. - 0.0000005001
                {
                    // A first whole probe leaves at least one
                    // microcell. Allow the final half-cell tie to
                    // skip the entrance when choosing a witness.
                    airborne.min(limit).min(62)
                } else if self.game.gravity >= 10. {
                    limit.min(
                        (31..=63)
                            .rev()
                            .find(|&n| step(n) + 0.000001 < 2.)
                            .unwrap_or(30),
                    )
                } else {
                    limit
                };
                for i in v.above() {
                    offer(i, one);
                }
                let mut column = v;
                for rows in 2..=highest.max(2) {
                    let up = column.above[Spin::None as usize];
                    if up == u16::MAX {
                        break;
                    }
                    column = &graph.vertices[usize::from(up)];
                    let bound = if v.below.is_empty() {
                        if graph.boundary && beats == cut && highest < rows {
                            break;
                        }
                        limit.min(cap(rows - usize::from(rows > reach && extra)))
                    } else {
                        limit.min(
                            (31..=63)
                                .rev()
                                .find(|&n| step(n) + 0.1 < (rows + 1) as f64)
                                .unwrap_or(30),
                        )
                    };
                    for src in column.above() {
                        offer(src, bound);
                    }
                }
            }
            // A long soft drop can continue after contact if the fall
            // sets a new low, resetting the charge.
            for (i, v) in graph.vertices.iter().enumerate() {
                if paths[i].beats > beats
                    && let Some(&j) = graph.below(v).last()
                    && paths[j].beats == beats - 1
                    && graph.vertices[j].pose.0.y < self.game.lowest_y
                {
                    paths[i] = Climb::wait(beats, 63);
                    queue.push(i);
                }
            }
            start = end;
            let mut cursor = end;
            while cursor < queue.len() {
                let j = queue[cursor];
                cursor += 1;
                let path = paths[j];
                for &(i, edge) in graph.incoming(&graph.vertices[j]) {
                    let i = usize::from(i);
                    if preserve
                        && matches!(edge, Edge::Slam)
                        && graph.vertices[i].pose.0.y > graph.vertices[j].pose.0.y
                    {
                        continue;
                    }
                    let turn = path.cap < 63 && matches!(edge, Edge::Turn | Edge::Kick);
                    let cap = path.cap.saturating_sub(u8::from(turn));
                    // A fresh kick on the way to a two-beat shaft
                    // can erase the phase used by the shortest route.
                    // Retain the entrance that tolerates more charge.
                    if paths[i].beats > beats
                        || (cut == 1 || cut == 2 && self.game.total_rotations <= 30)
                            && paths[i].beats == beats
                            && cap > paths[i].cap
                    {
                        paths[i] = Climb {
                            cap,
                            taps: path.taps + 1,
                            ..path
                        };
                        queue.push(i);
                    }
                }
            }
            if let Some(y) = floor {
                self.air_refill(cut, beats, y, &mut paths);
                return Some(paths);
            }
            if paths[0].beats == beats {
                floor = self.air_floor(cut, beats);
                if floor.is_some() {
                    continue;
                }
                if opening < 63 {
                    for (i, p) in paths.iter_mut().enumerate() {
                        if let Some(limit) = self.limit(i, cut) {
                            p.cap = p.cap.min(limit);
                        }
                    }
                }
                if cut == beats + 1
                    && paths[0].airborne
                    && paths[0].one_row
                    && self.game.rotation_resets > paths[0].cap.max(30)
                    && self.game.gravity < 10.
                    && (beats == 1 || beats == 2 && !graph.boundary)
                {
                    // Before two successive gates, an immune launch
                    // can bank phase just short of a second crossing.
                    let cap = if beats == 2
                        && self.game.total_rotations > 30
                        && self.game.rotation_resets < airborne
                    {
                        airborne.min(62)
                    } else {
                        63
                    };
                    self.guide_refill(&mut paths, cap);
                }
                // An overcharged approach to successive gates may
                // spend one beat reaching a new low and one building
                // phase before the ascent.
                let spare = graph.boundary || phase + minimum_travel(self.game.gravity, 31) < 1.;
                let recharge =
                    beats >= 2 && opening == 63 && self.game.rotation_resets > paths[0].cap;
                return (minimum_travel(self.game.gravity, 63) > 2.
                    || paths[0].cap != 0
                        && (cut == beats
                            || cut == beats + 1 && (paths[0].cap > 30 || spare)
                            || cut == beats + 2 && recharge))
                    .then_some(paths);
            }
        }
        None
    }

    pub(super) fn limit(&self, i: usize, left: usize) -> Option<u8> {
        self.turns[left.min(self.turns.len() - 1)][i]
    }

    pub(super) fn turn_limit(&self, b: Body, left: usize) -> Option<u8> {
        let i = self.graph.index_of(b)?;
        let cap = self.limit(i, left);
        // On the approach to unlock, keep a fractional arrival just
        // short of the row full charge would cross. A downward kick
        // there can carry the phase into a second boosted descent.
        if cap == Some(63)
            && self.hard
            && self.first_slam.is_none()
            && self.game.timing.sdf != 41
            && left == 3
            && b.safe == 3
            && b.low == b.pose.y
            && b.total == 31
            && b.regular()
        {
            let far = b.phase() + f64::from(self.segments[0].soft + MAX_BOOST) / f64::from(ROW);
            return Some(63 - (far.fract() * 20.).ceil() as u8);
        }
        if b.low == self.game.lowest_y
            && let Some(limits) = &self.before_record
        {
            cap.min(limits[i])
        } else {
            cap
        }
    }

    pub(super) fn opening_limit(&self) -> Option<u8> {
        let last = (self.levels.len() - 1).min(self.turns.len() - 1);
        self.turns[last][0]
    }

    // This gate depends on the physical arrival time, not on which
    // deadline the shared suffix is currently testing.
    fn can_finish(&self, i: usize, here: usize, b: Body) -> bool {
        self.mandatory.as_ref().is_none_or(|m| {
            let lead = m.first.saturating_sub(here);
            if m.before[i] > lead {
                return false;
            }
            if b.resets + 1 < MAX_LOCK_RESETS || b.turns <= 30 && !m.force_two {
                return true;
            }
            // With one reset left only a straight descent can avoid
            // the cap before the first tap. Grant the whole column.
            m.spent.as_ref().is_none_or(|cost| {
                cost[i] <= lead
                    || b.resets < MAX_LOCK_RESETS
                        && self
                            .graph
                            .below(&self.graph.vertices[i])
                            .iter()
                            .any(|&j| cost[j] <= lead)
            })
        })
    }

    // At the horizon a live piece must still have some continuation.
    // Allow all future slams and propagate turn limits to a fixed point:
    // surviving in a loop at a speed that misses every exit is irrelevant.
    pub(super) fn productive(&self, g: &RealtimeGame) -> impl Fn(Body, usize) -> bool + '_ {
        // The last turn layer is final if every charge is allowed, or
        // updates stopped while all instant shifts were already available.
        // The one-wait shortcut didn't compute any of these limits.
        let last = self.turns.last().unwrap();
        let settled = (self.horizon != 1 || self.graph.boundary)
            && (self.first_slam.is_some() && self.turns.len() <= self.horizon
                || last.iter().all(|c| *c == Some(63)));
        let caps = (!settled).then(|| {
            self.graph
                .turn_limits(g, &self.goal, true, usize::MAX, None, None)
                .pop()
                .unwrap()
        });
        // On an open row with no lowered kick or instant shift every
        // first wait crosses a regularising whole probe. Lead times
        // grant its possible extra row; turn limits do not.
        let open = self.graph.open_start
            && self.mandatory.is_some()
            && g.total_rotations > 30
            && !g.is_20g(true)
            && g.gravity > 10.000001;
        move |b, here| {
            if open && here == 0 && !b.regular() {
                return self
                    .graph
                    .index_of(b)
                    .is_none_or(|i| self.can_finish(i, here, b));
            }
            self.graph.vertex_of(b).is_none_or(|i| {
                caps.as_ref().unwrap_or(last)[i].is_some_and(|cap| b.turns <= cap)
                    && self.can_finish(i, here, b)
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

    // Some safety windows have no geometrically possible departure.
    // Price pressure only for survivors, using the original window's
    // clock and mandatory tail even when testing an earlier cut.
    fn pressure(&self, left: usize) -> &[pressure::Records] {
        &self.pressure.get_or_init(|| {
            self.graph.pressure(
                self.game,
                self.peak,
                &self.goal,
                self.first_slam,
                self.mandatory.as_ref().map_or(0, |m| m.tail),
                &self.segments[..self.horizon],
            )
        })[left]
    }

    pub(super) fn allows(&self, b: Body, here: usize, cut: usize) -> bool {
        let boundary = self.graph.boundary && !b.regular();
        // A successful first step leaves a regular height. A stalled
        // launch would still need a single ray to reach the exit.
        if boundary && self.two_falls && here == 1 && cut == 2 {
            return false;
        }
        let Some(i) = self.graph.index_of(b) else {
            return true;
        };
        if self.safety && !self.safety_live(i, b, here, cut) {
            return false;
        }
        if boundary && !self.boundary_filter {
            return true;
        }
        let remaining = cut - here;
        if boundary {
            if !self.hard {
                // A lowered kick retains the low. Until the first fall,
                // taps can spend resets but cannot revive a cold timer.
                let pressure = self.pressure(remaining);
                return pressure[i].allows(b, remaining)
                    || b.total <= 30
                        && self.graph.lowered.iter().any(|&j| {
                            let entry = pressure[j];
                            let full = Body {
                                resets: MAX_LOCK_RESETS,
                                ..b
                            };
                            !b.timer_cold(remaining)
                                || entry.allows(b, remaining)
                                || entry.allows(full, remaining)
                        });
            }
            // Grant all lowered kicks until the lifetime limit, even
            // if reaching them would take extra turns. Ordinary exits
            // need only be reachable: the raw phase may supply a row.
            let level = &self.levels[remaining];
            return level.get(i) != Need::NEVER
                && self.limit(i, remaining).is_some_and(|cap| b.turns <= cap)
                || b.total <= 30
                    && self
                        .graph
                        .lowered
                        .iter()
                        .any(|&j| level.get(j).fresh <= KICK_PHASE);
        }
        if !self.can_finish(i, here, b) || self.limit(i, remaining).is_none_or(|cap| b.turns > cap)
        {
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
        if min == IMPOSSIBLE
            || !self.hard && !self.pressure(remaining)[i].allows(b, remaining)
            || (1..=2).contains(&remaining) && !self.through_shaft(i, b, remaining)
            || remaining == 1 && self.last_mask(i, b) & (1 << b.turns) == 0
        {
            return false;
        }
        if remaining < usize::from(b.safe)
            && let Some(natural) = self
                .natural
                .as_ref()
                .map(|table| table.get_or_init(|| self.build_natural()))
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
            // With every goal buried, a free row must send the first
            // of two waits into a tap entrance. At kick immunity even
            // a wall turn keeps the departure phase. A natural step can
            // miss the highest entrance while soft drop skips the lowest.
            if remaining == 2
                && !self.hard
                && b.total > 30
                && natural.coast[branch] == i8::MIN
                && self.graph.free_rows[branch] & (1 << (b.pose.y + 3)) != 0
                && b.regular()
            {
                let phase = (b.phase() * f64::from(ROW)) as i32;
                let rows = |y: i8| (i32::from(b.pose.y) - i32::from(y)) * ROW as i32;
                if phase + (self.segments[0].natural + MAX_BOOST) as i32 + 2
                    < rows(natural.ready[branch])
                    && phase + self.segments[0].min_soft as i32
                        > rows(natural.lowest_entry[branch]) + ROW as i32 + 2
                {
                    return false;
                }
            }
            // When local turns are covered by the lifetime count, any
            // wait that leaves a kick reset available had no boost.
            // Its unused speed covers the next .1 reset. Only a
            // restored surplus can earn both on the same segment.
            let tight = b.total > 30 || b.turns <= b.total;
            let rate = if tight { charged } else { charged + ROW / 10 };
            // Above every downward kick, entering a lower goal ray
            // needs a record followed by a tap, erasing the old timer.
            // If even the first tap clears it, the current ray must
            // suffice. The last contact needs a probe beyond support.
            let low = b.pose.y.min(b.low);
            let must_coast = b.resets + 1 < MAX_LOCK_RESETS;
            let clearance = u32::from(self.graph.vertices[i].controls.clearance);
            let mut pressure_only = b.timer_cold(remaining)
                || !self.hard
                    && low > route.highest_target
                    && (low > natural.kick[branch].max(natural.coast[branch])
                        || must_coast
                            && (b.spin == Spin::None && !self.goal[i]
                                || clearance >= beats * coast.div_ceil(ROW)));
            if !pressure_only && remaining > 0 && low > natural.kick[branch] {
                let first = remaining.min(10 - (natural.start_beat + here) % 10);
                let after = remaining - first;
                // Crossing in this frame would leave only uncharged
                // travel in the next. A capped approach crossing later
                // cannot have spent any delay in this frame.
                let height = (i32::from(b.pose.y) - i32::from(route.highest_target)) * ROW as i32;
                let phase = ((b.phase() * f64::from(ROW)) as u32 + 2).max(KICK_PHASE);
                let soft = self.segments[0].soft;
                // Each coasting beat crosses at most ceil(soft)
                // rows, with one probe spent on the blocked step.
                let tail = (after as u32 * soft)
                    .min((after as u32 * soft.div_ceil(ROW)).saturating_sub(1) * ROW);
                let reach = first as u32 * rate + phase + tail;
                let window = if after > 0 && b.resets >= MAX_LOCK_RESETS && height > reach as i32 {
                    after
                } else {
                    remaining
                };
                let longest = window.min(first.max(after));
                let boosted = |dt: usize| self.segments[dt - 1].soft + dt as u32 * MAX_BOOST;
                // Immediate contact has to overshoot support. Otherwise
                // grant a row of phase and coast, but exclude airborne
                // time from the timer (Approach.Embargo.crossing).
                let mut travel = boosted(longest);
                for dt in 1..=longest.min(window - 1) {
                    let rest = window - dt;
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
                pressure_only =
                    (i32::from(low) - i32::from(route.highest_target)) * ROW as i32 > travel as i32;
            }
            if pressure_only
                && low > route.highest_target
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
            // With all resets spent the first blocked probe either
            // locks or sets a record. In the latter case tapping clears
            // the timer. If one beat alone cannot expire it, reserve
            // that beat unless a longer final wait can hit the goal.
            let delayed = !self.hard
                && b.resets >= MAX_LOCK_RESETS
                && f64::from_bits(b.locking) + (0.1 + f64::EPSILON)
                    <= super::super::LOCK_DELAY_FRAMES;
            let early = b.low > route.highest_target
                && (pressure_only
                    || delayed
                    || must_coast
                        && (self.one_row && b.turns <= 30
                            || clearance * ROW > ROW + beats * coast));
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
            // At or below the record, only the first descent can
            // spend the restored surplus. Allow a .1 kick on launch
            // and once more after that fall, not on every boosted beat.
            let budget = |t: u32| {
                if !tight && b.pose.y <= b.low && pressure_only {
                    t * charged + t.min(2) * KICK_PHASE
                } else {
                    t * rate
                }
            };
            let direct = debt(natural.ready[branch], budget(n));
            let kicked = debt(natural.kick[branch], budget(n.saturating_sub(1)));
            let mut required = distance.max(direct.min(kicked));
            if early && delayed && !pressure_only && remaining > 1 {
                // A late impact needs an uninterrupted final segment.
                // A kick before that segment must already be reachable
                // with two beats left, exactly the budget above.
                let length = ((natural.start_beat + cut - 1) % 10 + 1).min(remaining);
                if length >= 2 {
                    let ceiling = natural.impact[length][branch] + travel as i32;
                    let straight = (i32::from(b.pose.y) * ROW as i32 - ceiling).max(0) as u32;
                    required = required.min(straight.min(kicked));
                }
            }
            // The opening kick can supply .1 before the first wait.
            if !tight || b.total > 30 || required > KICK_PHASE {
                min = min.max(required);
            }
        }
        let y = f64::from_bits(b.y);
        let phase = (y - y.floor()) * f64::from(ROW);
        if b.total > 30
            && self.hard
            && self.floors.is_none()
            && self.first_slam.is_none()
            && need.radius < HALF_STEP
        {
            let grid = (phase / f64::from(TURN_STEP)).round() * f64::from(TURN_STEP);
            if (phase - grid).abs() > f64::from(need.radius) + 2. {
                return false;
            }
        }
        let available = if self.min_phase.is_some() || self.settled_after_wait && here > 0 {
            phase.round()
        } else {
            phase + 2.
        };
        min == 0 || (min != IMPOSSIBLE && available >= f64::from(min))
    }
}
