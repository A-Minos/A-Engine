//! First lock on the replay grid, with no intervening external events.
//! See experiments/first-lock: horizontal repeats can be moved to the
//! start of their gravity segment, so input charge need not be a vertex.
use super::{InputEvent, InputKey, KeyEdge, RealtimeGame, height_origin};
use crate::movegen::timed::{
    Envelope, FallState, OpenBand, PHASE_SLOTS, POSE_SLOTS, phase_index, pose_index, rotation_key,
};
use crate::movegen::{CollisionMap, DownKicks, NodeSet, OutputKey, output_key};
use crate::{PieceState, Spin, Time};
use std::collections::hash_map::Entry::Occupied;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

mod air;
mod direct;
mod flight;
mod ingress;
mod reverse;

/// One earliest first lock, including its actual final orientation. Distinct
/// outputs are identified by cells, piece, Spin, and whether Hold was used.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct FirstLock<I = Vec<InputEvent>> {
    pub at: Time,
    pub state: PieceState,
    pub spin: Spin,
    pub used_hold: bool,
    /// Absolute timestamps. Apply in order to the original snapshot.
    pub inputs: I,
}

impl<I> FirstLock<I> {
    fn map_inputs<J>(self, f: impl FnOnce(I) -> J) -> FirstLock<J> {
        FirstLock {
            at: self.at,
            state: self.state,
            spin: self.spin,
            used_hold: self.used_hold,
            inputs: f(self.inputs),
        }
    }
}

/// A complete menu and its input sequences, with reusable storage.
#[derive(Debug)]
pub struct FirstLockTable {
    // Direct columns share the same timestamp and plain Spin. Their
    // orientations and program offsets are fixed; heights vary by query.
    columns: &'static [direct::Column],
    heights: [crate::movegen::Heights; 2],
    first_held: usize,
    at: Time,
    rows: Vec<FirstLock<std::ops::Range<usize>>>,
    inputs: Vec<InputEvent>,
    shared: Option<Box<SharedInputs>>,
}

// Paths appended after this run share its keys. Keep a contiguous
// copy only for paths requested through the single-slice interface.
#[derive(Debug, Default)]
struct SharedInputs {
    prefix: std::ops::Range<usize>,
    joined: Vec<std::sync::OnceLock<Vec<InputEvent>>>,
    // Hand the existing capacity back to a reader without serializing
    // either the copy or access to any completed slice.
    spare: std::sync::Mutex<Vec<Vec<InputEvent>>>,
}

impl Default for FirstLockTable {
    fn default() -> Self {
        Self {
            columns: &[],
            heights: Default::default(),
            first_held: 0,
            at: Time::ZERO,
            rows: Vec::new(),
            inputs: direct::PROGRAMS.to_vec(),
            shared: None,
        }
    }
}

impl FirstLockTable {
    fn clear(&mut self) {
        self.columns = &[];
        self.rows.clear();
        if let Some(s) = &mut self.shared {
            s.prefix = 0..0;
            let spare = s.spare.get_mut().unwrap();
            for mut tape in s
                .joined
                .drain(..)
                .filter_map(std::sync::OnceLock::into_inner)
            {
                tape.clear();
                spare.push(tape);
            }
        }
        // Keep the fixed key slots. Extra routes occupy the tail.
        self.inputs.truncate(direct::PROGRAMS.len());
    }

    /// Borrow one contiguous slice per result. For a path with a shared
    /// prefix the first access joins its two parts for this table.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = FirstLock<&[InputEvent]>> {
        self.iter_parts().enumerate().map(move |(i, row)| {
            row.map_inputs(|[prefix, tail]| {
                if prefix.is_empty() {
                    tail
                } else {
                    let shared = self.shared.as_ref().unwrap();
                    shared.joined[i]
                        .get_or_init(|| {
                            let mut tape = shared.spare.lock().unwrap().pop().unwrap_or_default();
                            tape.reserve(prefix.len() + tail.len());
                            tape.extend_from_slice(prefix);
                            tape.extend_from_slice(tail);
                            tape
                        })
                        .as_slice()
                }
            })
        })
    }

    /// Borrow all generated input events without copying a common prefix.
    /// Play both slices in order, including events at equal timestamps.
    pub fn iter_parts(&self) -> impl ExactSizeIterator<Item = FirstLock<[&[InputEvent]; 2]>> {
        let direct = self.columns.len();
        (0..direct + self.rows.len()).map(move |i| {
            if let Some(c) = self.columns.get(i) {
                FirstLock {
                    at: self.at,
                    state: c.at(&self.heights),
                    spin: Spin::None,
                    used_hold: i >= self.first_held,
                    inputs: [
                        &self.inputs[..0],
                        &self.inputs[c.start as usize..c.end as usize],
                    ],
                }
            } else {
                self.rows[i - direct].clone().map_inputs(|range| {
                    let prefix = match &self.shared {
                        Some(s) if range.start >= s.prefix.end => &self.inputs[s.prefix.clone()],
                        _ => &[],
                    };
                    [prefix, &self.inputs[range]]
                })
            }
        })
    }

    fn verify(
        &mut self,
        game: &RealtimeGame,
        start: usize,
        key: OutputKey,
        branch: &OpenBranch,
        flights: &mut Flights,
        charges: &[(usize, u8)],
    ) -> bool {
        let held = game.game.hold_used() || branch.hold;
        if let Some(verified) = game.verify_path(
            key,
            held,
            &self.inputs[start..],
            Some(branch.map()),
            charges,
        ) {
            if let Some((entry, n)) = verified.arrival {
                flights.push(FlightPath {
                    entry,
                    at: verified.lock.at,
                    inputs: start..start + n,
                });
            }
            self.rows
                .push(verified.lock.map_inputs(|_| start..self.inputs.len()));
            true
        } else {
            self.inputs.truncate(start);
            false
        }
    }

    fn push(&mut self, lock: FirstLock<impl AsRef<[InputEvent]>>) {
        let start = self.inputs.len();
        self.rows.push(lock.map_inputs(|tape| {
            self.inputs.extend_from_slice(tape.as_ref());
            start..self.inputs.len()
        }));
    }
}

// Only paths on this branch with soft drop released and hard drop enabled.
type Flights = smallvec::SmallVec<[FlightPath; 4]>;

struct FlightPath {
    entry: PieceState,
    at: Time,
    inputs: std::ops::Range<usize>,
}

// The next tap determines Spin. Any legal face at this origin can
// supply the prefix, including one used by a non-adjacent goal.
fn reach_flight(
    flights: &mut Flights,
    entry: PieceState,
    at: Time,
    inputs: &mut Vec<InputEvent>,
    launch: impl FnOnce(&mut Vec<InputEvent>, usize) -> bool,
) -> bool {
    if let Some(path) = flights
        .iter()
        .rev()
        .find(|p| p.at == at && p.entry.y == entry.y && p.entry.x == entry.x)
    {
        inputs.extend_from_within(path.inputs.clone());
        if path.entry.rot != entry.rot {
            inputs.extend_from_slice(&tap(at, rotation_key(path.entry.rot, entry.rot)));
        }
        return true;
    }
    let start = inputs.len();
    if !launch(inputs, start) {
        inputs.truncate(start);
        return false;
    }
    flights.push(FlightPath {
        entry,
        at,
        inputs: start..inputs.len(),
    });
    true
}

// Even the shortest rounded wait can expire this timer, and the next
// successful tap reaches the reset cap instead of clearing it.
fn expiring(resets: u8, locking: f64) -> bool {
    resets + 1 >= super::MAX_LOCK_RESETS
        && locking + (0.1 - f64::EPSILON) > super::LOCK_DELAY_FRAMES
}

// Time and gravity are common to the whole layer. Soft drop can be toggled
// before every tap or interval. Preserve every bit of each accumulator.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Body {
    pose: PieceState,
    spin: Spin,
    y: u64,
    locking: u64,
    low: i8,
    turns: u8,
    total: u8,
    resets: u8,
    safe: u8,
    held: bool,
}

impl Body {
    fn read(g: &RealtimeGame, held: bool) -> Self {
        Self {
            pose: g.game.active(),
            spin: g.spin,
            y: g.falling_y.to_bits(),
            locking: g.locking.to_bits(),
            low: g.lowest_y,
            turns: g.rotation_resets,
            total: g.total_rotations.min(31) as u8,
            // At and above the cap all future lock tests agree until a new low.
            resets: g.lock_resets.min(super::MAX_LOCK_RESETS),
            safe: g.safe_lock_steps,
            held,
        }
    }

    // The ceil projection puts an exact integer at the end of its row.
    fn phase(self) -> f64 {
        let row = height_origin(self.pose.piece) - f64::from(self.pose.y);
        f64::from_bits(self.y) - (row - 1.)
    }

    // Round the half-microcell tie on the coarsest board lattice
    // (2^-47). This endpoint always jumps two rows on a whole probe;
    // the preceding lattice point always jumps one (TurnRows).
    const DOUBLE_PROBE: f64 = (64. - 0.0000005) - 63.;

    fn regular(self) -> bool {
        let lower = 1024. * f64::EPSILON;
        let upper = Self::DOUBLE_PROBE - 32. * f64::EPSILON;
        (lower..=upper).contains(&self.phase())
    }

    // Reserve the rounding margin of Approach.Cool for all remaining
    // waits before hard drop opens, even if every wait touches support.
    fn timer_cold(self, beats: usize) -> bool {
        f64::from_bits(self.locking) + beats as f64 / 10. + 0.000001 < super::LOCK_DELAY_FRAMES
    }

    // A restored airborne Spin is lost on the first row crossing.
    // Only a blocked or partial probe can carry it to the next cut.
    fn carries_spin(self, g: &mut RealtimeGame, now: Time, end: Time) -> bool {
        cuts(now, end).any(|at| {
            [false, true].into_iter().any(|soft| {
                self.load(g, now, soft);
                g.advance_motion(at, None);
                g.spin != Spin::None
            })
        })
    }

    // Fastest one-beat charge that stops before the first new low.
    // A rounding margin leaves the inherited timer available to taps.
    fn coast_cap(self, base: f64) -> Option<u8> {
        let gap =
            height_origin(self.pose.piece) - f64::from(self.low) - f64::from_bits(self.y) - base;
        (0. < gap && gap <= 1.65).then(|| 30 + ((gap - 0.000004) * 20.) as u8)
    }

    // The O has no kick tests and all orientations occupy the same
    // cells. Keep the real rotation on the node for the returned tape.
    fn key(mut self) -> Self {
        if self.pose.piece == crate::Piece::O {
            self.pose.rot = 0;
            self.total = 0;
        }
        self
    }

    // Before the first lock, the Hold flag uniquely selects the piece.
    fn slot(self) -> usize {
        usize::from(self.held) * PHASE_SLOTS + phase_index(self.pose, self.spin)
    }

    // Pose, record low and counters fit in one word in both visit tables.
    fn row_key(self, history: u8, resets: u8) -> u64 {
        let [a, b] = (self.slot() as u16).to_le_bytes();
        u64::from_le_bytes([a, b, self.low as u8, self.safe, history, resets, 0, 0])
    }

    // Once speed saturates, only the lifetime counter can still change.
    // On O it never matters: no turn can kick.
    fn by_total(self) -> bool {
        self.turns == 63 && self.total < 31 && self.pose.piece != crate::Piece::O
    }

    fn lane(self) -> u8 {
        if self.by_total() {
            self.total
        } else {
            self.turns
        }
    }

    // Within one batch a turn has the same geometry and phase update.
    // Split off the first successor that enters another counter regime.
    fn last_lane(self) -> u8 {
        if self.total == 31 {
            63
        } else if self.turns == 63 {
            30
        } else {
            (self.turns + 30 - self.total).min(62)
        }
    }

    // Both turn counts rise together. Their difference names the row
    // until one saturates; the other count then selects the lane.
    fn arrival(self, height_mask: u64, resets: u8) -> (Arrival, usize) {
        let history: i8 = if self.total == 31 || self.pose.piece == crate::Piece::O {
            31
        } else if self.turns == 63 {
            -63
        } else {
            self.total as i8 - self.turns as i8
        };
        let arrival = Arrival {
            y: self.y & height_mask,
            locking: self.locking,
            row: self.row_key(history as u8, resets),
        };
        (arrival, usize::from(self.lane()))
    }

    fn probe_key(self) -> (usize, u64, i8) {
        let kick_y = super::kick_row(self.pose, f64::from_bits(self.y), self.total.into());
        (self.slot(), self.y, kick_y)
    }

    fn load(self, g: &mut RealtimeGame, now: Time, soft: bool) {
        g.game.active = self.pose;
        g.spin = self.spin;
        g.falling_y = f64::from_bits(self.y);
        g.locking = f64::from_bits(self.locking);
        g.lowest_y = self.low;
        g.rotation_resets = self.turns;
        g.total_rotations = self.total.into();
        g.lock_resets = self.resets;
        g.safe_lock_steps = self.safe;
        g.soft_drop_held = soft;
        g.now = now;
    }
}

#[derive(Clone, Copy)]
enum Action {
    Start,
    // A replayed flight already includes the initial releases.
    // This root's parent is its first input, not another link.
    Replayed(u16),
    Tap(InputKey),
    Slam(InputKey),
    // A zero count reserves a pair. The edge that leaves the batch
    // supplies its eventual count when we walk the tape backwards.
    Charge([InputKey; 2], u8),
    Wait { soft: bool },
}

#[derive(Clone, Copy)]
struct Link {
    parent: usize,
    at: Time,
    action: Action,
    extra: u8,
}

impl Link {
    fn new(parent: usize, at: Time, action: Action) -> Self {
        Self {
            parent,
            at,
            action,
            extra: 0,
        }
    }
}

fn set_lanes(mut bits: u64) -> impl Iterator<Item = u8> {
    std::iter::from_fn(move || {
        if bits == 0 {
            return None;
        }
        let lane = bits.trailing_zeros() as u8;
        bits &= bits - 1;
        Some(lane)
    })
}

#[derive(Clone, Copy)]
struct Node {
    body: Body,
    link: usize,
}

#[derive(Clone, Copy)]
struct AirStep {
    launch: (Time, crate::Piece, i8, u64, u8),
    row: i8,
    y: u64,
}

// Keep one airborne step per rate for an interval. Gravity is fixed
// by launch time, and turns through 30 all have the same speed.
#[derive(Clone, Copy, Default)]
struct FreeFlight {
    steps: [Option<AirStep>; 2],
}

impl FreeFlight {
    fn advance(
        &mut self,
        g: &mut RealtimeGame,
        mut b: Body,
        room: Option<u8>,
        now: Time,
        at: Time,
        soft: bool,
    ) -> Option<Body> {
        let mut save = None;
        let launch = (now, b.pose.piece, b.pose.y, b.y, b.turns.max(30));
        if b.low <= b.pose.y
            && let Some(rows @ 1..) = room
        {
            let step = &mut self.steps[soft as usize];
            if let Some(hit) = *step
                && hit.launch == launch
                && b.pose.y - hit.row < rows as i8
            {
                // Neither column touches support. A crossing clears
                // Spin, but only a new record clears the counters.
                if hit.row != b.pose.y {
                    b.pose.y = hit.row;
                    b.spin = Spin::None;
                }
                if hit.row < b.low {
                    b.low = hit.row;
                    b.turns = 0;
                    b.resets = 0;
                }
                b.y = hit.y;
                b.safe = b.safe.saturating_sub(1);
                return Some(b);
            }
            save = Some((step, rows));
        }
        b.load(g, now, soft);
        if g.advance_motion(at, room) {
            return None;
        }
        let next = Body::read(g, b.held);
        // A whole probe from a boundary can cross two rows. A smaller
        // row count than the step budget proves no truncation either way.
        if let Some((step, rows)) = save
            && b.pose.y - next.pose.y < rows as i8
        {
            *step = Some(AirStep {
                launch,
                row: next.pose.y,
                y: next.y,
            });
        }
        Some(next)
    }
}

// Without a positive wait, a smaller lifetime count can take every
// remaining fresh kick. A reversible turn separately supplies immunity.
fn admit_total(seen: &mut u32, total: u8, pairs: bool) -> bool {
    let bit = 1 << total;
    if *seen & bit != 0 {
        return false;
    }
    *seen |= if pairs && total < 31 {
        (1 << 31) - bit
    } else {
        bit
    };
    true
}

struct Projection {
    poses: NodeSet,
    near: Option<NodeSet>,
    boundary: Rows<(usize, u64), u32>,
}

impl Projection {
    fn new() -> Self {
        Self {
            poses: NodeSet::new(),
            near: None,
            boundary: Rows::default(),
        }
    }

    fn insert(&mut self, body: Body, pairs: bool) -> bool {
        let b = body.key();
        if b.regular() {
            if let Some(near) = &mut self.near
                && b.phase() < 0.099998
            {
                near.insert(b.slot())
            } else {
                self.poses.insert(b.slot())
            }
        } else {
            admit_total(
                self.boundary.entry((b.slot(), b.y)).or_default(),
                b.total,
                pairs,
            )
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Arrival {
    y: u64,
    locking: u64,
    row: u64,
}

// The search tables only hash fixed integer fields. The full keys, not
// their fingerprints, decide whether two physical approaches coincide.
#[derive(Default)]
struct Fingerprint(u64);

impl std::hash::Hasher for Fingerprint {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(17) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(b.into());
        }
    }
}

type VisitSet<K> = HashSet<K, std::hash::BuildHasherDefault<Fingerprint>>;
type Rows<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<Fingerprint>>;

// With one wait left and hard drop still disabled, the only exit is a
// natural lock. From a regular height this requires travelling *past*
// the integer clearance (or already being forced on support). The phase
// and lifetime kick counter no longer distinguish continuations.
#[derive(Clone, Copy)]
struct Pressure {
    low: i8,
    turns: u8,
    resets: u8,
    locking: f64,
}

impl Pressure {
    fn dominates(self, other: Self) -> bool {
        self.low <= other.low
            && self.turns >= other.turns
            && self.resets >= other.resets
            && self.locking >= other.locking
    }
}

// The witness pass samples different charge and height classes before,
// at and after the first possible hard drop.
enum SampleCut<'a> {
    Open,
    High {
        graph: &'a reverse::Graph,
        low: i8,
        best: Vec<[(bool, i8); 32]>,
    },
    Natural {
        left: usize,
        split: u8,
    },
    Unlock {
        contact: bool,
    },
    AfterUnlock,
}

enum Visits<'a> {
    Opening(Vec<(u8, u8)>),
    Brake {
        graph: &'a reverse::Graph,
        paths: &'a [reverse::Climb],
        left: usize,
        fall: f64,
        after_wait: bool,
        seen: Vec<[(u8, u8); 20]>,
    },
    Climb {
        graph: &'a reverse::Graph,
        paths: &'a [reverse::Climb],
        left: usize,
        high: f64,
        seen: Vec<[u64; 5]>,
    },
    Charged(Vec<u8>),
    Sample {
        seen: Rows<u64, f64>,
        opening_cap: Option<u8>,
        cut: SampleCut<'a>,
    },
    Exact {
        seen: Rows<Arrival, u64>,
        min_resets: Rows<Arrival, [u8; 64]>,
        height_mask: u64,
        remaining: usize,
        batch: bool,
        instant: bool,
        sample_raw: bool,
        graph: &'a reverse::Graph,
        last_wait: Option<Vec<smallvec::SmallVec<[Pressure; 1]>>>,
    },
    Terminal(Box<Projection>),
}

impl Visits<'_> {
    // Check repeated taps before evaluating reverse labels. A failed
    // rank must not claim a slot or replace an earlier approach.
    fn admit_ranked(
        &mut self,
        body: Body,
        lanes: &mut u64,
        rank: impl FnOnce() -> Option<usize>,
    ) -> Option<usize> {
        match self {
            // At the last cut no future gravity reads the counters.
            Self::Terminal(seen) => {
                if body.safe != 0 {
                    return None;
                }
                let bucket = rank()?;
                seen.insert(body, false).then_some(bucket)
            }
            // Witness passes keep the real body on the node. A miss
            // still goes to the exact pass with all outstanding goals.
            Self::Charged(seen) => {
                // Sample each pose before and after charging, separately
                // for the original piece and the replacement.
                let slot = &mut seen[pose_index(body.pose)];
                let bit = 1 << (2 * u8::from(body.held) + u8::from(body.turns == 63));
                if *slot & bit != 0 {
                    return None;
                }
                let bucket = rank()?;
                *slot |= bit;
                Some(bucket)
            }
            Self::Climb {
                graph,
                paths,
                left,
                high,
                seen,
            } => {
                let i = graph.index_of(body)?;
                let path = paths[i];
                // A kick can either lose the launch phase or raise a
                // short first landing to .1 for the next crossing.
                let phase = body.phase();
                let band = if !body.regular() {
                    3
                } else if phase > *high {
                    2
                } else if f64::from_bits(body.y)
                    <= height_origin(body.pose.piece) - f64::from(body.pose.y) - 1. + 0.000001
                {
                    // Compare at the actual row: a translated first
                    // microcell can exceed the integer nudge by an ulp.
                    4
                } else {
                    usize::from(phase < 0.099998)
                };
                let slot = &mut seen[i][band];
                let mut next = *slot;
                // A detour to a new low clears local speed. Keep
                // both sides of the lifetime kick threshold.
                let mask = if !path.fits(body) {
                    // A slower approach may still clear a gate after
                    // an earlier overrun. Above the guide's cap, these
                    // lanes are unused by any on-route launch.
                    if body.total == 31
                        && body.turns > 30
                        && (body.resets < super::MAX_LOCK_RESETS || phase < 0.099998)
                    {
                        // Fast arrivals use bits 22..25 for spare
                        // resets. Keep their budget separate from
                        // the unboosted lane after a new low.
                        if path.beats == 1 {
                            let spare = u64::from(super::MAX_LOCK_RESETS - body.resets);
                            next += spare.saturating_sub((next >> 22) & 15) << 22;
                        }
                        // If the approach cannot carry any boost,
                        // one boosted detour can seek a new low.
                        // At launch still try every slower speed.
                        let first = if path.detour() { 31 } else { body.turns };
                        u64::MAX << first
                    } else if body.total == 31 && body.turns <= 30 && path.beats > 1 {
                        // A spare beat can buy a recharge. On the tight
                        // ascent keep improvements one turn at a time.
                        let spare = if path.beats < *left {
                            1
                        } else {
                            31 - u64::from(body.turns)
                        };
                        next += spare.saturating_sub((next >> 22) & 31) << 22;
                        0
                    } else {
                        1 << u8::from(body.total == 31)
                    }
                } else if path.beats == 1 && *left > 1 && (31..63).contains(&body.turns) {
                    // Sample one partial charge per immunity class
                    // for a detour to the last gate. Earlier gates
                    // may need an exact speed that survives both.
                    1 << (20 + u8::from(body.total == 31))
                } else if body.turns == 63 && body.total < 31 {
                    // Full speed can precede immunity on a restored surplus.
                    1 << 28
                } else if body.turns >= 29 {
                    // A pair from 29 reaches the first boosted lane.
                    1 << body.turns
                } else if body.total < 31 {
                    1 << 2
                } else if *high < 1. && body.turns >= super::MAX_LOCK_RESETS {
                    // The last approach turns can supply the missing speed.
                    1 << 3
                } else {
                    // Below boost, one spare reset can keep contact live.
                    let resets = path.launch_resets(body, *left);
                    ((1 << (super::MAX_LOCK_RESETS + 1)) - (1 << resets)) << 4
                };
                next |= mask;
                if *slot == next {
                    return None;
                }
                let bucket = rank()?;
                *slot = next;
                Some(bucket)
            }
            Self::Brake {
                graph,
                paths,
                left,
                fall,
                after_wait,
                seen,
            } => {
                // A narrow airborne gate needs a low fraction, whereas
                // a forced landing needs an unspent lock reset. Keep a
                // representative for each side of the one-row crossing.
                let phase = body.phase();
                let boost = body.turns.saturating_sub(30);
                // A fresh kick can already cross a third row at 29G;
                // preserve a shorter approach under that threshold.
                let gate = (*fall + 0.1).floor().max(2.);
                let band = if !body.regular() {
                    3
                } else if (phase - 0.1).abs() < 0.0000005 {
                    2
                } else if phase + *fall < gate {
                    1
                } else if phase + *fall + 1.65 >= 4. {
                    4
                } else {
                    0
                };
                let lane = 4 * band + 2 * usize::from(body.total == 31) + usize::from(boost > 0);
                let i = graph.index_of(body)?;
                let path = paths[i];
                let narrow = *after_wait && path.beats > 1 && path.one_row;
                // After spending the spare beat, the next airborne
                // entrance must retain this fraction or kick to .1.
                // Skip an overshoot even at base speed; leave the
                // rounding boundary and other approaches to the search.
                let earliest = if body.total == 31 {
                    phase
                } else {
                    phase.min(0.1)
                };
                if narrow && path.beats == *left && path.airborne && earliest + *fall > 2.000001 {
                    return None;
                }
                let best = &mut seen[i][lane];
                let resets = path.launch_resets(body, *left);
                // Before boost, a longer route with fewer turns may
                // reach a narrow gate without accelerating. A shorter
                // one may instead keep a spare reset for contact.
                if boost == 0 {
                    // Once immune, any unboosted approach within the
                    // guide's cap can take its turns to the first gate.
                    let turns = if narrow && body.total == 31 && path.fits(body) {
                        0
                    } else {
                        body.turns
                    };
                    if best.0 <= resets && best.1 <= turns {
                        return None;
                    }
                    let bucket = rank()?;
                    best.0 = best.0.min(resets);
                    best.1 = best.1.min(turns);
                    return Some(bucket);
                }
                let phase_cost = if path.detour() && body.total == 31 {
                    // A detour above the cap aims for a new low,
                    // which erases the boost before the ascent.
                    0
                } else if body.turns == 63 && body.total == 31 && path.beats < *left {
                    // With a spare beat, a full-speed loop through
                    // a shaft can accumulate the missing fraction.
                    ((1. - phase) * 20.) as u8
                } else if phase + *fall < 2. {
                    // At the launch itself the last speed below
                    // overrun can reach a second row that a slower
                    // representative would miss.
                    let edge = path.taps == 0 && path.cap == body.turns;
                    if edge { 0 } else { boost }
                } else {
                    let travel = *fall + f64::from(boost) * 0.05;
                    let landed = super::free_fall_y(f64::from_bits(body.y), travel);
                    (landed.fract() * 20.) as u8
                };
                // Under mandatory slams a route through several
                // contacts may need every remaining lock reset.
                let cost = if *fall >= 2. {
                    (resets, phase_cost)
                } else {
                    (phase_cost, resets)
                };
                if *best <= cost {
                    return None;
                }
                let bucket = rank()?;
                *best = cost;
                Some(bucket)
            }
            Self::Opening(best) => {
                let (resets, turns) = &mut best[body.slot()];
                let charge = body.turns.max(30);
                if body.resets >= *resets && charge >= *turns {
                    return None;
                }
                let bucket = rank()?;
                *resets = (*resets).min(body.resets);
                *turns = (*turns).min(charge);
                Some(bucket)
            }
            Self::Sample {
                seen,
                opening_cap,
                cut,
            } => {
                let b = body.key();
                let unlock = matches!(cut, SampleCut::Unlock { .. });
                let split = match cut {
                    SampleCut::Natural { split, .. } => *split,
                    _ => 50,
                };
                let speed = match b.turns {
                    0..=30 => 0,
                    t if t < split => 1,
                    31..=62 => 2,
                    _ => 3,
                };
                // A pair can stop one turn short of the chosen speed.
                let crossing =
                    opening_cap.is_some_and(|limit| (b.turns..=b.turns + 1).contains(&limit));
                let flags = if b.safe > 1 && (b.regular() || crossing) {
                    // A long flight can spend the old delay after a new
                    // low. When probing such a natural lock, try the speed
                    // bands first. Exact still visits every partial charge.
                    let tune_low = b.low == b.pose.y
                        && (b.resets < super::MAX_LOCK_RESETS
                            || !matches!(cut, SampleCut::Natural { left, .. } if !b.timer_cold(*left)));
                    // Above the record, a partial charge can carry through
                    // several one-beat waits without forcing a lock.
                    let carry = unlock && b.low < b.pose.y && b.resets < super::MAX_LOCK_RESETS;
                    if crossing || (tune_low || carry) && (50..63).contains(&b.turns) {
                        b.turns
                    } else {
                        // The .1 phase after a kick can fit through a
                        // one-row gate that the spawn phase overshoots.
                        let low_phase = f64::from_bits(b.y).fract() <= 0.100001;
                        16 | speed | (u8::from(low_phase) << 7)
                    }
                } else if matches!(cut, SampleCut::AfterUnlock)
                    && b.safe <= 1
                    && b.turns == 63
                    && b.total == 31
                    && b.resets == super::MAX_LOCK_RESETS
                    && b.low < b.pose.y
                    && f64::from_bits(b.y).fract() > 0.5
                {
                    // A full charge above the record low survives row
                    // crossings. Split class 15: the two halves of the
                    // row can reach different gates on the next wait.
                    16
                } else {
                    speed << 2 | (b.total / 31) << 1 | u8::from(f64::from_bits(b.y).fract() > 0.1)
                };
                if let SampleCut::High { graph, low, best } = cut {
                    let i = graph.index_of(b)?;
                    let lane = 2 * flags + u8::from(b.resets == super::MAX_LOCK_RESETS);
                    let (old, fresh) = &mut best[i][lane as usize];
                    let retained = b.low == *low;
                    if if retained { *old } else { b.low <= *fresh } {
                        return None;
                    }
                    let bucket = rank()?;
                    if retained {
                        *old = true;
                    } else {
                        *fresh = b.low;
                    }
                    return Some(bucket);
                }
                // Natural locks can need every fraction. At unlock a
                // lower charge may be the only one that stops on the
                // last row without expiring the inherited timer.
                let score = if b.safe > 1 && !unlock {
                    f64::from_bits(b.y)
                } else if matches!(cut, SampleCut::Unlock { contact: true }) {
                    -f64::from(b.turns.saturating_sub(30))
                } else {
                    0.
                };
                let row = seen.entry(b.row_key(flags, b.resets / super::MAX_LOCK_RESETS));
                if let Occupied(best) = &row
                    && score <= *best.get()
                {
                    return None;
                }
                let bucket = rank()?;
                row.insert_entry(score);
                Some(bucket)
            }
            Self::Exact {
                seen,
                min_resets,
                height_mask,
                remaining,
                batch,
                sample_raw,
                graph,
                last_wait,
                ..
            } => {
                let mut b = body.key();
                // No continuation within this pass can expire a cold
                // timer, even if every remaining wait spends delay.
                if b.locking != 0 && b.timer_cold(*remaining) {
                    b.locking = 0;
                }
                if *batch && b.resets == super::MAX_LOCK_RESETS {
                    let (key, lane) = b.arrival(*height_mask, b.resets);
                    let row = seen.entry(key);
                    let mask = if *lanes == 0 { 1 << lane } else { *lanes };
                    let prior = match &row {
                        Occupied(bits) => *bits.get(),
                        _ => 0,
                    };
                    if mask & !prior == 0 {
                        return None;
                    }
                    let bucket = rank()?;
                    *row.or_default() |= mask;
                    *lanes &= !prior;
                    return Some(bucket);
                }
                let regular = b.regular();
                // During the witness pass try both sides of the three
                // caps. Exact retains the original counters on a miss.
                if !regular && *sample_raw {
                    b.turns = u8::from(b.turns == 63);
                    b.resets = u8::from(b.resets == super::MAX_LOCK_RESETS);
                    b.total = u8::from(b.total == 31);
                }
                if regular && let Some(i) = graph.vertex_of(b) {
                    if b.safe > 1
                        && let Some(last) = last_wait
                    {
                        let row = &mut last[i];
                        let next = Pressure {
                            low: b.low,
                            turns: b.turns,
                            resets: b.resets,
                            locking: f64::from_bits(b.locking),
                        };
                        if row.iter().any(|old| old.dominates(next)) {
                            return None;
                        }
                        let bucket = rank()?;
                        row.retain(|old| !next.dominates(*old));
                        row.push(next);
                        return Some(bucket);
                    }
                    // No tap on this row can touch support or kick to
                    // another height. Leaving it by falling sets a new
                    // low, clearing resets before they can force a lock.
                    if b.low == b.pose.y
                        && f64::from_bits(b.locking) == 0.
                        && graph.free_rows[b.held as usize] & (1 << (b.pose.y + 3)) != 0
                    {
                        b.resets = 0;
                    }
                }
                // If the next wait still leaves hard drop disabled,
                // resets are in the key. One bit per charge suffices.
                if b.safe > 1 {
                    // On a raw last wait retain the exact height and kick
                    // row. After turn 30 a full charge keeps every tap and
                    // can only add pressure. A failed whole probe stays
                    // blocked; a successful partial step alone cannot lock.
                    if last_wait.is_some() && b.total == 31 {
                        let (full, _) = b.arrival(*height_mask, super::MAX_LOCK_RESETS);
                        if seen.get(&full).is_some_and(|bits| *bits >> 63 != 0) {
                            return None;
                        }
                    }
                    let (arrival, lane) = b.arrival(*height_mask, b.resets);
                    let row = seen.entry(arrival);
                    let bit = 1 << lane;
                    if let Occupied(bits) = &row
                        && *bits.get() & bit != 0
                    {
                        return None;
                    }
                    let bucket = rank()?;
                    *row.or_default() |= bit;
                    return Some(bucket);
                }
                // Fewer resets preserve every move and cannot force an
                // earlier lock. If they avert a natural lock on support,
                // a hard drop at that cut gives the same cells and Spin.
                let resets = if regular { 0 } else { b.resets };
                let (arrival, lane) = b.arrival(*height_mask, resets);
                let row = min_resets.entry(arrival);
                if let Occupied(best) = &row
                    && b.resets >= best.get()[lane]
                {
                    return None;
                }
                let bucket = rank()?;
                row.or_insert([u8::MAX; 64])[lane] = b.resets;
                Some(bucket)
            }
        }
    }

    #[inline(always)]
    fn insert(
        &mut self,
        body: Body,
        via: Link,
        mut lanes: u64,
        links: &mut Vec<Link>,
        queues: &mut [VecDeque<(Node, u64)>],
        rank: impl FnOnce() -> Option<usize>,
    ) -> bool {
        let Some(bucket) = self.admit_ranked(body, &mut lanes, rank) else {
            return false;
        };
        let node = Node {
            body,
            link: links.len(),
        };
        // Without slams, shorter tap prefixes can often cover every
        // longer charge in a single visit. A slam can instead reach a
        // new low immediately, so explore that branch in depth.
        if lanes != 0 && matches!(self, Self::Exact { instant: false, .. }) {
            queues[bucket].push_front((node, lanes));
        } else {
            queues[bucket].push_back((node, lanes));
        }
        links.push(via);
        true
    }
}

type Target = (bool, OutputKey);

// Group unresolved signatures by the earliest cut allowed by the projection.
type Pending = BTreeMap<u16, Vec<Target>>;

enum Pass<'a> {
    Opening,
    Charged { held: bool },
    Unlock(&'a reverse::Graph),
    Climb(&'a reverse::Slice<'a>, &'a [reverse::Climb]),
    Sample(&'a reverse::Slice<'a>),
    Exact(&'a reverse::Slice<'a>, Time),
}

struct Search<'a> {
    initial: &'a RealtimeGame,
    scratch: RealtimeGame,
    swap: Option<PieceState>,
    // Only a restored root can occupy a cell forbidden to active pieces.
    // Every successful tap or fall leaves that pose for good.
    ceiling: Option<PieceState>,
    deadline: Time,
    // Latest cut priced after proving a soft drop would overrun
    // every open column without clearing the inherited pressure.
    pressure_window: u64,
    // An unresolved unlock target requires the untouched first contact.
    contact_at_unlock: bool,
    links: Vec<Link>,
    frontier: Vec<(Body, Link)>,
    boundary: Rows<(usize, u64, i8), (Probe, u32)>,
    out: &'a mut FirstLockTable,
    locks: BTreeMap<Target, FirstLock<std::ops::Range<usize>>>,
    possible: VisitSet<Target>,
}

// One cut can end at any remaining subframe up to the frame boundary.
// Do not manufacture cuts on a long wait: they change rounding and gravity.
fn cuts(now: Time, deadline: Time) -> impl Iterator<Item = Time> {
    let t = now.ticks();
    let last = deadline.ticks().min(t.saturating_add(50 - t % 50));
    (t / 5 + 1..=last / 5).map(|beat| Time::from_ticks(beat * 5))
}

pub(super) const fn tap(at: Time, key: InputKey) -> [InputEvent; 2] {
    [
        InputEvent {
            at,
            key,
            edge: KeyEdge::Down,
        },
        InputEvent {
            at,
            key,
            edge: KeyEdge::Up,
        },
    ]
}

fn shift_taps(inputs: &mut Vec<InputEvent>, at: Time, dx: i8) {
    let key = if dx < 0 {
        InputKey::MoveLeft
    } else {
        InputKey::MoveRight
    };
    for _ in 0..dx.unsigned_abs() {
        inputs.extend_from_slice(&tap(at, key));
    }
}

impl RealtimeGame {
    /// Enumerate every reachable first lock at its earliest replay cut.
    /// A long search can be restricted with [`Self::first_locks_until`].
    pub fn first_locks(&self) -> Vec<FirstLock> {
        self.first_locks_until(Time::from_ticks(u64::MAX))
    }

    /// Earliest first locks through an inclusive absolute deadline. Inputs
    /// are allowed at multiples of five ticks. A non-aligned snapshot keeps
    /// its original held keys until the first input or frame boundary.
    pub fn first_locks_until(&self, deadline: Time) -> Vec<FirstLock> {
        let mut out = FirstLockTable::default();
        self.first_locks_into(deadline, &mut out);
        out.iter_parts()
            .map(|row| row.map_inputs(|parts| parts.concat()))
            .collect()
    }

    /// Replace the entire table, reusing its storage across independent queries.
    /// The deadline is inclusive, as in [`Self::first_locks_until`].
    pub fn first_locks_into(&self, deadline: Time, out: &mut FirstLockTable) {
        out.clear();
        if self.game.is_dead() || deadline < self.now {
            return;
        }
        if self.now.ticks().is_multiple_of(5) {
            let direct = self.direct_locks(deadline, out);
            match &direct {
                Some(missing) if missing.is_empty() => return,
                Some(_) => {}
                None => out.clear(),
            }
            let mut scratch = self.clone();
            scratch.last_horizontal = None;
            let active = self.game.active();
            let mut search = Search {
                initial: self,
                scratch,
                swap: self.game.branch_start(true),
                ceiling: (active.y > active.piece.spawn().y
                    && self.game.board().collides_active(&active))
                .then_some(active),
                deadline,
                pressure_window: 0,
                contact_at_unlock: false,
                links: vec![Link::new(0, self.now, Action::Start)],
                frontier: Vec::new(),
                boundary: Rows::default(),
                out,
                locks: BTreeMap::new(),
                possible: VisitSet::default(),
            };
            search.run(direct);
            search.out.rows.extend(search.locks.into_values());
        } else {
            for lock in self.off_grid(deadline).into_values() {
                out.push(lock);
            }
        }
        // Merge the projected witnesses with the later exact-search results.
        out.rows.sort_by_key(|l| l.at);
        if let Some(s) = &mut out.shared
            && !s.prefix.is_empty()
        {
            s.joined
                .resize_with(out.columns.len() + out.rows.len(), Default::default);
        }
    }

    // A partial first frame is the only part where automatic repeats
    // cannot be replaced by immediate taps. The first cut may also be
    // the first lock. Keep it explicit even if the suffix starts later.
    #[cold]
    fn off_grid(&self, deadline: Time) -> BTreeMap<Target, FirstLock> {
        let mut best = BTreeMap::<Target, FirstLock>::new();
        let mut suffixes = FirstLockTable::default();
        let mut earlier = smallvec::SmallVec::<[(Time, Body); 10]>::new();
        let mut trial = self.clone();
        trial.last_horizontal = None;
        for at in cuts(self.now, deadline) {
            let mut g = self.clone();
            let cut = InputEvent {
                at,
                key: InputKey::SoftDrop,
                edge: KeyEdge::Up,
            };
            if g.advance_motion(at, None) {
                g.slam(None);
                let state = g.game.active();
                if g.game.board().collides_active(&state) {
                    continue;
                }
                let used_hold = g.game.hold_used();
                let key = (used_hold, output_key(&state, g.spin));
                if best.get(&key).is_none_or(|old| at < old.at) {
                    best.insert(
                        key,
                        FirstLock {
                            at,
                            state,
                            spin: g.spin,
                            used_hold,
                            inputs: vec![cut],
                        },
                    );
                }
                continue;
            }
            // An earlier cut can release the horizontal keys and wait
            // here at the original soft-drop setting. Replay the split:
            // rounding, repeats and a new low can all change the result.
            // The extra step only makes hard drop available sooner.
            let body = Body::read(&g, g.game.hold_used());
            let covered = earlier.iter().rev().any(|&(start, source)| {
                source.load(&mut trial, start, self.soft_drop_held);
                !trial.advance_motion(at, None)
                    && Body::read(&trial, body.held)
                        == Body {
                            safe: body.safe.saturating_sub(1),
                            ..body
                        }
            });
            earlier.push((at, body));
            if covered {
                continue;
            }
            if at.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut g.gravity, at.logic_frame_floor());
            }
            // Later first cuts often produce the same menu. Copy only
            // improving tapes before replacing this cut's scratch table.
            g.first_locks_into(deadline, &mut suffixes);
            for lock in suffixes.iter_parts() {
                let key = (lock.used_hold, output_key(&lock.state, lock.spin));
                if best.get(&key).is_some_and(|old| old.at <= lock.at) {
                    continue;
                }
                let lock = lock.map_inputs(|[prefix, tail]| {
                    if prefix.first().or_else(|| tail.first()).unwrap().at == at {
                        return [prefix, tail].concat();
                    }
                    let marker = InputEvent {
                        key: InputKey::HardDrop,
                        ..cut
                    };
                    [&[marker], prefix, tail].concat()
                });
                best.insert(key, lock);
            }
        }
        best
    }

    // All wall-legal columns can be reached by rotating in the middle
    // and then shifting. When they exhaust the geometric set there are
    // no tucks left to time. The same argument covers a safe-lock wait
    // if even maximum boost cannot touch the stack before it expires.
    fn direct_locks(&self, deadline: Time, locks: &mut FirstLockTable) -> Option<Pending> {
        let active = self.game.active();
        let spawn = active.piece.spawn();
        if self.spin != Spin::None || active.y > spawn.y || self.gravity >= 20.0 {
            return None;
        }
        let board = self.game.board();
        let terrain = board
            .cols
            .iter()
            .fold(board.unknown_garbage_rows, |a, b| a | b);
        let top = (64 - terrain.leading_zeros()) as i8;
        // This same clearance proves the replacement can spawn normally.
        // Clutch and block-out are resolved in the general search.
        let swap = if self.game.hold_used() {
            None
        } else {
            self.game.hold_piece_opt().map(crate::Piece::spawn)
        };
        if top > active.y || swap.is_some_and(|p| top > p.y) {
            return None;
        }
        let at = Time::from_ticks(
            self.now
                .ticks()
                .checked_add(u64::from(self.safe_lock_steps) * 5)?,
        );
        // Even a two-row first probe must succeed in every column.
        if active.y - top < 2 && !Body::read(self, self.game.hold_used()).regular() {
            return None;
        }
        if self.safe_lock_steps != 0 {
            self.wait_in_air(top, swap, deadline)?;
            // Every positive segment, including a frame end, consumes
            // one step. At most one such segment fits between grid cuts.
            if at > deadline {
                return Some(Pending::new());
            }
        }
        locks.at = at;
        let plan = direct::plan(active.piece, swap.map(|s| s.piece));
        let shared = !self.left.held
            && !self.right.held
            && !self.soft_drop_held
            && self.safe_lock_steps <= 1
            && active.x == spawn.x
            && active.rot == spawn.rot;
        if shared {
            locks.columns = plan.columns();
            locks.first_held = if self.game.hold_used() {
                0
            } else {
                plan.active_count
            };
            plan.stamp(&mut locks.inputs, at);
        }
        let cols = board.cols.map(|c| (c | board.unknown_garbage_rows) as u32);
        let current =
            crate::movegen::OpenLandings::scan(&cols, active.piece, &mut locks.heights[0]);
        let other = swap.and_then(|p| {
            crate::movegen::OpenLandings::scan(&cols, p.piece, &mut locks.heights[1])
        });
        if shared && current.is_none() && other.is_none() {
            return Some(Pending::new());
        }
        self.open_routes(
            deadline,
            locks,
            top,
            swap,
            [current, other],
            (!shared).then_some(plan),
        )
    }

    // Keep route search and its scratch space off the direct-only path.
    // Unaligned pieces need individual programs even for straight drops.
    #[inline(never)]
    fn open_routes(
        &self,
        deadline: Time,
        locks: &mut FirstLockTable,
        top: i8,
        swap: Option<PieceState>,
        [current, other]: [Option<crate::movegen::OpenLandings>; 2],
        unshared: Option<&direct::Plan>,
    ) -> Option<Pending> {
        use InputKey::*;
        let at = locks.at;
        let board = self.game.board();
        let active = self.game.active();
        let mut missing = Pending::new();
        let recovery =
            self.safe_lock_steps != 0 || !Body::read(self, self.game.hold_used()).regular();
        let mut releases;
        let prefix = if let Some(plan) = unshared {
            releases = self.releases();
            for t in 1..self.safe_lock_steps {
                releases.push(InputEvent {
                    at: Time::from_ticks(self.now.ticks() + 5 * u64::from(t)),
                    key: SoftDrop,
                    edge: KeyEdge::Up,
                });
            }
            let direct = plan.columns().len();
            locks.rows.reserve(direct);
            locks.inputs.reserve(direct * (releases.len() + 10));
            releases.as_slice()
        } else {
            &[]
        };
        for (hold, pose, drops) in [(false, Some(active), current), (true, swap, other)] {
            let Some(pose) = pose else { continue };
            let used_hold = hold || self.game.hold_used();
            let center = pose.piece.spawn().x;
            let branch = OpenBranch::new(
                self,
                pose,
                hold,
                !recovery && drops.as_ref().is_some_and(|d| d.vertical_minis),
            );
            let finish = |out: &mut FirstLockTable, start, at, state, spin| {
                out.inputs.extend_from_slice(&tap(at, HardDrop));
                out.rows.push(FirstLock {
                    at,
                    state,
                    spin,
                    used_hold,
                    inputs: start..out.inputs.len(),
                });
            };
            if let Some(plan) = unshared {
                let (active, other) = plan.columns().split_at(plan.active_count);
                for col in if hold { other } else { active } {
                    let state = col.at(&locks.heights);
                    let i = branch.align(&mut locks.inputs, prefix, at, center, state);
                    finish(locks, i, at, state, Spin::None);
                }
            }
            let Some(drops) = drops else { continue };
            // A same-cut slam reaches regular support even if its first
            // step skips a row. A timed flight needs the restored phase.
            if recovery && !branch.instant {
                self.air_entries(&branch, drops, locks, deadline)?;
                continue;
            }
            let mut extras = drops.extras;
            // Without an instant slam, all taps at the initial height stay
            // in open air. An extra landing needs at least one later cut.
            let instant = branch.instant;
            let arrive = if instant {
                at
            } else if let Some(t) = cuts(at, deadline).next() {
                t
            } else {
                continue;
            };
            let count = extras.len();
            let mut projection = None;
            let mut flights = Flights::new();
            let finite = !instant && self.timing.sdf != 41;
            let timed =
                finite || !instant && !hold && self.locking >= super::LOCK_DELAY_FRAMES - 0.1;
            let down = timed.then(|| {
                // On solid columns each downward SRS test has already
                // failed at the same x higher up. For the 2 -> 0 half
                // turn, the in-place test fits above the source cells.
                if branch.vertical_minis
                    || board.cols.iter().all(|&c| {
                        let col = c | board.unknown_garbage_rows;
                        col & (col + 1) == 0
                    })
                {
                    DownKicks::default()
                } else {
                    branch.map().down_kicks(pose)
                }
            });
            // Start soft drop in open air. Reserve the last shift for the
            // first slam cut, so the descent also sets up the exit phase.
            let touch = |inputs: &mut Vec<InputEvent>, entry: PieceState, slam: Option<Time>| {
                let last = if slam.is_none() {
                    0
                } else if entry.x > center {
                    1
                } else {
                    -1
                };
                let i = branch.align(inputs, prefix, at, center, entry.offset(-last, 0));
                inputs.push(InputEvent {
                    at,
                    key: SoftDrop,
                    edge: KeyEdge::Down,
                });
                let end = slam.unwrap_or(arrive);
                shift_taps(inputs, end, last);
                inputs.push(InputEvent {
                    at: end,
                    key: SoftDrop,
                    edge: KeyEdge::Up,
                });
                i
            };
            // Same branch only: a closed suffix and the flight that
            // reached it at the first possible cut.
            let mut closed: Option<(_, usize)> = None;
            for index in 0..count {
                let (state, spin) = extras[index];
                use flight::Flight;
                // A single missing entrance builds the projection for
                // every remaining goal on this branch.
                let cut = if projection.is_some() {
                    Flight::Search
                } else if instant {
                    Flight::Slam { at, open: true }
                } else if let Some(down) = down {
                    self.flight_cut(&branch, top, down, state, spin, deadline)
                } else {
                    Flight::Drop
                };
                let (t, airborne) = match cut {
                    Flight::PastDeadline => continue,
                    Flight::At { arrive, lowest, .. } => (arrive, finite.then_some(lowest)),
                    Flight::Slam { at, .. } => (at, None),
                    Flight::Drop | Flight::Search => (arrive, None),
                };
                let i = locks.inputs.len();
                let enter =
                    |entry: PieceState, inputs: &mut Vec<InputEvent>, flights: &mut Flights| {
                        match cut {
                            Flight::At { soft, .. } => {
                                reach_flight(flights, entry, t, inputs, |inputs, start| {
                                    branch.align(inputs, prefix, at, center, entry);
                                    self.fly(&branch, entry, t, soft, inputs, start)
                                })
                            }
                            Flight::Slam { .. } => {
                                touch(inputs, entry, Some(t));
                                true
                            }
                            Flight::Drop
                                if hold
                                    || entry.y < self.lowest_y
                                        && self.locking < super::LOCK_DELAY_FRAMES - 0.1 =>
                            {
                                touch(inputs, entry, None);
                                true
                            }
                            _ => false,
                        }
                    };
                let check = matches!(cut, Flight::Slam { open: false, .. });
                if !matches!(cut, Flight::Search)
                    && let Some(path) = branch.last_entry(state, spin, airborne)
                    && enter(path.from, &mut locks.inputs, &mut flights)
                {
                    path.emit(&mut locks.inputs, t);
                    if !check {
                        finish(locks, i, t, path.end, spin);
                        continue;
                    }
                    locks.inputs.extend_from_slice(&tap(t, HardDrop));
                    if locks.verify(
                        self,
                        i,
                        output_key(&state, spin),
                        &branch,
                        &mut flights,
                        &[],
                    ) {
                        continue;
                    }
                }
                let key = output_key(&state, spin);
                // Work back through the entire same-cut suffix before
                // building the timed graph. Unheld shifts are optional
                // only while natural gravity stays below 20G.
                if !branch.vertical_minis && !matches!(cut, Flight::Search) {
                    use ingress::Access;
                    let mut exits = ingress::Exits::new(&branch, state, spin);
                    if let Some((seen, index)) = &closed
                        && let Some(path) = exits.rejoin(seen, flights[*index].entry)
                    {
                        let f = &flights[*index];
                        locks.inputs.extend_from_within(f.inputs.clone());
                        let end = exits.emit(path, &mut locks.inputs, f.at);
                        finish(locks, i, f.at, end, spin);
                        continue;
                    }
                    let mut clock = self.clock();
                    clock.advance(((t - at).ticks() / 5) as u16);
                    let access = if clock.gravity < 20. && !check {
                        exits.find(airborne, |p| enter(p, &mut locks.inputs, &mut flights))
                    } else {
                        Access::Unresolved
                    };
                    if let Access::Via(path) = access {
                        let end = exits.emit(path, &mut locks.inputs, t);
                        finish(locks, i, t, end, spin);
                        continue;
                    }
                    if recovery {
                        return None;
                    }
                    let exhausted = matches!(access, Access::NeedsFall);
                    let later = exhausted
                        || !instant
                            && matches!(cut, Flight::Slam { .. })
                            && branch.map().needs_fall(pose, state);
                    let next = if later {
                        let Some(next) = cuts(t, deadline).next() else {
                            continue;
                        };
                        clock.advance(1);
                        next
                    } else {
                        t
                    };
                    if clock.gravity < 20.
                        && let Some((f, path)) = flights
                            .iter()
                            .rev()
                            .filter(|f| f.at == next)
                            .find_map(|f| exits.at(f.entry).map(|path| (f, path)))
                    {
                        locks.inputs.extend_from_within(f.inputs.clone());
                        let end = exits.emit(path, &mut locks.inputs, next);
                        finish(locks, i, next, end, spin);
                        continue;
                    }
                    if later {
                        let second = exhausted
                            && self.timing.sdf == 41
                            && self.gravity <= 3.
                            && exits.needs_two();
                        let end = if second {
                            let Some(end) = cuts(next, deadline).next() else {
                                continue;
                            };
                            clock.advance(1);
                            end
                        } else {
                            next
                        };
                        let flight = flights.len();
                        if exits.launch(self.gravity, second, |launch, pair, count, path| {
                            let inputs = &mut locks.inputs;
                            let start = if second && launch.from.y == pose.y {
                                branch.align(inputs, prefix, at, center, launch.from)
                            } else {
                                touch(inputs, launch.from, Some(t))
                            };
                            super::turn_pairs(inputs, t, pair, count);
                            launch.emit(inputs, t);
                            inputs.push(InputEvent {
                                at: end,
                                key: SoftDrop,
                                edge: KeyEdge::Up,
                            });
                            exits.emit(path, inputs, end);
                            inputs.extend_from_slice(&tap(end, HardDrop));
                            locks.verify(self, start, key, &branch, &mut flights, &[])
                        }) {
                            if exhausted && clock.gravity < 20. && flight < flights.len() {
                                closed = Some((exits.seen, flight));
                            }
                            continue;
                        }
                    } else if airborne.is_some()
                        && clock.gravity < 20.
                        && let Some(f) = flights
                            .iter()
                            .rev()
                            .find(|f| f.at == t - crate::Duration::from_subframes(1))
                    {
                        // A known flight can enter the shaft one cut earlier.
                        // Try only whole rows ending on support. The actual
                        // clock, phase and possible natural lock are replayed.
                        let soft = (clock.gravity / 10.).max(0.05) * f64::from(self.handling.sdf);
                        let mut prior = exits.before_fall((1.65 + soft) as i8, 0);
                        if let Some(path) = prior.connect(f.entry) {
                            let inputs = &mut locks.inputs;
                            inputs.extend_from_within(f.inputs.clone());
                            if let Some((_, pair)) = crate::movegen::timed::charge_pair(
                                |p| branch.map().collides(p),
                                f.entry,
                                true,
                            ) {
                                super::turn_pairs(inputs, f.at, pair, 32);
                            }
                            let mut landing = prior.emit(path, inputs, f.at);
                            landing.y = branch.map().drop_y(&landing);
                            inputs.push(InputEvent {
                                at: f.at,
                                key: SoftDrop,
                                edge: KeyEdge::Down,
                            });
                            inputs.push(InputEvent {
                                at: t,
                                key: SoftDrop,
                                edge: KeyEdge::Up,
                            });
                            exits.emit(exits.at(landing).unwrap(), inputs, t);
                            inputs.extend_from_slice(&tap(t, HardDrop));
                            if locks.verify(self, i, key, &branch, &mut flights, &[]) {
                                continue;
                            }
                        }
                    }
                }
                if projection.is_none() {
                    // Above the highest buried ray, extra lock or downward
                    // kick, every legal pose can be approached from the sky.
                    // A finite flight can jump straight to this frontier.
                    let top = if finite {
                        let exits = extras.iter().map(|(p, _)| {
                            p.y + i8::from(
                                p.rot == 0
                                    && matches!(
                                        p.piece,
                                        crate::Piece::I | crate::Piece::S | crate::Piece::Z
                                    ),
                            )
                        });
                        let highest = exits
                            .chain(down.map(DownKicks::highest))
                            .fold(branch.map().highest_buried(pose), i8::max);
                        top.min(highest)
                    } else {
                        top
                    };
                    projection = Envelope::new(
                        &self.game,
                        self.clock(),
                        (self.fall_state(), self.spin),
                        self.handling,
                        hold,
                        deadline,
                        Some(OpenBand { count, top }),
                    );
                    // Shallower entrances usually need less charge. Prefer
                    // those prefixes when several exits share a cut.
                    if finite && !branch.vertical_minis {
                        extras[index + 1..].sort_unstable_by_key(|(p, _)| -p.y);
                    }
                }
                let envelope = projection.as_mut()?;
                let i = locks.inputs.len();
                if let Some((t, rest)) = self.projected_flight(
                    &branch,
                    envelope,
                    key,
                    &mut flights,
                    &mut locks.inputs,
                    prefix,
                ) {
                    finish(locks, i, t, rest, spin);
                    continue;
                }
                // A different entrance can reach this exit on the same
                // cut. Reuse the verified flight before charging again.
                let (_, beat) = envelope.goals().find(|&(k, _)| k == key)?;
                let end = self.now + crate::Duration::from_subframes(beat.into());
                if finite
                    && !branch.vertical_minis
                    && let Some(f) = flights.iter().rev().find(|f| f.at == end)
                {
                    let mut clock = self.clock();
                    clock.advance(beat);
                    if clock.gravity < 20. {
                        let mut exits = ingress::Exits::new(&branch, state, spin);
                        if let Some(path) = exits.connect(f.entry) {
                            locks.inputs.extend_from_within(f.inputs.clone());
                            let rest = exits.emit(path, &mut locks.inputs, end);
                            finish(locks, i, end, rest, spin);
                            continue;
                        }
                    }
                }
                if let Some((rest, charges)) = envelope.witness(key, prefix, &mut locks.inputs) {
                    if instant && locks.inputs.last()?.at == at {
                        // The same-cut chain is exact when slams are legal.
                        locks.rows.push(FirstLock {
                            at,
                            state: rest,
                            spin,
                            used_hold,
                            inputs: i..locks.inputs.len(),
                        });
                        continue;
                    }
                    if locks.verify(self, i, key, &branch, &mut flights, &charges) {
                        continue;
                    }
                }
                // A failed route doesn't invalidate any of the other
                // witnesses. Keep them and search just the missing exits.
                if beat == 0 {
                    return None;
                }
                missing.entry(beat).or_default().push((used_hold, key));
            }
        }
        Some(missing)
    }
}

struct OpenBranch<'a> {
    board: &'a crate::Board,
    spawn: PieceState,
    fall: FallState,
    hold: bool,
    instant: bool,
    vertical_minis: bool,
    map: std::cell::OnceCell<CollisionMap>,
}

impl<'a> OpenBranch<'a> {
    fn new(game: &'a RealtimeGame, spawn: PieceState, hold: bool, vertical_minis: bool) -> Self {
        Self {
            board: game.game.board(),
            spawn,
            fall: game.fall_state().branch(hold, spawn),
            hold,
            instant: game.is_20g(true),
            vertical_minis,
            map: std::cell::OnceCell::new(),
        }
    }

    fn map(&self) -> &CollisionMap {
        self.map
            .get_or_init(|| CollisionMap::new(self.board, self.spawn.piece))
    }

    // Rotate where both faces fit, preserving the original subrow height.
    // In open air the pivot can always be the center, even for wall columns.
    fn align(
        &self,
        inputs: &mut Vec<InputEvent>,
        prefix: &[InputEvent],
        at: Time,
        pivot: i8,
        dest: PieceState,
    ) -> usize {
        let start = inputs.len();
        inputs.extend_from_slice(prefix);
        if self.hold {
            inputs.extend_from_slice(&tap(at, InputKey::Hold));
        }
        if dest.rot == self.spawn.rot {
            shift_taps(inputs, at, dest.x - self.spawn.x);
        } else {
            shift_taps(inputs, at, pivot - self.spawn.x);
            inputs.extend_from_slice(&tap(at, rotation_key(self.spawn.rot, dest.rot)));
            shift_taps(inputs, at, dest.x - pivot);
        }
        start
    }
}

// Taps depend on the kick row. The raw height also determines whether
// a whole probe succeeds and how many steps then reach support.
#[derive(Clone, Copy)]
struct Probe {
    controls: reverse::Controls,
    steps: Option<u8>,
}

impl Probe {
    fn clear(controls: reverse::Controls) -> Self {
        Self {
            steps: Some(controls.clearance),
            controls,
        }
    }

    // A blocked whole probe may still permit a partial step, but a
    // successful partial step alone cannot lock. A failed one stays put.
    fn drop_rows(&self) -> u8 {
        if self.steps.is_some() {
            self.controls.clearance
        } else {
            0
        }
    }
}

// A new low clears the inherited charge, so the same pose can launch
// a slower flight into a narrow opening.
struct TapClosure<'g> {
    graph: Option<&'g reverse::Graph>,
    seen: Projection,
    low: i8,
    released: NodeSet,
    raw: Vec<(u64, u32)>,
}

impl TapClosure<'_> {
    fn single_band(&self, low: i8) -> bool {
        self.seen.near.is_none() || low < self.low
    }

    fn poses(&mut self, low: i8) -> &mut NodeSet {
        if low < self.low {
            &mut self.released
        } else {
            &mut self.seen.poses
        }
    }

    #[inline(always)]
    fn insert(&mut self, b: Body) -> bool {
        if b.regular() {
            if self.single_band(b.low) {
                return self.poses(b.low).insert(b.key().slot());
            }
        } else if let Some(i) = self.graph.and_then(|g| g.index_of(b))
            && let Some((y, totals)) = self.raw.get_mut(i)
        {
            // Cache one exact boundary height per launch vertex. A kick
            // can change the rounding lattice; keep other heights separate.
            if *totals == 0 || *y == b.y {
                *y = b.y;
                return admit_total(totals, b.key().total, true);
            }
        }
        self.seen.insert(b, true)
    }

    // Test the destinations before computing counters or replay links.
    // A regular turn stays regular: both band endpoints lie on the
    // coarsest board lattice and a fresh kick resets phase to .1.
    // After immunity a raw turn keeps the lifetime count but can
    // still change the height lattice. Compare its exact translation.
    #[inline(always)]
    fn projected_taps(
        &mut self,
        g: &mut RealtimeGame,
        now: Time,
        b: Body,
        c: &reverse::Controls,
        mut emit: impl FnMut(Body, Action),
    ) {
        use InputKey::*;
        let regular = b.regular();
        let mut admit = |pose, spin, y| {
            let dest = Body { pose, spin, y, ..b };
            if regular {
                self.poses(b.low).insert(dest.key().slot())
            } else {
                self.insert(dest)
            }
        };
        for (delta, key) in [(1, RotateCw), (3, RotateCcw), (2, Rotate180)] {
            if let Some(r) = c.turn(b.pose, delta) {
                let y = super::turn_height(b.pose, f64::from_bits(b.y), b.total.into(), r);
                if admit(r.state, r.spin, y.to_bits()) {
                    b.load(g, now, false);
                    g.turn_motion(r);
                    emit(Body::read(g, b.held), Action::Tap(key));
                }
            }
            if b.pose.piece == crate::Piece::O {
                break;
            }
        }
        let sides = [(-1, MoveLeft), (1, MoveRight)];
        for (bottom, (dx, key)) in c.sides.into_iter().zip(sides) {
            let pose = b.pose.offset(dx, 0);
            if bottom.is_some() && admit(pose, Spin::None, b.y) {
                b.load(g, now, false);
                g.shift_motion(pose, None);
                emit(Body::read(g, b.held), Action::Tap(key));
            }
        }
        if !g.is_20g(true) {
            return;
        }
        for (bottom, (dx, key)) in c.sides.into_iter().zip(sides) {
            let Some(y) = bottom else { continue };
            // A raw probe crosses one or two rows. Only a one-row gap
            // needs the rounding test. A blocked optional slam repeats
            // the plain shift above; a successful one is always regular.
            if y == b.pose.y
                || !regular
                    && y + 1 == b.pose.y
                    && super::fall_step_y(f64::from_bits(b.y), 1.)
                        > height_origin(b.pose.piece) - f64::from(y)
            {
                continue;
            }
            let moved = b.pose.offset(dx, 0);
            let rest = Body {
                pose: PieceState { y, ..moved },
                spin: Spin::None,
                ..b
            };
            if self.poses(b.low.min(y)).insert(rest.key().slot()) {
                b.load(g, now, true);
                g.shift_motion(moved, regular.then_some(y));
                emit(Body::read(g, b.held), Action::Slam(key));
            }
        }
    }
}

// Every possible first wait starts in the same tap closure.
#[derive(Default)]
struct BoundaryPrefix {
    starts: Vec<(Node, Option<u8>)>,
    seen: Rows<Arrival, u64>,
}

impl BoundaryPrefix {
    fn admit(&mut self, body: Body) -> bool {
        let b = body.key();
        let (key, lane) = b.arrival(u64::MAX, b.resets);
        let bits = self.seen.entry(key).or_default();
        let bit = 1 << lane;
        let new = *bits & bit == 0;
        *bits |= bit;
        new
    }
}

// Boundary poses needed in the ordinary graph. A kick can reach the
// same pose as a fall while retaining the old low and all its pressure.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Entrance {
    pose: PieceState,
    spin: Spin,
    via: EntryStep,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EntryStep {
    Turn,
    Fall { fresh: bool },
    BlockedShift,
}

impl<'a> Search<'a> {
    fn probe(&self, b: Body, graph: Option<&reverse::Graph>) -> Option<Probe> {
        // A partial probe that stays on a restored ceiling cell fails
        // even though a whole step can leave it. Probe both cells live.
        if self.ceiling == Some(b.pose) {
            return None;
        }
        if let Some(c) = graph.and_then(|g| g.controls(b)) {
            return Some(Probe::clear(*c));
        }
        if !self.boundary.is_empty() {
            return self.boundary.get(&b.probe_key()).map(|p| p.0);
        }
        graph?.double_probe(b)
    }

    // Project the actual taps up to the first successful fall or phase
    // reset. Whole-step probes can stop one row early, and an integer
    // kick can enter a component outside the ordinary SRS closure.
    fn boundary_landings(
        &mut self,
        root: Node,
        reuse: bool,
        entries: &mut VisitSet<Entrance>,
    ) -> Option<BoundaryPrefix> {
        let start = root.body;
        let now = self.initial.now;
        let mut swap = self.swap;
        let mut prefix = reuse.then(|| {
            let mut p = BoundaryPrefix::default();
            p.admit(start);
            p
        });
        // Reach each launch in the fewest taps, even when another
        // path to it can spend hundreds of turns on a capped counter.
        let mut queue = VecDeque::from([root]);
        let board = self.initial.game.board();
        let map = CollisionMap::new(board, start.pose.piece);
        let minimum = reverse::minimum_travel(self.initial.gravity, start.turns);
        let probe = reverse::minimum_probe(self.initial.gravity, start.turns);
        let whole = probe >= 1.;
        let step = probe.min(1.);
        // With a compulsory whole probe, every wait still on the
        // boundary spends delay. Each reset below 15 can buy another
        // 30 frames. Allow an extra frame for the strict expiry test.
        let delays = u16::from((super::MAX_LOCK_RESETS - start.resets).max(1));
        let beats = delays * (super::LOCK_DELAY_FRAMES as u16 * 10) + 10;
        let budget = ((self.deadline - now).ticks() / 5).min(u64::from(beats)) as u16;
        let slam = whole
            && self
                .initial
                .clock()
                .first_slam(budget, self.initial.handling)
                .is_some();
        while let Some(node) = queue.pop_front() {
            // Hold always starts regular. The projection needs just this
            // piece, but the real prefix must retain the actual O rotation.
            let b = if prefix.is_some() {
                node.body
            } else {
                node.body.key()
            };
            let g = &mut self.scratch;
            let key @ (_, _, kick_y) = b.probe_key();
            let (
                Probe {
                    controls: moves,
                    steps,
                },
                totals,
            ) = self.boundary.entry(key).or_insert_with(|| {
                b.load(g, now, false);
                let controls = reverse::Controls::new(board, &map, b.pose, kick_y);
                let room = controls.clearance as i8;
                let rest = b.pose.offset(0, -room);
                let falls = g.internal_fall(1.);
                let end = if falls { rest } else { b.pose };
                // The ceil of the rounded step is monotone, including
                // the nudge. A blocked wait stays raw, not on support.
                let y = super::fall_step_y(f64::from_bits(b.y), step);
                let crossing = b.pose.y - (height_origin(b.pose.piece) - y.ceil()) as i8;
                // Only the untouched snapshot can carry Spin in the
                // air. A compulsory crossing erases it unless blocked.
                // While blocked, no tap can add pressure and keep it.
                let unlock = u16::from(b.safe) <= budget;
                let first = b.pose.y - g.game.active().y;
                let keep = if falls {
                    unlock && (step == 0. || crossing == 0)
                } else {
                    unlock
                        || b.resets >= super::MAX_LOCK_RESETS
                        || !b.timer_cold(usize::from(budget))
                };
                if room == 0
                    || b.spin == Spin::None
                    || b.safe == 0
                    || self.ceiling == Some(b.pose)
                    || keep && b.carries_spin(g, now, self.deadline)
                {
                    self.possible.insert((b.held, output_key(&end, b.spin)));
                }
                if falls && b.spin != Spin::None {
                    self.possible
                        .insert((b.held, output_key(&rest, Spin::None)));
                }
                // The first successful probe can cross two rows. The
                // remaining clearance costs one step per row.
                let steps = room - first + 1;
                if room > 0 && room >= crossing && (falls || !whole) {
                    let least = (minimum as i8).max(crossing).min(room);
                    // Even the widest SRS kick shifts only two columns.
                    // Excess distance at a capped, old low forces this
                    // lock. A same-time slam would not spend that wait.
                    let taps = b.pose.x.abs_diff(start.pose.x).div_ceil(2);
                    let forced = whole
                        && !slam
                        && rest.y >= start.low
                        && start.resets + taps >= super::MAX_LOCK_RESETS
                        && probe > f64::from(steps);
                    for rows in least..=room - i8::from(forced) {
                        let pose = b.pose.offset(0, -rows);
                        entries.insert(Entrance {
                            pose,
                            spin: if rows == 0 { b.spin } else { Spin::None },
                            via: EntryStep::Fall {
                                fresh: pose.y < start.low,
                            },
                        });
                    }
                }
                (
                    Probe {
                        controls,
                        steps: falls.then_some(steps as u8),
                    },
                    0,
                )
            });
            if let Some(prefix) = &mut prefix {
                prefix.starts.push((node, *steps));
                immediate(g, now, b, swap.take(), Some(moves), |body, action| {
                    if !prefix.admit(body) {
                        return;
                    }
                    let via = Link::new(node.link, now, action);
                    if body.regular() {
                        if body.held == start.held {
                            entries.insert(Entrance {
                                pose: body.pose,
                                spin: body.spin,
                                via: EntryStep::Turn,
                            });
                        }
                        self.frontier.push((body, via));
                    } else {
                        queue.push_back(Node {
                            body,
                            link: self.links.len(),
                        });
                        self.links.push(via);
                    }
                });
                continue;
            }
            // With no prefix to keep, only the lifetime turn count
            // affects taps before returning to a regular height.
            if !admit_total(totals, b.total, true) {
                continue;
            }
            for &turn in moves.turns.iter().flatten() {
                b.load(g, now, false);
                g.turn_motion(turn);
                let body = Body::read(g, b.held);
                if body.regular() {
                    entries.insert(Entrance {
                        pose: body.pose,
                        spin: body.spin,
                        via: EntryStep::Turn,
                    });
                } else {
                    queue.push_back(Node { body, link: 0 });
                    if body.total < 31 && self.ceiling != Some(b.pose) {
                        queue.push_back(Node {
                            body: Body { total: 31, ..body },
                            link: 0,
                        });
                    }
                }
            }
            // Before 20G the shifted pose and its entire ray are
            // processed together. At 20G only a blocked first probe
            // can leave the shifted piece on the boundary.
            for (&side, dx) in moves.sides.iter().zip([-1, 1]) {
                let Some(bottom) = side else { continue };
                let body = Body {
                    pose: b.pose.offset(dx, 0),
                    spin: Spin::None,
                    ..b
                };
                if g.is_20g(false) {
                    body.load(g, now, false);
                    if g.internal_fall(1.0) {
                        entries.insert(Entrance {
                            pose: PieceState {
                                y: bottom,
                                ..body.pose
                            },
                            spin: Spin::None,
                            via: EntryStep::Fall {
                                fresh: bottom < start.low,
                            },
                        });
                        continue;
                    }
                    if body.pose.y == bottom + 1 {
                        entries.insert(Entrance {
                            pose: body.pose,
                            spin: Spin::None,
                            via: EntryStep::BlockedShift,
                        });
                    }
                }
                queue.push_back(Node { body, link: 0 });
            }
        }
        prefix
    }

    // A restored ceiling cell is not a legal airborne row. Shifts
    // fail there, and even a partial fall must leave it in one probe.
    fn ceiling_exits(&mut self, b: Body) {
        // A slam that stays in the forbidden cell cannot be recorded.
        self.possible.remove(&(b.held, output_key(&b.pose, b.spin)));
        let probe = self.boundary[&b.key().probe_key()].0;
        if probe.controls.turns.iter().any(Option::is_some)
            || probe.controls.sides.iter().any(Option::is_some)
        {
            return;
        }

        // Zero travel can wait indefinitely but cannot change the
        // launch. Once gravity rises, every blocked segment spends
        // delay, so at most one more frame than the full delay can
        // raise the rate before lock.
        let g = self.initial;
        let mut peak = g.gravity;
        for _ in 0..=super::LOCK_DELAY_FRAMES as usize {
            peak += crate::rules::GRAVITY_STEP;
        }
        let [natural, soft] = g.fall_rates(peak, 1.);
        let boost = 0.5 * f64::from(b.turns.saturating_sub(30));
        let blocked = |distance: f64| {
            super::fall_step_y(g.falling_y, (distance + boost).min(1.)).ceil() == g.falling_y.ceil()
        };
        if !blocked(natural) {
            return;
        }

        // A soft drop that always overruns support can erase Spin,
        // but cannot leave a live piece if pressure forces the lock.
        let rest = b.pose.offset(0, -(probe.drop_rows() as i8));
        let shortest = 0.1 - f64::EPSILON;
        let travel = g.fall_rates(g.gravity, shortest)[1] + boost * shortest;
        let forced = (b.resets == super::MAX_LOCK_RESETS && rest.y >= b.low
            || g.locking + shortest > super::LOCK_DELAY_FRAMES)
            && probe.steps.is_some_and(|steps| travel > f64::from(steps));
        if blocked(soft) || forced {
            let (cells, spin) = output_key(&rest, b.spin);
            self.possible.retain(|&(held, (key, verdict))| {
                held != b.held
                    || key == cells && (verdict == spin || forced && verdict == Spin::None)
            });
        }
    }

    fn clear_row(&self) -> i8 {
        let board = self.initial.game.board();
        let rows = board
            .cols
            .iter()
            .fold(board.unknown_garbage_rows, |a, b| a | b);
        64 - rows.leading_zeros() as i8
    }

    // Settle direct locks only once their cut is due. Earlier cuts may
    // reach the same signature by splitting the wait and tapping again.
    fn first_wait(&mut self, prefix: &BoundaryPrefix, at: Time) {
        // All launches span the same interval. Keep one flight per
        // boost (0..=33) so adjacent columns can reuse the entire ladder.
        let mut flights = [FreeFlight::default(); 34];
        let mut locked = NodeSet::new();
        let live = (self.deadline - at).ticks() >= 5;
        if live {
            self.frontier.reserve(prefix.starts.len() * 2);
        }
        self.scratch.gravity = self.initial.gravity;
        let top = self.clear_row();
        let mut gravity = self.initial.gravity;
        if at.ticks().is_multiple_of(50) {
            crate::rules::finish_gravity_frame(&mut gravity, at.logic_frame_floor());
        }
        let mut airborne = [[0u64; 4]; 2];
        for &(node, steps) in &prefix.starts {
            let b = node.body;
            let flight = &mut flights[usize::from(b.turns.saturating_sub(30))];
            // Before the first fall both counts advance together. Reaching
            // 63 before immunity requires at least 33 local turns at launch,
            // so the lifetime lanes 0..=30 cannot alias a local turn here.
            let lane = 1u64 << b.lane();
            let shared = gravity < 20.
                && b.pose.y > top + 1
                && b.y == self.initial.falling_y.to_bits()
                && b.resets == super::MAX_LOCK_RESETS
                && b.spin == Spin::None;
            for soft in [false, true] {
                let seen = &mut airborne[soft as usize][b.pose.rot as usize];
                if shared && *seen & lane != 0 {
                    continue;
                }
                let via = Link::new(node.link, at, Action::Wait { soft });
                let g = &mut self.scratch;
                if let Some(next) = flight.advance(g, b, steps, self.initial.now, at, soft) {
                    if live {
                        // This whole flight stays above every column.
                        // One arrival can shift to all the others.
                        if shared && next.pose.y > top && next.resets == super::MAX_LOCK_RESETS {
                            *seen |= lane;
                        }
                        self.frontier.push((next, via));
                    }
                } else {
                    // Either we exhausted the step budget or the first
                    // whole probe was blocked. A slam cannot go farther.
                    let (p, spin) = (g.game.active(), g.spin);
                    if !locked.insert(phase_index(p, spin)) {
                        continue;
                    }
                    let link = self.links.len();
                    self.links.push(via);
                    self.record(p, spin, b.held, link, false);
                    self.links.pop();
                }
            }
        }
    }

    fn record(&mut self, state: PieceState, spin: Spin, used_hold: bool, link: usize, hard: bool) {
        if self.ceiling == Some(state) {
            return;
        }
        let at = self.links[link].at;
        let key = (used_hold, output_key(&state, spin));
        // Later cuts only search the outstanding signatures. A real
        // lock settles its target for the rest of this pass as well.
        if at != self.initial.now && !self.possible.remove(&key) {
            return;
        }
        if self.locks.get(&key).is_some_and(|l| l.at <= at) {
            return;
        }
        let inputs = self.tape(link, hard, None);
        self.locks.insert(
            key,
            FirstLock {
                at,
                state,
                spin,
                used_hold,
                inputs,
            },
        );
    }

    // Walk compact links backwards, then expand each charge directly
    // into the reusable output buffer in playback order.
    fn tape(
        &mut self,
        mut link: usize,
        hard: bool,
        prefix: Option<std::ops::Range<usize>>,
    ) -> std::ops::Range<usize> {
        use InputKey::*;
        use KeyEdge::*;
        let end = self.links[link].at;
        let mut path = smallvec::SmallVec::<[Link; 32]>::new();
        let mut extra = 0;
        loop {
            let mut step = self.links[link];
            if step.extra != 0 {
                extra = step.extra;
            } else if let Action::Charge(_, n @ 0) = &mut step.action {
                *n = std::mem::take(&mut extra);
            }
            path.push(step);
            if matches!(step.action, Action::Start | Action::Replayed(_)) {
                break;
            }
            link = step.parent;
        }
        let inputs = &mut self.out.inputs;
        let start = inputs.len();
        for &Link {
            parent, at, action, ..
        } in path.iter().rev()
        {
            match action {
                Action::Start => match &prefix {
                    Some(prefix) => inputs.extend_from_within(prefix.clone()),
                    None => inputs.extend(self.initial.releases()),
                },
                Action::Replayed(len) => {
                    inputs.extend_from_within(parent..parent + usize::from(len))
                }
                Action::Tap(k) => inputs.extend_from_slice(&tap(at, k)),
                Action::Slam(k) => {
                    let [down, up] = tap(at, SoftDrop);
                    inputs.push(down);
                    inputs.extend_from_slice(&tap(at, k));
                    inputs.push(up);
                }
                Action::Charge(pair, turns) => {
                    super::turn_pairs(inputs, at, pair, usize::from(turns / 2));
                }
                Action::Wait { soft } => {
                    if soft {
                        inputs.push(InputEvent {
                            at: self.links[parent].at,
                            key: SoftDrop,
                            edge: Down,
                        });
                    }
                    inputs.push(InputEvent {
                        at,
                        key: SoftDrop,
                        edge: Up,
                    });
                }
            }
        }
        if hard {
            inputs.extend_from_slice(&tap(end, HardDrop));
        }
        start..inputs.len()
    }

    // A matching lower bound and a real first-lock witness settle a goal
    // without enumerating the counter combinations that lead to it.
    fn forecast(&mut self, root: Node, climbs: &mut Vec<(OpenBranch<'a>, Envelope)>) -> Pending {
        let g = self.initial;
        let releases = g.releases();
        let mut pending = Pending::new();
        let first = cuts(g.now, self.deadline).next();
        let mut opening = match root.body.safe {
            0 => Some(g.now),
            1 => first,
            _ => None,
        };
        // Only an untouched piece can carry the snapshot's Spin into
        // the first cut. Even the slowest flight can erase it before
        // hard drop is enabled. Later turns still set their own Spin.
        let mut spin = g.spin;
        if root.body.safe != 0
            && spin != Spin::None
            && let Some(next) = first
        {
            root.body.load(&mut self.scratch, g.now, false);
            self.scratch.advance_motion(next, None);
            spin = self.scratch.spin;
        }
        for hold in [false, true] {
            let used = hold || g.game.hold_used();
            let Some(mut envelope) = Envelope::new(
                &g.game,
                g.clock(),
                (g.fall_state(), spin),
                g.handling,
                hold,
                self.deadline,
                None,
            ) else {
                continue;
            };
            if let Some(at) = opening {
                // With one safety step left the same taps still reach
                // this column. If gravity locks on the next cut, finish
                // with a release so we don't hard drop the next piece.
                let finish = |inputs: &mut Vec<InputEvent>, start| {
                    if at > g.now {
                        let mut trial = g.clone();
                        for &event in &inputs[start..] {
                            trial.input(event).unwrap();
                        }
                        if trial.advance_motion(at, None) {
                            inputs.push(InputEvent {
                                at,
                                key: InputKey::SoftDrop,
                                edge: KeyEdge::Up,
                            });
                            return;
                        }
                    }
                    inputs.extend_from_slice(&tap(at, InputKey::HardDrop));
                };
                if let Some(openings) = envelope.openings(&releases, &mut self.out.inputs, finish) {
                    for (spin, state, inputs) in openings {
                        self.out.rows.push(FirstLock {
                            at,
                            state,
                            spin,
                            used_hold: used,
                            inputs,
                        });
                    }
                } else {
                    // Only the future gravity permits a slam. Close both
                    // branches with the real controls at this timestamp.
                    self.instant(root, None, None);
                    opening = None;
                }
            }
            let goals = envelope
                .goals()
                .filter(|&(_, beat)| opening.is_none() || beat != 0)
                .collect::<Vec<_>>();
            if goals.is_empty() {
                continue;
            }
            let pose = if hold {
                self.swap.unwrap()
            } else {
                root.body.pose
            };
            let branch = OpenBranch::new(g, pose, hold, false);
            let mut flights = Flights::new();
            let out = &mut *self.out;
            let mut climb = false;
            for (key, beat) in goals {
                let target = (used, key);
                if self.locks.contains_key(&target) {
                    continue;
                }
                let delay = crate::Duration::from_subframes(beat.max(1).into());
                if delay > self.deadline - g.now {
                    continue;
                }
                let start = out.inputs.len();
                if let Some((at, state)) = g.projected_flight(
                    &branch,
                    &envelope,
                    key,
                    &mut flights,
                    &mut out.inputs,
                    &releases,
                ) {
                    out.inputs.extend_from_slice(&tap(at, InputKey::HardDrop));
                    out.rows.push(FirstLock {
                        at,
                        state,
                        spin: key.1,
                        used_hold: used,
                        inputs: start..out.inputs.len(),
                    });
                    continue;
                }
                if beat != 0
                    && let Some((_, charges)) = envelope.witness(key, &releases, &mut out.inputs)
                    && out.verify(g, start, key, &branch, &mut flights, &charges)
                {
                    continue;
                }
                pending.entry(beat.max(1)).or_default().push(target);
                climb |= beat >= 3 && g.timing.sdf == 41 && root.body.safe <= 1;
            }
            if climb {
                climbs.push((branch, envelope));
            }
        }
        pending
    }

    fn run(&mut self, direct: Option<Pending>) {
        let now = self.initial.now;
        let deadline = (self.deadline - now).ticks() / 5;
        let root = Node {
            body: Body::read(self.initial, self.initial.game.hold_used()),
            link: 0,
        };
        let ceiling = self.ceiling.is_some();
        let mut regular = !ceiling && root.body.regular();
        let mut first_cuts = cuts(now, self.deadline).peekable();
        let first = first_cuts.peek().copied();
        let mut prefix = None;
        let mut entries = VisitSet::default();
        let mut prepared = None;
        let mut climbs = Vec::new();
        let mut sampled = 0;
        let mut missed_climb = None;
        let mut unlock = (root.body.safe > 1).then_some(u64::from(root.body.safe));
        let mut pending = if let Some((graph, mut pending)) = self.launch(root, &mut entries) {
            if root.body.pose.piece == crate::Piece::O
                && root.body.spin == Spin::None
                && pending
                    .values()
                    .flatten()
                    .any(|key| key.0 == root.body.held)
            {
                graph.price_square(self, root, &mut pending);
            }
            // A soft drop that overruns every open column locks there
            // after the last reset. The only live shortcut to the stack
            // is then a descent in the untouched column before any tap.
            let b = root.body;
            let g = self.initial;
            let p = b.pose;
            let early = || {
                // A new local charge can still inherit kick immunity.
                if b.safe <= 1
                    || b.resets + 1 < super::MAX_LOCK_RESETS
                    || b.turns <= 30 && b.total <= 30
                    || b.spin != Spin::None
                    || g.is_20g(true)
                    || g.fall_rates(g.gravity, 0.1 - f64::EPSILON)[1]
                        <= f64::from(p.y) - f64::from(b.low)
                {
                    return None;
                }
                let top = self.clear_row();
                if p.y <= top + 1 {
                    return None;
                }
                if !pending.values().flatten().any(|k| k.0 == b.held) {
                    return None;
                }
                // A new low would release the pressure even on a tapped
                // descent. Check all four origins, not just unique cells.
                let map = CollisionMap::new(g.game.board(), p.piece);
                // Earliest cut not ruled out via a soft landing. Direct
                // rays are free; absent exits keep the full price unless
                // the proof used a finite deadline.
                let mut exits = Rows::default();
                let mut reopen = u16::MAX;
                for rot in 0..4 {
                    for x in -2..=8 {
                        let mut q = PieceState { x, rot, ..p };
                        if map.collides(&q) {
                            continue;
                        }
                        q.y = map.drop_y(&q);
                        if q.y < b.low {
                            return None;
                        }
                        exits.insert(output_key(&q, Spin::None), 0);
                    }
                }
                // All untouched descents land in the same pose. Grant
                // the first microcell, the earliest gravity and only
                // the minimum delay spent by the blocked probe.
                if b.resets < super::MAX_LOCK_RESETS {
                    let mut after = g.clone();
                    after.locking += 0.1 - f64::EPSILON;
                    if after.locking <= super::LOCK_DELAY_FRAMES {
                        after.slam(None);
                        // A delayed descent may arrive with any phase.
                        // The first possible cut has the exact slam phase.
                        let first_y = after.falling_y;
                        after.falling_y = after.falling_y.floor() + 0.000001;
                        // Even the earliest possible landing may cross
                        // a frame boundary. Every later wait then pays
                        // at least the raised rate.
                        let mut contact = g.clock();
                        contact.advance(1);
                        after.now = contact.now;
                        after.gravity = contact.gravity;
                        // The modeled first contact consumed one wait.
                        after.safe_lock_steps -= 1;
                        // Only the original piece is being repriced.
                        after.game.hold_used = true;
                        let mut reach = reverse::Graph::new(&after, &entries, 1);
                        let safe = u16::from(b.safe);
                        let through = deadline.min(u64::from(safe));
                        let (targets, used_deadline) =
                            reach.reachable(&after, &entries, first_y, through.saturating_sub(1));
                        if used_deadline {
                            reopen = through as u16 + 1;
                        }
                        // An exit that survives through unlock may still
                        // miss the last natural cut. Reuse this graph and
                        // its paid rows only for unsettled approach keys.
                        let needs_prior = |&(held, key): &Target| {
                            held == b.held
                                && !exits.contains_key(&key)
                                && targets.contains(&(true, key))
                        };
                        let mut earlier_keys = pending.range(..safe).flat_map(|(_, keys)| keys);
                        let prior = (through == u64::from(safe) && earlier_keys.any(needs_prior))
                            .then(|| reach.reachable(&after, &entries, first_y, through - 2).0);
                        for target in targets {
                            let late = prior.as_ref().is_some_and(|p| !p.contains(&target));
                            exits.entry(target.1).or_insert(if late { safe } else { 0 });
                        }
                    }
                }
                Some((exits, reopen))
            };
            if let Some((exits, reopen)) = early() {
                let earliest = graph.pressure_prices(g, deadline);
                for (at, keys) in std::mem::take(&mut pending) {
                    for key in keys {
                        let mut price = at;
                        let limit = exits.get(&key.1).copied().unwrap_or(reopen);
                        if key.0 == b.held && limit != 0 {
                            let natural = earliest(key);
                            let due = natural.min(limit);
                            self.pressure_window = self.pressure_window.max(u64::from(due));
                            if self
                                .locks
                                .get(&key)
                                .is_some_and(|l| (l.at - now).ticks() <= u64::from(due) * 5)
                            {
                                continue;
                            }
                            price = at.max(due);
                            self.contact_at_unlock |= price == u16::from(b.safe) && natural > price;
                        }
                        if u64::from(price) <= deadline {
                            pending.entry(price).or_default().push(key);
                        }
                    }
                }
            }
            let Some((&beat, goals)) = pending.first_key_value() else {
                return;
            };
            regular |= root.body.safe > 1
                && self.boundary.is_empty()
                && graph.vertex_of(root.body).is_some();
            // The launch wave already tried a fast descent. When a
            // contact can expire the inherited timer, try the filtered
            // speeds at unlock instead of repeating a full-width burst.
            if self.initial.timing.sdf != 41
                && !self.initial.is_20g(true)
                && !root.body.timer_cold(root.body.safe.into())
            {
                unlock = None;
            }
            // A batch at unlock can settle several exits before building
            // the exact first-wait frontier or any reverse labels.
            if unlock == Some(u64::from(beat)) && goals.len() > 1 && self.possible.is_empty() {
                self.possible.extend(goals);
                let end = now + crate::Duration::from_subframes(beat.into());
                self.until(root, end, Pass::Unlock(&graph));
                unlock = None;
                self.scratch.gravity = self.initial.gravity;
                self.links.truncate(1);
                if self.possible.is_empty() {
                    pending.remove(&beat);
                } else {
                    pending
                        .get_mut(&beat)
                        .unwrap()
                        .retain(|k| self.possible.contains(k));
                }
                if pending.is_empty() {
                    return;
                }
                self.possible.clear();
            }
            prepared = Some(graph);
            pending
        } else if regular {
            let pending = direct.unwrap_or_else(|| self.forecast(root, &mut climbs));
            let Some((&beat, goals)) = pending.first_key_value() else {
                return;
            };
            // Try a single exit at full speed before building the graph.
            // Only the requested branch can contribute to this witness.
            if self.initial.timing.sdf != 41
                && root.body.safe <= 1
                && pending.len() == 1
                && let &[target] = goals.as_slice()
            {
                let end = now + crate::Duration::from_subframes(beat.into());
                self.possible.insert(target);
                self.until(root, end, Pass::Charged { held: target.0 });
                if self.possible.is_empty() {
                    return;
                }
                self.possible.clear();
                self.links.truncate(1);
            }
            pending
        } else {
            Pending::new()
        };
        // Every priced exit with an actual tape is already reachable.
        let covered = root.body.safe > 1
            && prepared.is_some()
            && self.possible.is_empty()
            && pending
                .values()
                .flatten()
                .all(|k| self.locks.contains_key(k));
        let raw_opening = !regular && self.boundary.is_empty();
        let climb = !ceiling
            && reverse::Graph::high_stack(self.initial)
            && root.body.pose.piece != crate::Piece::O
            && self.initial.gravity <= 400.;
        // The first ten beats are priced with all tap and fall edges.
        // Only a lowered kick can seed an extra opening component.
        let fly = raw_opening && climb && deadline <= 10;
        if raw_opening {
            if first.is_none() {
                self.instant(root, None, None);
                return;
            }
            // A replacement always enters the graph at spawn. Its
            // earliest Hold may depend on time, but not on the original
            // piece's projected landings.
            let current =
                prepared.is_none() || root.body.held || pending.values().flatten().any(|k| !k.0);
            // At the upper endpoint the graph gives both the first
            // double probe and the remaining steps, even after kicks.
            // At natural 20G a stalled slam is the only edge to a
            // shifted pose one row above support. Seed those as well.
            let projected = fly
                && root.body.phase() >= Body::DOUBLE_PROBE
                && self.initial.gravity < 20.
                && super::kick_row(
                    root.body.pose,
                    self.initial.falling_y,
                    self.initial.total_rotations,
                ) == root.body.pose.y;
            if current && !projected {
                // Before boost, the first probe near the record can
                // erase many launches at the same speed. If only natural
                // locks remain to be timed, project the raw entrances but
                // let reverse labels guide the taps and uncut waits.
                let safe = root.body.safe;
                let by_unlock = |key: &Target| {
                    self.locks
                        .get(key)
                        .is_some_and(|lock| (lock.at - now).ticks() <= u64::from(safe) * 5)
                };
                let natural = prepared.is_some()
                    && root.body.turns <= 30
                    && root.body.low >= root.body.pose.y - 1
                    && (deadline < u64::from(safe) || pending.values().flatten().all(by_unlock));
                // Spare resets multiply the raw launch speeds. Project
                // the taps until the witness pass needs exact counters.
                // Keep the frontier for a known lock on a hot timer.
                let spread = prepared.is_some()
                    && root.body.resets + 1 < super::MAX_LOCK_RESETS
                    && root.body.turns < 63
                    && (root.body.turns > 30 || root.body.total > 30)
                    && (root.body.timer_cold(safe.into())
                        || !pending.values().flatten().any(by_unlock));
                // At unlock the first-wait frontier still supplies exact
                // charge choices. A later approach samples natural flight.
                // Instant shifts add regular slam arrivals from every tap.
                let reuse = !ceiling
                    && safe > 1
                    && !natural
                    && !spread
                    && self.pressure_window <= deadline.min(u64::from(safe))
                    && !self.initial.is_20g(true);
                prefix = self.boundary_landings(root, reuse, &mut entries);
            }
        }
        let Some(first) = first else { return };
        // A group of unresolved one-beat exits can share a single sweep.
        // On high stacks even the first wait can need a charge detour;
        // let the reverse graph guide that approach too.
        if regular
            && root.body.safe <= 1
            && pending.get(&1).is_some_and(|v| v.len() > 1)
            && !reverse::Graph::high_stack(self.initial)
        {
            self.possible.extend(pending.remove(&1).unwrap());
            self.until(root, first, Pass::Opening);
            self.links.truncate(1);
            if self.possible.is_empty() && pending.is_empty() {
                return;
            }
        }
        // Without a same-cut regular entrance, every path must wait
        // from the boundary. No suffix remains after the only cut.
        if deadline == 1
            && self.frontier.is_empty()
            && let Some(launch) = &prefix
        {
            self.first_wait(launch, first);
            return;
        }
        // With only one wait there is no future approach to rule out.
        // The last-turn masks check the actual counters at departure.
        let priced = prepared.is_some();
        let mut graph =
            prepared.unwrap_or_else(|| reverse::Graph::new(self.initial, &entries, deadline));
        graph.prepare(self, &entries, climb);
        // Probe directly when gravity alone can cross the first row
        // or a boosted beat can build phase before the crossing.
        let phase = root.body.phase() + self.initial.gravity / 10.;
        let mut deferred = climb && regular && deadline > 1 && (phase >= 1. || phase + 0.05 < 1.);
        let filter = |s: &mut Self, graph: &mut reverse::Graph, pending: &mut Pending| {
            let (reachable, _) =
                graph.reachable(s.initial, &entries, s.initial.falling_y, deadline);
            if !regular && !priced && !fly {
                s.possible.extend(reachable);
                s.possible.retain(|k| !s.locks.contains_key(k));
                if ceiling {
                    s.ceiling_exits(root.body);
                }
            } else {
                // A first probe can lock above support or before the
                // first live vertex. Keep these exits with the graph's.
                pending.retain(|_, keys| {
                    keys.retain(|k| {
                        (reachable.contains(k) || s.possible.contains(k))
                            && s.locks.get(k).is_none_or(|l| l.at > now)
                    });
                    !keys.is_empty()
                });
                if regular {
                    s.possible.retain(|k| reachable.contains(k));
                } else {
                    s.possible.clear();
                }
            }
        };
        if fly {
            // The projection settles stalled boundary locks directly;
            // only the live graph has a price for a future approach.
            self.possible.clear();
        } else if raw_opening {
            self.instant(root, Some(&graph), None);
        }
        // Keep the recharge labels for regular entrances made by raw
        // kicks: they can rule out a detour that keeps the old record.
        if covered && self.frontier.is_empty() {
            self.possible.clear();
        } else if !deferred && !fly && (!regular || deadline > 1) {
            filter(self, &mut graph, &mut pending);
        }
        if !ceiling && !priced && root.body.safe == 1 && !self.possible.is_empty() {
            self.unlock_trial(root, &graph);
        }
        let square = !ceiling
            && !priced
            && root.body.safe <= 1
            && root.body.pose.piece == crate::Piece::O
            && root.body.spin == Spin::None
            && self.initial.gravity < 20.;
        if square
            || climb
                && (!regular
                    || reverse::minimum_travel(self.initial.gravity, root.body.turns) >= 1.)
        {
            // Reprice the exits still open after the one-beat probe too.
            if (square || !regular) && !self.possible.is_empty() {
                pending.entry(1).or_default().extend(self.possible.drain());
            }
            if square {
                // The O guide owns the active branch's witnesses;
                // retain the generic climb for the replacement.
                climbs.retain(|(branch, _)| branch.hold);
                self.scratch.gravity = self.initial.gravity;
                graph.price_square(self, root, &mut pending);
            } else if !regular || !graph.preprice_shaft(self.initial, deadline, &mut pending) {
                if !fly
                    && root.body.total == 31
                    && root.body.resets == super::MAX_LOCK_RESETS
                    && self.initial.gravity < 3.5
                    && reverse::minimum_probe(self.initial.gravity, root.body.turns) >= 1.
                    && !pending.is_empty()
                    && self.possible.is_empty()
                {
                    if deferred {
                        filter(self, &mut graph, &mut pending);
                        deferred = false;
                    }
                    self.possible.extend(pending.values().flatten().copied());
                    while !self.possible.is_empty() {
                        let total = self.possible.len();
                        let mut window = graph.slice(self.initial, &self.possible, first, first);
                        window.coast_entry(self, true);
                        if self.possible.len() == total {
                            break;
                        }
                    }
                    if self.possible.is_empty() {
                        return;
                    }
                    pending.retain(|_, group| {
                        group.retain(|key| self.possible.contains(key));
                        !group.is_empty()
                    });
                    self.possible.clear();
                }
                let (prices, openings) = graph.frame_prices(self.initial, deadline);
                if fly {
                    for (key, price) in prices {
                        if u64::from(price) <= deadline {
                            pending.entry(price.max(1)).or_default().push(key);
                        }
                    }
                } else {
                    for (due, keys) in std::mem::take(&mut pending) {
                        for key in keys {
                            let at = due.max(prices[&key]);
                            if u64::from(at) <= deadline {
                                pending.entry(at).or_default().push(key);
                            }
                        }
                    }
                }
                if fly {
                    self.instant(root, Some(&graph), Some((&mut pending, &openings)));
                    if pending.last_key_value().is_some_and(|(&t, _)| t >= 3)
                        && self.initial.gravity > 10.
                        && self.initial.gravity < 20.
                        && (root.body.total == 31 || self.initial.falling_y.fract() != 0.)
                        && root.body.phase() > 0.5
                    {
                        filter(self, &mut graph, &mut pending);
                    }
                }
            }
            if pending.is_empty() && self.possible.is_empty() {
                return;
            }
        }
        // Each pass settles only the earliest cut for the current set.
        let at = |beats: u64| Time::from_ticks(now.ticks() + beats * 5);
        let stable = (self.initial.clock().stable_ticks() - 1) / 5;
        if climb
            && deadline > 10
            && root.body.regular()
            && self.possible.is_empty()
            && graph.orbit(self, root, &pending, deadline)
        {
            return;
        }
        let mut beats = 1;
        while beats <= deadline {
            if self.possible.is_empty() {
                let Some((&next, _)) = pending.first_key_value() else {
                    return;
                };
                beats = u64::from(next);
                // An earlier first cut can still feed a later exit. No
                // new lock can be due until the next batch of targets.
                if let Some(launch) = &prefix {
                    while let Some(t) = first_cuts.next_if(|&t| t < at(beats)) {
                        self.first_wait(launch, t);
                    }
                    if first_cuts.peek().is_none() {
                        prefix = None;
                        if self.frontier.is_empty() {
                            return;
                        }
                    }
                }
            }
            if let Ok(t) = u16::try_from(beats)
                && let Some(targets) = pending.remove(&t)
            {
                self.possible.extend(targets);
                // A climb can use one more cut. Price the adjacent exits
                // in the same window rather than rebuilding after one beat.
                if t >= 3
                    && !climbs.is_empty()
                    && let Some(next) = pending.remove(&(t + 1))
                {
                    self.possible.extend(next);
                }
            }
            let mark = self.links.len();
            // A new target, hard-drop permission or peak gravity can
            // change the reverse labels. Extend the same suffix while
            // the frame clock stays in its constant-gravity opening.
            let mut window = if prefix.is_some() && beats >= u64::from(root.body.safe) {
                beats
            } else {
                deadline.min(if beats <= stable { stable } else { beats * 2 })
            };
            if let Some((&next, _)) = pending.first_key_value() {
                window = window.min(u64::from(next) - 1);
            }
            if beats < u64::from(root.body.safe) {
                window = window.min(u64::from(root.body.safe) - 1);
                // Reusing a later safety horizon would let a newly
                // enabled slam start a whole cut too early.
                if !self.initial.is_20g(true)
                    && let Some(instant) = self
                        .initial
                        .clock()
                        .first_slam((window - 1) as u16, self.initial.handling)
                {
                    window = beats.max((instant - now).ticks() / 5);
                }
            }
            let mut suffix = None;
            'windows: while beats <= window {
                // Natural-lock cuts are visited one by one. A first wait
                // adds arrivals without changing their common suffix;
                // rebuild it only if a direct lock retired a target.
                if let Some(launch) = &prefix
                    && let Some(t) = first_cuts.next_if_eq(&at(beats))
                {
                    let targets = self.possible.len();
                    self.first_wait(launch, t);
                    if first_cuts.peek().is_none() {
                        prefix = None;
                    }
                    if self.possible.is_empty() {
                        break;
                    }
                    if self.possible.len() != targets {
                        suffix = None;
                    }
                    if self.frontier.is_empty() && prefix.is_none() {
                        return;
                    }
                    // Direct locks at t are settled; every live arrival
                    // from this wait still needs at least one more cut.
                    if self.frontier.first().is_none_or(|(_, via)| via.at == t) {
                        beats += 1;
                        continue;
                    }
                }
                if priced || square {
                    // The wave stored a real upper bound for some goals.
                    // All strictly earlier cuts have now been settled.
                    let before = self.possible.len();
                    self.possible
                        .retain(|k| self.locks.get(k).is_none_or(|l| l.at > at(beats)));
                    if self.possible.is_empty() {
                        break;
                    }
                    if self.possible.len() < before {
                        suffix = None;
                    }
                }
                // A hard drop at unlock needs every cut. Try a batch
                // of charged paths before building the reverse tables.
                // A single goal benefits from the narrower slice below.
                if unlock == Some(beats) && self.possible.len() > 1 {
                    unlock = None;
                    self.until(root, at(beats), Pass::Unlock(&graph));
                    self.links.truncate(mark);
                    if self.possible.is_empty() {
                        break;
                    }
                }
                let targets = self.possible.len();
                let slice = suffix.get_or_insert_with(|| {
                    graph.slice(self.initial, &self.possible, at(beats), at(window))
                });
                if climb && beats > 1 && slice.sealed(root.body) {
                    self.possible.clear();
                    break;
                }
                // Probe each natural-lock cut before sweeping. Otherwise a
                // cheap witness one beat later can sit behind the entire
                // counter closure of an earlier cut.
                // Near the first live approach, retain the fixed-cut
                // pressure masks instead of sweeping a doubled horizon.
                let check = if window < u64::from(root.body.safe)
                    || beats <= self.pressure_window * 2
                    || climb
                        && beats <= 10
                        && self.initial.gravity < 10.
                        && self.possible.len() == 1
                {
                    beats
                } else {
                    window.min(beats * 2)
                };
                // An entrance with a physical witness can settle the
                // current batch before building any timed reverse layer.
                if climb
                    && self.frontier.is_empty()
                    && slice.trial_entrance(
                        self,
                        beats as usize,
                        check as usize,
                        pending.is_empty(),
                    )
                {
                    break 'windows;
                }
                // The tightest cut can have a much smaller search cone.
                // Settle it first, then sweep the remaining interval once.
                for sweep in [false, true] {
                    // A boundary root has no geometric label. Before
                    // sweeping test the actual prefix: any lock on its
                    // first wait was already recorded. At unlock, give
                    // the narrow fixed-cut search the first attempt.
                    let possible = |s: &reverse::Slice<'_>, cut| {
                        if self.frontier.is_empty() || !sweep && cut >= usize::from(root.body.safe)
                        {
                            return s.allows(root.body, 0, cut);
                        }
                        self.frontier
                            .iter()
                            .take_while(|(_, via)| via.at < at(cut as u64))
                            .any(|&(b, via)| {
                                s.allows(b, ((via.at - now).ticks() / 5) as usize, cut)
                            })
                    };
                    // The ray's clearance does not bound a partial probe
                    // that locks in place and only then slams to support.
                    let cut = if ceiling {
                        slice.through(beats as usize);
                        Some(beats as usize)
                    } else {
                        slice.next(beats as usize, check as usize, possible)
                    };
                    let Some(cut) = cut else {
                        // If even the relaxed graph rules out this
                        // window, defer the approach pass across the
                        // next gravity change or batch of goals as well.
                        if deferred
                            && check == window
                            && (check == deadline || check == stable || !pending.is_empty())
                        {
                            beats = check + 1;
                            break 'windows;
                        }
                        break;
                    };
                    beats = cut as u64;
                    // No later window needs a refined approach map.
                    // The initial low still bounds every live arrival.
                    if beats == deadline && cut <= 2 {
                        deferred = false;
                    }
                    let first = at(beats);
                    // A delayed candidate settles a goal only once the reverse
                    // bounds or the exact pass have excluded all earlier cuts.
                    for (branch, envelope) in &climbs {
                        let g = self.initial;
                        let out = &mut *self.out;
                        let used = branch.hold || g.game.hold_used();
                        let releases = g.releases();
                        self.possible.retain(|&(held, key)| {
                            let start = out.inputs.len();
                            if held == used
                                && let Some(charges) =
                                    envelope.climb(key, beats, &releases, &mut out.inputs)
                            {
                                let mut flights = Flights::new();
                                return !out.verify(g, start, key, branch, &mut flights, &charges);
                            }
                            true
                        });
                    }
                    if self.possible.len() != targets {
                        break 'windows;
                    }
                    if climb && cut >= 2 {
                        use reverse::Crossing;
                        match slice.crossing(self, cut) {
                            Crossing::Open => {}
                            Crossing::Closed => {
                                self.possible.clear();
                                break 'windows;
                            }
                            Crossing::Later(next) => {
                                beats = (next as u64).min(window + 1);
                                break 'windows;
                            }
                            Crossing::Tight { start, chamber } => {
                                slice.pair_flight(self, start, cut - start, &chamber);
                                if self.possible.len() != targets {
                                    break 'windows;
                                }
                            }
                        }
                    }
                    // Once kicks preserve the raw phase, every opening
                    // either keeps the double probe or spends it on a slam.
                    // Check both before expanding charging detours. For
                    // an already boosted two-beat launch the same probe
                    // also tests the first kick and the split fall.
                    let first_probe = climb
                        && root.body.phase() >= Body::DOUBLE_PROBE
                        && (root.body.total == 31 || cut == 2 && root.body.turns > 30);
                    if first_probe && !slice.launch_possible(cut) {
                        beats += 1;
                        break 'windows;
                    }
                    // Follow the approach before expanding all counters.
                    // A miss in the relaxed graph needs the ordinary
                    // reachability pass before the remaining searches.
                    if climb
                        && sampled != beats
                        && missed_climb != Some((beats, targets))
                        && let Some(paths) = slice.climb(cut)
                    {
                        self.until(root, first, Pass::Climb(slice, &paths));
                        self.links.truncate(mark);
                        if self.possible.len() != targets {
                            break 'windows;
                        }
                        // A deferred reachability check can return to
                        // this cut with the same outstanding signatures.
                        // Retry only if it narrowed the target set.
                        missed_climb = Some((beats, targets));
                        // The guide already tried a longer approach.
                        // Keep a second probe for a split two-beat fall.
                        if cut > 2 {
                            sampled = beats;
                        }
                    } else if deferred {
                        break;
                    }
                    if climb && !first_probe && !slice.launch_possible(cut) {
                        beats += 1;
                        break 'windows;
                    }
                    // An airborne exit after unlock may need the highest
                    // speed that still lets the final approach survive.
                    // Refine a missed safety probe with exact counters.
                    let slow_approach = root.body.safe > 1 && beats >= u64::from(root.body.safe);
                    // A one-beat climb has already tried its approach.
                    // The exact pass can use the last-turn masks directly.
                    if (!regular
                        || slice
                            .opening_limit()
                            .is_some_and(|n| n == 63 || slow_approach && n > 30))
                        && (root.body.safe <= 1 && !climb
                            || sampled != beats && (beats > 1 || regular && !climb))
                    {
                        sampled = beats;
                        self.until(root, first, Pass::Sample(slice));
                        self.links.truncate(mark);
                        if self.possible.len() != targets {
                            if climb {
                                sampled = 0;
                            }
                            break 'windows;
                        }
                    }
                    if deferred {
                        break;
                    }
                    let end = if sweep && beats < check {
                        slice.through(check as usize);
                        at(check)
                    } else {
                        first
                    };
                    let hit = self.until(root, end, Pass::Exact(slice, first));
                    self.links.truncate(mark);
                    if self.possible.len() != targets {
                        // A fixed natural-lock pass drains the whole cut.
                        // A sweep can stop at its first new signature.
                        beats = if window < u64::from(root.body.safe) {
                            beats + 1
                        } else {
                            (hit - now).ticks() / 5
                        };
                        break 'windows;
                    }
                    if beats == check {
                        break;
                    }
                    beats += 1;
                }
                if deferred {
                    deferred = false;
                    filter(self, &mut graph, &mut pending);
                    break;
                }
                // Safety has at most six natural cuts and a shared
                // suffix. Check survival once on leaving that window.
                if !covered
                    && (check == window || window >= u64::from(root.body.safe))
                    && pending.is_empty()
                    && !self.survives(root.body, at(check), slice)
                {
                    return;
                }
                beats = check + 1;
            }
        }
    }

    // A relaxed deadline may stay feasible long after all physical
    // approaches have died. Independently test for *any* live prefix at
    // the horizon, including an uncut flight ending beyond it. No phase,
    // charge or deadline pruning from the attempted witness search applies.
    fn survives(&mut self, root: Body, end: Time, slice: &reverse::Slice<'_>) -> bool {
        if end >= self.deadline {
            return false;
        }
        let useful = slice.productive(self.initial);
        let elapsed = |t: Time| ((t - self.initial.now).ticks() / 5) as usize;
        // No hard drop is attempted here. The safety countdown cannot
        // change either the next physical step or its productivity.
        let ceiling = self.ceiling;
        let mut seen = Rows::default();
        let mut stack = Vec::new();
        let mut offer = |stack: &mut Vec<_>, now, gravity, b: Body| {
            if ceiling != Some(b.pose) && !useful(b, elapsed(now)) {
                return;
            }
            let (key, lane) = Body { safe: 0, ..b.key() }.arrival(u64::MAX, b.resets);
            let row = seen.entry((now, key)).or_insert(0u64);
            let bit = 1 << lane;
            if *row & bit == 0 {
                *row |= bit;
                stack.push((now, gravity, b));
            }
        };
        offer(&mut stack, self.initial.now, self.initial.gravity, root);
        while let Some((now, gravity, b)) = stack.pop() {
            if now >= end {
                return true;
            }
            let probe = self.probe(b, Some(slice.graph));
            let g = &mut self.scratch;
            g.gravity = gravity;
            let moves = probe.as_ref().map(|p| &p.controls);
            immediate(g, now, b, self.swap, moves, |next, _| {
                offer(&mut stack, now, gravity, next);
            });
            let room = probe.and_then(|p| p.steps);
            for t in cuts(now, self.deadline) {
                let mut next_g = gravity;
                if t.ticks().is_multiple_of(50) {
                    crate::rules::finish_gravity_frame(&mut next_g, t.logic_frame_floor());
                }
                for soft in [true, false] {
                    b.load(g, now, soft);
                    if g.advance_motion(t, room) {
                        if t > end {
                            if probe.is_none() {
                                g.slam(None);
                            }
                            if self
                                .possible
                                .contains(&(b.held, output_key(&g.game.active(), g.spin)))
                            {
                                return true;
                            }
                        }
                    } else {
                        let child = Body::read(g, b.held);
                        offer(&mut stack, t, next_g, child);
                    }
                }
            }
        }
        false
    }

    fn until(&mut self, root: Node, end: Time, pass: Pass) -> Time {
        let earliest = match pass {
            Pass::Exact(_, first) => first,
            _ => end,
        };
        let sweep = earliest < end;
        let graph = match pass {
            Pass::Climb(s, _) | Pass::Sample(s) | Pass::Exact(s, _) => Some(s.graph),
            Pass::Unlock(graph) => Some(graph),
            Pass::Opening | Pass::Charged { .. } => None,
        };
        let charge = matches!(
            pass,
            Pass::Charged { .. } | Pass::Unlock(_) | Pass::Climb(..) | Pass::Sample(_)
        );
        let tune_square = matches!(pass, Pass::Sample(_))
            && root.body.pose.piece == crate::Piece::O
            && reverse::Graph::high_stack(self.initial);
        let mut target_count = self.possible.len();
        let mut pending_work = 0;
        let maps = [const { std::cell::OnceCell::new() }; 2];
        let start = self.initial.now;
        let last = ((end - start).ticks() / 5) as usize;
        // An overcharged launch may spend a spare beat finding a
        // new low. Earn kick immunity before that detour as well.
        let tight_launch = matches!(pass, Pass::Climb(_, paths)
            if paths[0].beats == last
                || self.initial.gravity < 10. && root.body.total < 31 && root.body.turns > 30)
            && root.body.phase() > 0.100002;
        let safe = usize::from(root.body.safe);
        if safe == 1
            && (2..=3).contains(&last)
            && let Pass::Sample(slice) = pass
        {
            slice.try_reset(self, last);
            if self.possible.len() != target_count {
                return end;
            }
        }
        let unlock_probe = charge && safe > 1 && safe == last;
        let mut held_only = unlock_probe && self.possible.iter().all(|&(held, _)| held);
        let swap = self
            .swap
            .filter(|_| !unlock_probe || self.possible.iter().any(|&(held, _)| held));
        let charge_at_launch = safe <= last && (sweep || root.body.turns > 30);
        // No tap can recreate an airborne Spin or a non-T Full Spin.
        let inherited = root.body.spin != Spin::None
            && self.possible.len() == 1
            && self
                .possible
                .contains(&(root.body.held, output_key(&root.body.pose, root.body.spin)))
            && (root.body.spin == Spin::Full && root.body.pose.piece != crate::Piece::T
                || !self.initial.is_grounded());
        let access = match pass {
            Pass::Exact(s, _) | Pass::Climb(s, _) | Pass::Sample(s)
                if last >= 2 && reverse::Graph::high_stack(self.initial) =>
            {
                Some((
                    s.phase_access(last),
                    (last <= 10 && matches!(pass, Pass::Exact(..))).then(|| s.timed_approach(last)),
                ))
            }
            _ => None,
        };
        // In a multi-cut sweep the agenda is ordered by the earliest
        // possible finish. The visit key still uses the actual clock.
        let ceiling = self.ceiling;
        let rank = |b: Body, here: usize, bound| match pass {
            _ if ceiling == Some(b.pose) => Some(here.max(bound)),
            _ if access.as_ref().is_some_and(|(allowed, timed)| {
                !allowed(b, here) || timed.as_ref().is_some_and(|test| !test(b, here))
            }) =>
            {
                None
            }
            _ if inherited && (b.pose != root.body.pose || b.spin != root.body.spin) => None,
            Pass::Opening | Pass::Unlock(_) => Some(here),
            Pass::Charged { held } => (b.held == held).then_some(here),
            Pass::Exact(s, _) if sweep => s.earliest(b, here, bound),
            Pass::Climb(s, _) | Pass::Sample(s) | Pass::Exact(s, _) => {
                s.allows(b, here, last).then_some(here)
            }
        };
        // Before the first successful fall, taps translate by whole rows
        // or restart at a known phase. In a constant, microcell-aligned
        // gravity window, or at 10G and above, that first step rounds all
        // heights near the same microcell to the same result. For |y| < 64
        // masking 24 bits spans at most 2^-23 rows. Keep the original y
        // on every node, including the representative used for replay.
        let mut height_mask = u64::MAX;
        if matches!(pass, Pass::Exact(..)) && root.body.regular() {
            let y = self.initial.falling_y * 1_000_000.;
            let g = self.initial.gravity;
            let step = g * 100_000.;
            let stable = (end - start).ticks() <= self.initial.clock().stable_ticks();
            if (y - y.round()).abs() < 0.25
                && (g >= 10. || stable && (step - step.round()).abs() <= 0.0001)
            {
                height_mask <<= 24;
            }
        }
        let natural_sample = matches!(pass, Pass::Sample(_))
            && last < safe
            && self.initial.timing.sdf != 41
            && !self.initial.is_20g(true);
        // Below .1, and at an integer, a later kick can still
        // advance the phase even after reaching maximum speed.
        let keep_kick = natural_sample && self.initial.falling_y.fract() < 0.1;
        let sdf = f64::from(self.initial.handling.sdf);
        let soft_step = |g: f64| (g / 10.).max(0.05) * sdf;
        // If the first live cut is unlock, the untouched soft landing
        // can still reach the pocket. Try it before extra turn pairs.
        let contact_trial = unlock_probe
            && self.contact_at_unlock
            && matches!(pass, Pass::Sample(s) if !s.need_hold);
        let drift_trial = self.pressure_window != 0
            && safe < last
            && matches!(pass, Pass::Sample(s) if !s.need_hold);
        let mixed = contact_trial && self.possible.len() > 1;
        let opening_cap = if mixed {
            // Other exits can need natural flight at the same cut.
            // Aim just short of the final whole row at full charge.
            // One fewer turn saves .05 rows on each remaining beat.
            let mut clock = self.initial.clock();
            let mut full = root.body.phase();
            for _ in 0..last {
                full += clock.gravity / 10. + 1.65;
                clock.advance(1);
            }
            Some(62 - (full.fract() * 20. / last as f64) as u8)
        } else if drift_trial {
            // A frame rise can turn a whole-row landing into an
            // overrun. Try the last boost that stays on this side.
            let mut clock = self.initial.clock();
            clock.advance((last - 1) as u16);
            let base = clock.gravity / 10.;
            Some(30 + (((base + 1.65).floor() - base) * 20.) as u8)
        } else if natural_sample
            && root.body.resets + 1 >= super::MAX_LOCK_RESETS
            && !root.body.timer_cold(last)
        {
            // Spend the first wait just above a new low so a second,
            // fully charged wait can still use the original lock timer.
            let rate = soft_step(self.initial.gravity);
            root.body.coast_cap(rate).or_else(|| {
                if last < 3
                    || root.body.total < 31
                    || root.body.turns >= 63
                    || super::free_fall_y(self.initial.falling_y, rate + 1.65)
                        <= height_origin(root.body.pose.piece) - f64::from(root.body.low)
                {
                    return None;
                }
                // Aim just across a row boundary on entry to the
                // final wait. An immune kick keeps the residue of
                // consecutive full charges.
                let exit = root.body.phase() + (rate + 1.65) * (last - 1) as f64;
                Some(63 - (exit.fract() * 20.).round() as u8)
            })
        } else if let Pass::Sample(slice) = pass
            && safe > 1
            && last > safe
            && f64::from(root.body.low)
                + (soft_step(self.initial.gravity) + 1.65) * f64::from(root.body.safe)
                < f64::from(root.body.pose.y)
            && !self.initial.is_20g(true)
        {
            // A partial charge above the record can enter a different
            // row at unlock, then take the full burst on the way in.
            let half = 30 + (63 - 30) / 2 + root.body.turns % 2;
            Some(slice.opening_limit().map_or(half, |cap| cap.min(half)))
        } else {
            None
        };
        let mut layers = Vec::with_capacity(last + 1);
        let mut queues = Vec::with_capacity(last + 1);
        let mut gravity = self.initial.gravity;
        for i in 0..=last {
            let t = Time::from_ticks(start.ticks() + 5 * i as u64);
            if i != 0 && t.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut gravity, t.logic_frame_floor());
            }
            let visits = if i == last {
                Visits::Terminal(Box::new(Projection::new()))
            } else {
                match pass {
                    Pass::Opening => Visits::Opening(vec![(u8::MAX, u8::MAX); PHASE_SLOTS * 2]),
                    Pass::Climb(s, paths) if gravity >= 10. => Visits::Brake {
                        graph: s.graph,
                        paths,
                        left: last - i,
                        fall: gravity / 10.,
                        after_wait: i > 0,
                        seen: vec![[(u8::MAX, u8::MAX); 20]; s.graph.len()],
                    },
                    Pass::Climb(s, paths) => Visits::Climb {
                        graph: s.graph,
                        paths,
                        left: last - i,
                        // A charge surplus can hit 63 before kick immunity.
                        // Keep a phase that reaches row two at full speed.
                        high: if i > 0 && root.body.turns > root.body.total + 32 {
                            (2. - reverse::flight(t.ticks(), gravity, 1)(63)).max(0.100002)
                        } else if tight_launch {
                            0.100002
                        } else {
                            1.
                        },
                        seen: vec![[0; 5]; s.graph.len()],
                    },
                    Pass::Charged { .. } | Pass::Unlock(_) => Visits::Charged(vec![0; POSE_SLOTS]),
                    // With one wait before hard drop the cheapest raw
                    // probe needs only one ordinary and one full launch.
                    Pass::Sample(_) if last == 1 && safe == 1 && !root.body.regular() => {
                        Visits::Charged(vec![0; POSE_SLOTS])
                    }
                    // If the last wait can only lock naturally, the
                    // same pressure dominance works in both passes.
                    Pass::Sample(s) if i + 1 < last || safe <= last => Visits::Sample {
                        seen: Rows::default(),
                        cut: if reverse::Graph::high_stack(self.initial) {
                            SampleCut::High {
                                graph: s.graph,
                                low: root.body.low,
                                best: vec![[(false, i8::MIN); 32]; s.graph.len()],
                            }
                        } else if safe <= 1 {
                            SampleCut::Open
                        } else if unlock_probe {
                            SampleCut::Unlock {
                                contact: contact_trial,
                            }
                        } else if safe > last {
                            // Split the boosted rates at the next whole
                            // probe. A faster arrival can miss an aperture.
                            let base = if self.initial.timing.sdf == 41 {
                                40.
                            } else {
                                soft_step(gravity)
                            };
                            let split = 30 + ((1. - base.fract()) * 20.).round() as u8;
                            SampleCut::Natural {
                                left: last - i,
                                split,
                            }
                        } else {
                            SampleCut::AfterUnlock
                        },
                        opening_cap: if i == 0 { opening_cap } else { None },
                    },
                    Pass::Exact(s, _) | Pass::Sample(s) => Visits::Exact {
                        seen: Rows::default(),
                        min_resets: Rows::default(),
                        height_mask,
                        remaining: last - i,
                        batch: !sweep
                            && matches!(pass, Pass::Exact(..))
                            && (i + 1 < last || safe <= last),
                        instant: self.initial.handling.instant(gravity, true),
                        sample_raw: matches!(pass, Pass::Sample(_)),
                        graph: s.graph,
                        last_wait: (i + 1 == last && root.body.safe > 1)
                            .then(|| vec![smallvec::SmallVec::new(); s.graph.len()]),
                    },
                }
            };
            layers.push((t, gravity, visits, 0u8));
            queues.push(VecDeque::new());
        }
        // A spare beat between two airborne gates can carry the
        // fraction through a kick back into the first shaft. When a
        // .1 kick would overshoot the second gate, aim for the first
        // microcell from a same-cut slam before the first departure.
        let loop_room = if let Pass::Climb(_, paths) = pass
            && last == 3
            && paths[0].beats == 2
            && root.body.phase() >= Body::DOUBLE_PROBE
        {
            let travel = |i: usize| reverse::flight(layers[i].0.ticks(), layers[i].1, 1)(30);
            // Either the fresh kick is too high or it carries the
            // two-beat residue across a whole row into the next gap.
            let residue = (travel(0) + travel(1)).fract();
            let room = 2. - residue - travel(2);
            let carry = residue + 0.1 >= 1.;
            (travel(0) >= 1. && travel(2) < 2. && room <= 0.1 && (room > 0. || carry))
                .then_some(if carry { room + 1. } else { room })
        } else {
            None
        };
        let aperture = match pass {
            Pass::Climb(s, paths) if last == 2 => {
                reverse::Climb::aperture(s, paths, layers[1].0, layers[1].1)
            }
            _ => None,
        };
        let mut cursor = if sweep {
            ((earliest - start).ticks() / 5) as usize
        } else {
            0
        };
        // With kick resets spent, the boundary frontier already has
        // every partial charge on the first beat. Sample those phases
        // at unlock and when any overrun would spend the inherited timer.
        let sample_launch = matches!(pass, Pass::Sample(..))
            && safe > 1
            && safe <= last
            && root.body.total > 30
            && (unlock_probe || expiring(root.body.resets, self.initial.locking));
        let mut arrivals = 0..0;
        // Hold erases the original pose and counters. One-beat idle
        // waits give the least safety left at every swap time. At
        // unlock, swapping and hard dropping can share the last cut.
        let mut idle = !sweep && matches!(pass, Pass::Sample(s) | Pass::Exact(s, _) if s.need_hold);
        if idle {
            let mark = self.links.len();
            let last_swap = last - usize::from(last < safe);
            let mut node = root;
            let g = &mut self.scratch;
            node.body.load(g, start, false);
            for i in 1..=last_swap {
                g.gravity = layers[i - 1].1;
                let at = layers[i].0;
                if g.advance_motion(at, None) {
                    // A different approach could survive until Hold.
                    self.links.truncate(mark);
                    for q in &mut queues[1..i] {
                        q.clear();
                    }
                    idle = false;
                    break;
                }
                self.links
                    .push(Link::new(node.link, at, Action::Wait { soft: false }));
                node = Node {
                    body: Body::read(g, false),
                    link: self.links.len() - 1,
                };
                queues[i].push_back((node, 0));
            }
            if idle {
                cursor = last_swap;
            }
        }
        if idle {
            queues[0].push_back((root, 0));
        } else if !self.frontier.is_empty() && (matches!(pass, Pass::Exact(..)) || sample_launch) {
            // A prefix always retains at least one safety step.
            arrivals.end = self.frontier.partition_point(|(_, via)| {
                via.at < end && (!sample_launch || (via.at - start).ticks() <= 5)
            });
        } else {
            queues[cursor].push_back((root, 0));
            let _ = layers[0].2.admit_ranked(root.body, &mut 0, || Some(cursor));
        }
        let mut forced = None;
        let gate = std::cell::OnceCell::new();
        // Through unlock a forced soft drop can be useless even with
        // spare time. Price one frame of pressure before opening all
        // charge lanes; on a later witness try the natural flight first.
        let capped_drop = safe > 1
            && safe <= last
            && self.initial.timing.sdf == 41
            && !self.initial.is_20g(true)
            && root.body.resets + 1 >= super::MAX_LOCK_RESETS
            && root.body.turns > 30;
        let depth = last.min(if capped_drop { 10 } else { 3 });
        let drift = drift_trial.then(|| self.clear_row());
        let approach = crate::movegen::timed::Clock {
            now: layers[last - depth].0,
            gravity: layers[last - depth].1,
        };
        let preflight = self.links.len() + graph.map_or(0, reverse::Graph::len);
        // A batch can carry every launch speed to the next column.
        // Keep each flight separately, as on the first wait.
        let mut flights = vec![[FreeFlight::default(); 34]; last.min(10)];
        let mut refined: Option<reverse::Slice<'_>> = None;
        let shift_waits = safe > 1
            && !sweep
            && gravity < 20.
            && matches!(pass, Pass::Sample(_) | Pass::Exact(..));
        while cursor <= last {
            // A fixed cut may process one seed at a time. Let the short
            // launch reserve its other charges before enqueuing them.
            if !arrivals.is_empty()
                && (sweep || sample_launch || cursor == 0 && queues[0].is_empty())
            {
                for i in arrivals.by_ref() {
                    let (body, via) = self.frontier[i];
                    let here = ((via.at - start).ticks() / 5) as usize;
                    if let Some(bucket) = rank(body, here, cursor)
                        && layers[here]
                            .2
                            .insert(body, via, 0, &mut self.links, &mut queues, || Some(bucket))
                        && !sweep
                    {
                        cursor = cursor.max(here);
                        if !sample_launch {
                            break;
                        }
                    }
                }
            }
            // A single uncut wait can span several earlier input times.
            // Commit it only once every cheaper bucket is exhausted.
            if let Some((at, p, spin, held, link)) = forced
                && at <= layers[cursor].0
            {
                self.record(p, spin, held, link, false);
                return at;
            }
            // Witness passes prefer short tap sequences, even when they
            // use the exact pressure table for the last wait.
            let node = if matches!(
                pass,
                Pass::Opening | Pass::Climb(..) | Pass::Sample(_) | Pass::Unlock(_)
            ) {
                queues[cursor].pop_front()
            } else {
                queues[cursor].pop_back()
            };
            let Some((mut node, mut lanes)) = node else {
                if sweep {
                    cursor += 1;
                    // Within the same finish bound try the shortest suffix
                    // first. All lower buckets have already been exhausted.
                    if charge_at_launch && let Some(bucket) = queues.get_mut(cursor) {
                        bucket
                            .make_contiguous()
                            .sort_unstable_by_key(|(n, _)| self.links[n.link].at);
                    }
                } else if cursor > 0 {
                    cursor -= 1;
                } else {
                    break;
                }
                continue;
            };
            let here = if sweep {
                ((self.links[node.link].at - start).ticks() / 5) as usize
            } else {
                cursor
            };
            // This probe only waits one beat at a time. An unheld path
            // that offered Hold at the horizon already offered it at
            // every earlier cut, each with the same safety countdown
            // as any other path to that cut.
            if unlock_probe && !node.body.held && layers[last].3 != 0 {
                if self.possible.len() != target_count {
                    target_count = self.possible.len();
                    held_only = self.possible.iter().all(|&(held, _)| held);
                }
                if held_only {
                    continue;
                }
            }
            let (now, gravity, visits, swaps) = &mut layers[here];
            let now = *now;
            self.scratch.gravity = *gravity;
            let probe = if graph.is_some() {
                self.probe(node.body, graph)
            } else {
                let board = self.initial.game.board();
                let pose = node.body.pose;
                let map = maps[node.body.held as usize]
                    .get_or_init(|| CollisionMap::new(board, pose.piece));
                Some(Probe::clear(reverse::Controls::new(
                    board, map, pose, pose.y,
                )))
            };
            let room = probe.as_ref().map(Probe::drop_rows);
            let last_wait = here + 1 == last && node.body.safe > 1;
            if (2..=depth).contains(&(last - here))
                && !sweep
                && self.links.len() > preflight
                && ceiling != Some(node.body.pose)
                && let Pass::Exact(s, _) = pass
            {
                let allowed =
                    gate.get_or_init(|| s.approach_masks(approach, depth))(node.body, last - here);
                if lanes == 0 || node.body.by_total() {
                    if allowed & (1 << node.body.turns) == 0 {
                        continue;
                    }
                } else {
                    lanes &= allowed;
                    if lanes == 0 {
                        continue;
                    }
                }
            }
            if now >= earliest && node.body.safe == 0 {
                self.drop(now, node, room);
                if self.possible.is_empty() || sweep && self.possible.len() != target_count {
                    return now;
                }
            } else if self.possible.len() != target_count {
                match pass {
                    Pass::Exact(s, _) if !last_wait && ceiling.is_none() => {
                        // Batch terminal hits while the old labels
                        // still pay. Only rebuild in the short safety
                        // window; a later cut returns to the scheduler.
                        pending_work += 1;
                        if pending_work >= self.possible.len() {
                            if last >= safe {
                                return end;
                            }
                            let mut remaining =
                                s.graph.slice(self.initial, &self.possible, end, end);
                            remaining.through(last);
                            refined = Some(remaining);
                            target_count = self.possible.len();
                            pending_work = 0;
                        }
                    }
                    Pass::Climb(..) => return end,
                    Pass::Sample(_) if root.body.safe <= 1 && self.possible.len() == 1 => {
                        return end;
                    }
                    _ => {}
                }
            }
            if refined
                .as_ref()
                .is_some_and(|s| !s.allows(node.body, here, last))
            {
                continue;
            }
            let rank = |b, here, bound| match &refined {
                Some(s) => s.allows(b, here, last).then_some(here),
                None => rank(b, here, bound),
            };
            // Hold replaces the pose, phase and all piece counters. If
            // every useful exit here requires Hold, earlier taps at this
            // same timestamp cannot change the replacement.
            let must_hold = !node.body.held
                && match pass {
                    Pass::Opening | Pass::Climb(..) | Pass::Unlock(_) => false,
                    Pass::Charged { held } => held,
                    Pass::Sample(s) | Pass::Exact(s, _) => idle || s.hold_only[last - here],
                };
            let steps = probe.and_then(|p| p.steps);
            let moves = probe.as_ref().map(|p| &p.controls);
            // After the last reset a reversible pair that preserves Spin
            // can add two turns without changing the height or delay.
            // Until kick immunity, both turns must be in place.
            let b = node.body;
            if lanes == 0
                && !must_hold
                && b.resets == super::MAX_LOCK_RESETS
                && let Visits::Exact {
                    batch: true,
                    seen,
                    graph,
                    height_mask,
                    remaining,
                    ..
                } = visits
                && (b.lane() + 2 <= b.last_lane() || b.total == 31 && b.turns == 62)
                && let Some(c) = moves
                && graph.index_of(b).is_some()
                && let Some([out, back]) = graph.round_trip(b, c, b.total == 31)
                && back.spin == b.spin
            {
                let mut key = b.key();
                if b.locking != 0 && b.timer_cold(*remaining) {
                    key.locking = 0;
                }
                let (key, first) = key.arrival(*height_mask, b.resets);
                let slot = seen.entry(key).or_default();
                let pairs = 0x5555_5555_5555_5555u64 << first;
                // Saturation at 63 makes the final lane reachable from
                // either parity. Before that, keep just whole pairs.
                let reachable = if b.total == 31 {
                    pairs | (1 << 63)
                } else {
                    pairs & (u64::MAX >> (63 - b.last_lane()))
                };
                let new = reachable & !*slot;
                if new != 0 {
                    *slot |= new;
                    lanes = new | (1 << first);
                    let pair = [
                        rotation_key(b.pose.rot, out.state.rot),
                        rotation_key(out.state.rot, b.pose.rot),
                    ];
                    self.links
                        .push(Link::new(node.link, now, Action::Charge(pair, 0)));
                    node.link = self.links.len() - 1;
                }
            }
            if lanes != 0
                && !b.by_total()
                && let Pass::Exact(s, _) = pass
                && let Some(i) = s.graph.vertex_of(b)
            {
                let filter = refined.as_ref().unwrap_or(s);
                let Some(cap) = filter.limit(i, last - here) else {
                    continue;
                };
                lanes &= u64::MAX >> (63 - cap);
                if here + 1 == last {
                    lanes &= filter.last_mask(i, b);
                }
                if lanes == 0 {
                    continue;
                }
            }
            // A tight climb follows the shortest tap chain to the
            // next fall. Leave detours open when it needs a new low.
            let guide = |b| match pass {
                Pass::Climb(s, paths) if here < last => s.air_guide(paths, b, here, last),
                _ => None,
            };
            let climb = guide(node.body);
            let bank = loop_room.filter(|_| here == 0);
            let tight = climb.filter(|p| p.beats == last - here || bank.is_some());
            // An overcharged start can regain the shaft after a new
            // low. Try the same ascent, still allowing a wait en route.
            let recharge = aperture.is_some() && here == 0 && root.body.turns > 30;
            let rising = recharge && b.low < root.body.low && b.phase() <= 0.100002;
            let guided = tight.or_else(|| climb.filter(|_| rising));
            let direct = guided.filter(|path| {
                // A lowered kick can leave the guide immediately. A
                // blocked slam can force a detour before charging.
                let detour = if b.total <= 30 {
                    f64::from_bits(b.y).fract() == 0.
                } else {
                    b.turns <= 30 && (!b.regular() || *gravity < 10. && b.phase() < 0.0000015)
                };
                path.fits(b) && !detour && (bank.is_none() || b.regular())
            });
            let mut push = |body: Body, action| {
                if let Some(path) = direct
                    && !matches!(action, Action::Charge(..))
                    && guide(body).is_none_or(|next| !path.advances(next, body.turns))
                {
                    return;
                }
                if must_hold && !body.held {
                    return;
                }
                // A same-cut slam to a record low drops the boost but
                // keeps the number of turns available for kick resets.
                let via = Link::new(node.link, now, action);
                let mut emit = |next, extra| {
                    visits.insert(
                        next,
                        Link { extra, ..via },
                        0,
                        &mut self.links,
                        &mut queues,
                        || rank(next, here, cursor),
                    );
                };
                if lanes != 0 && b.total < 31 && body.resets == 0 && body.held == b.held {
                    for lane in set_lanes(lanes) {
                        let extra = lane - b.lane();
                        emit(
                            Body {
                                total: body.total + extra,
                                ..body
                            },
                            extra,
                        );
                    }
                    return;
                }
                let mut speeds = if lanes == 0 || body.resets != super::MAX_LOCK_RESETS {
                    0
                } else if b.total < 31 && body.total != b.total {
                    // The turn hitting the next cap is still a tap
                    // in the old phase. Split off its successor.
                    let end = b.last_lane();
                    if lanes & (1 << end) != 0 {
                        let extra = end - b.lane();
                        emit(
                            Body {
                                total: body.total + extra,
                                turns: (body.turns + extra).min(63),
                                ..body
                            },
                            extra,
                        );
                    }
                    let rest = (lanes & ((1 << end) - 1)) << 1;
                    if rest == 0 {
                        return;
                    }
                    rest
                } else if body.turns != b.turns {
                    (lanes << 1) | (lanes & (1 << 63))
                } else {
                    lanes
                };
                let mut test = body;
                if speeds != 0
                    && !b.by_total()
                    && here + 1 == last
                    && let Pass::Exact(s, _) = pass
                    && let Some(i) = s.graph.vertex_of(body)
                {
                    speeds &= s.last_mask(i, body);
                    if speeds == 0 {
                        return;
                    }
                    test.turns = speeds.trailing_zeros() as u8;
                    if body.total < 31 {
                        test.total += test.turns - body.turns;
                    }
                }
                if visits.insert(body, via, speeds, &mut self.links, &mut queues, || {
                    rank(test, here, cursor)
                }) && (direct.is_some() && !matches!(action, Action::Charge(..))
                    || tight.is_some_and(|path| !path.fits(b) && path.fits(body))
                        && body.total == 31
                    || recharge
                        && body.phase() <= 0.100002
                        && (body.low < b.low || b.phase() > 0.100002))
                {
                    // Follow the tap chain to the opening before trying
                    // every charging site along it. A slam that clears
                    // excess speed can join the same chain immediately.
                    queues[here].rotate_right(1);
                }
            };
            // Try full speed early in a sweep or an already accelerated
            // flight. On the last natural-lock cut this arrival can also
            // subsume many shorter turn sequences.
            let burst = matches!(pass, Pass::Exact(..))
                && (last_wait || charge_at_launch && here == 0 && node.body.regular());
            // Soft drop may skip an airborne exit before natural lock.
            // Also try a half charge and the natural rate in that shaft.
            let shaft = natural_sample
                && here + 2 == last
                && room.is_some_and(|r| r >= 3 && f64::from(r) <= soft_step(*gravity));
            let turns = if !(charge || burst)
                || lanes != 0
                || must_hold
                || here == last
                || ceiling == Some(b.pose)
            {
                None
            } else if let Some(path) = climb {
                path.charge(b, now, *gravity, last - here, tight_launch || here > 0)
            } else if b.turns == 63
                || contact_trial && b.low == root.body.low && (here > 0 || !mixed)
            {
                None
            } else {
                let partial = if let Pass::Sample(s) = pass
                    && safe > 1
                    && let Some(cap @ 31..=62) = s.turn_limit(b, last - here)
                {
                    Some(cap)
                } else if tune_square && b.turns <= 30 && *gravity < 20. {
                    // O can add single turns up to the next boundary.
                    let phase = f64::from_bits(b.y).fract() + *gravity / 10.;
                    Some(30 + (((phase + 1.65).floor() - phase) * 20.) as u8)
                } else if here == 0 {
                    opening_cap
                } else {
                    shaft.then_some(30 + (63 - 30) / 2)
                };
                Some(
                    if let Some(speed) = partial
                        && b.turns + 2 <= speed
                    {
                        (speed - b.turns) & !1
                    } else {
                        (63 - b.turns)
                            .max(if keep_kick { 0 } else { 31 - b.total })
                            .max(super::MAX_LOCK_RESETS - b.resets)
                            .next_multiple_of(2)
                    },
                )
            };
            let cycle = turns.and_then(|turns| {
                let g = &mut self.scratch;
                b.load(g, now, false);
                // At an integer height the kick row can change within
                // the pair. Only the in-place test is then repeatable.
                let kick =
                    charge && super::kick_row(b.pose, g.falling_y, g.total_rotations) == b.pose.y;
                let pair = match (moves, graph) {
                    (Some(c), Some(graph)) if graph.index_of(b).is_some() => {
                        graph.round_trip(b, c, kick).map(|[out, back]| {
                            g.turn_motion(out);
                            g.turn_motion(back);
                            [
                                rotation_key(b.pose.rot, out.state.rot),
                                rotation_key(out.state.rot, b.pose.rot),
                            ]
                        })
                    }
                    _ => crate::movegen::timed::charge_pair(
                        |p| g.game.board().collides_active(p),
                        b.pose,
                        kick,
                    )
                    .map(|(rot, pair)| {
                        g.rotate_to(rot, None);
                        g.rotate_to(b.pose.rot, None);
                        pair
                    }),
                }?;
                // The first pair fixes phase, Spin and delay.
                g.count_turns(turns - 2);
                Some((Body::read(g, b.held), Action::Charge(pair, turns)))
            });
            // The full-speed probe can do its taps after charging here.
            // The exact pass still explores all intermediate counts.
            if cycle.is_none() || !matches!(pass, Pass::Charged { .. }) {
                // Hold preserves only the safety countdown. Both swap
                // edges at this clock and countdown have already been
                // offered by the first unheld node, at no later rank.
                let swap = if !node.body.held && *swaps & (1 << node.body.safe) == 0 {
                    *swaps |= 1 << node.body.safe;
                    swap
                } else {
                    None
                };
                immediate(&mut self.scratch, now, node.body, swap, moves, &mut push);
            }
            if must_hold || here == last {
                continue;
            }
            if let Some((charged, action)) = cycle {
                push(charged, action);
            }
            if tight.is_some_and(|p| p.taps != 0) || bank.is_some_and(|room| b.phase() >= room) {
                continue;
            }
            // With the reset budget spent, support forces this very
            // lock. At mandatory gravity also skip idle waits in the
            // climb probe: try approaching that support with a fall.
            if steps == Some(0) && node.body.safe == 0 && node.body.resets == super::MAX_LOCK_RESETS
                || climb.is_some() && *gravity >= 20. && room == Some(0)
            {
                continue;
            }
            if matches!(pass, Pass::Charged { .. }) && node.body.turns < 63 {
                continue;
            }
            // Probe at full speed when the first hard drop needs every
            // cut, or when a row crossing would reset both counters.
            // The exact pass retains both rates and every interval.
            // A long charged interval can use the old timer after a
            // new low. Cutting it short would lose that acceleration.
            let fresh = node.body.safe > 1
                && node.body.low == node.body.pose.y
                && room.is_some_and(|r| r > 0)
                && (node.body.turns <= 30
                    || f64::from_bits(node.body.locking) <= super::LOCK_DELAY_FRAMES - 1.);
            let drifting = b.held == root.body.held
                && b.low == root.body.low
                && drift.is_some_and(|top| b.pose.y > top);
            let (until, drops): (_, &[bool]) = if contact_trial && here == 0 && !mixed {
                (now + crate::Duration::from_subframes(1), &[true])
            } else if drifting {
                (now + crate::Duration::from_subframes(1), &[false])
            } else if climb.is_some() {
                // Try the airborne phase before falling to support.
                (now + crate::Duration::from_subframes(1), &[false, true])
            } else if matches!(pass, Pass::Charged { .. })
                || unlock_probe
                || matches!(pass, Pass::Sample(_)) && root.body.safe > 1 && fresh
            {
                // An instant shift or an infinite soft drop can close
                // the shaft. Also sample an airborne approach there.
                let choices: &[bool] = if self.initial.timing.sdf == 41
                    || shaft
                    || self.scratch.is_20g(true)
                    || usize::from(root.body.safe) == last
                {
                    &[true, false]
                } else {
                    &[true]
                };
                (now + crate::Duration::from_subframes(1), choices)
            } else {
                (end, &[false, true])
            };
            // With spent resets and no Spin, a plain shift preserves every
            // counter. Move one column toward the center before waiting,
            // then shift back if the flight clears that column and sets
            // no record. Leave room for a double first probe.
            let center = b.pose.piece.spawn().x;
            let adjacent = if shift_waits
                && b.pose.x != center
                && b.spin == Spin::None
                && b.resets == super::MAX_LOCK_RESETS
                && let Some(c) = moves
                && let Some(bottom) = c.sides[usize::from(b.pose.x < center)]
                && b.pose.y > bottom + 1
            {
                // If even the support clears the neighboring ray without
                // a new low, only a lock here can distinguish this wait.
                // A blocked whole probe can instead leave a raw arrival.
                let rest = b.pose.offset(0, -(c.clearance as i8));
                if steps.is_some()
                    && rest.y >= bottom.max(b.low)
                    && !self.possible.contains(&(b.held, output_key(&rest, b.spin)))
                {
                    continue;
                }
                Some(bottom)
            } else {
                None
            };
            for t in cuts(now, until) {
                let next = ((t - start).ticks() / 5) as usize;
                // An uncut wait spends just one safety step. If it ends
                // at the horizon with hard drop still closed, only a
                // natural lock can score. Both rates share the support.
                let natural_only = next == last && node.body.safe > 1;
                if natural_only && let Some(rows) = room {
                    let rest = node.body.pose.offset(0, -(rows as i8));
                    let spin = if rows == 0 {
                        node.body.spin
                    } else {
                        Spin::None
                    };
                    let key = (node.body.held, output_key(&rest, spin));
                    if !self.possible.contains(&key) {
                        break;
                    }
                }
                let speeds_at = &mut flights[next - here - 1];
                // On a lifetime row all lanes already fly at full speed.
                let speeds = if lanes == 0 || b.by_total() {
                    1 << b.turns
                } else {
                    lanes
                };
                for &soft in drops {
                    for turns in set_lanes(speeds) {
                        let flight = &mut speeds_at[usize::from(turns.saturating_sub(30))];
                        let extra = (turns - b.turns).next_multiple_of(2);
                        let via = Link {
                            extra,
                            parent: node.link,
                            at: t,
                            action: Action::Wait { soft },
                        };
                        let g = &mut self.scratch;
                        let total = (b.total + extra).min(31);
                        let Some(child) =
                            flight.advance(g, Body { turns, total, ..b }, steps, now, t, soft)
                        else {
                            // In a known clear column natural locking reaches
                            // the same support as a hard drop. A row crossing
                            // can still erase Spin, producing a distinct exit.
                            if room.is_some() {
                                if node.body.safe == 0 && g.spin == node.body.spin {
                                    break;
                                }
                            } else {
                                g.slam(None);
                            }
                            let p = g.game.active();
                            let s = g.spin;
                            let key = (node.body.held, output_key(&p, s));
                            if self.possible.contains(&key) {
                                self.links.push(via);
                                let link = self.links.len() - 1;
                                if sweep {
                                    if forced.is_none_or(|(at, ..)| t < at) {
                                        forced = Some((t, p, s, node.body.held, link));
                                    }
                                } else {
                                    self.record(p, s, node.body.held, link, false);
                                    if self.possible.is_empty() {
                                        return t;
                                    }
                                }
                            }
                            // Every faster charge meets the same blocked
                            // probe, after the same successful whole steps.
                            break;
                        };
                        // Unlike same-time taps, many waits leave the search
                        // cone. Reject them before probing the next table.
                        if child.resets == super::MAX_LOCK_RESETS
                            && adjacent.is_some_and(|bottom| child.pose.y > bottom)
                        {
                            continue;
                        }
                        if next == 1 && aperture.as_ref().is_some_and(|fits| !fits(child)) {
                            continue;
                        }
                        if !natural_only && let Some(bucket) = rank(child, next, cursor) {
                            let totals = if b.by_total() { lanes } else { 0 };
                            let visits = &mut layers[next].2;
                            if totals != 0
                                && (child.resets == 0
                                    || !matches!(visits, Visits::Exact { batch: true, .. }))
                            {
                                for total in set_lanes(totals) {
                                    let via = Link {
                                        extra: total - b.total,
                                        ..via
                                    };
                                    if visits.insert(
                                        Body { total, ..child },
                                        via,
                                        0,
                                        &mut self.links,
                                        &mut queues,
                                        || Some(bucket),
                                    ) {
                                        cursor = next;
                                    }
                                }
                            } else if visits.insert(
                                child,
                                via,
                                totals,
                                &mut self.links,
                                &mut queues,
                                || Some(bucket),
                            ) && !sweep
                            {
                                cursor = next;
                            }
                        }
                    }
                }
            }
        }
        end
    }

    fn drop(&mut self, now: Time, node: Node, room: Option<u8>) {
        let pose = if let Some(rows) = room {
            node.body.pose.offset(0, -(rows as i8))
        } else {
            let g = &mut self.scratch;
            node.body.load(g, now, false);
            g.slam(None);
            g.game.active()
        };
        self.record(pose, node.body.spin, node.body.held, node.link, true);
    }

    fn instant(
        &mut self,
        root: Node,
        graph: Option<&reverse::Graph>,
        launches: Option<(&mut Pending, &[u8])>,
    ) {
        if root.body.safe != 0 {
            return;
        }
        let mark = self.links.len();
        let now = self.links[root.link].at;
        let size = launches.as_ref().map_or(0, |(_, rows)| rows.len());
        let mut closure = TapClosure {
            graph,
            seen: Projection::new(),
            low: if launches.is_some() {
                root.body.low
            } else {
                i8::MIN
            },
            released: NodeSet::new(),
            raw: vec![(0, 0); size],
        };
        // With the lock budget spent, the last charge short of a full
        // row may need the .1 kick rather than a rounded whole drop.
        if launches.is_some()
            && root.body.total < 31
            && root.body.resets == super::MAX_LOCK_RESETS
            && reverse::minimum_probe(self.initial.gravity, root.body.turns) < 1.
        {
            closure.seen.near = Some(NodeSet::new());
        }
        closure.insert(root.body);
        self.links.reserve(size);
        let mut starts = Vec::with_capacity(size);
        starts.push(root);
        self.close_drops(now, &mut closure, &mut starts, false);
        if let (Some(graph), Some((pending, rows))) = (graph, launches) {
            // Keep the real tap links for the next flight. Only a lock
            // on its first priced beat can settle a future target here.
            let mut clock = self.initial.clock();
            let last = pending.keys().next_back().copied().unwrap_or(0);
            let mut arrivals = Vec::new();
            for beat in 1..=last {
                if let Some(keys) = pending.get(&beat) {
                    self.possible
                        .extend(keys.iter().copied().filter(|k| !self.locks.contains_key(k)));
                }
                if beat == last && self.possible.is_empty() {
                    break;
                }
                let now = clock.now;
                let step = reverse::flight(now.ticks(), clock.gravity, 1);
                clock.advance(1);
                let end = clock.now;
                let mut flight = FreeFlight::default();
                arrivals.clear();
                for &Node { body: b, link } in &starts {
                    let mut row = rows[graph.index_of(b).unwrap()];
                    // A new low can reopen a one-row exit that was too
                    // narrow on this vertex's first priced approach.
                    if row == 0 && beat > 1 && b.low < root.body.low && b.turns < root.body.turns {
                        row = 1;
                    }
                    // Try nonintegral departures first. At the ceiling,
                    // an integral kick test can select a different row
                    // in the client. Exact still considers every launch.
                    if row == 0 || f64::from_bits(b.y).fract() == 0. {
                        continue;
                    }
                    let probe = self.probe(b, Some(graph));
                    let steps = probe.and_then(|p| p.steps);
                    let mut reached = false;
                    for soft in [false, true] {
                        if let Some(body) =
                            flight.advance(&mut self.scratch, b, steps, now, end, soft)
                            && closure.insert(body)
                        {
                            reached |= b.pose.y - body.pose.y == row as i8;
                            arrivals.push(Node {
                                body,
                                link: self.links.len(),
                            });
                            self.links.push(Link::new(link, end, Action::Wait { soft }));
                        }
                    }
                    // An uncharged flight can reach a new pose but miss
                    // the opening. Try the fastest pair that stops there.
                    if reached || b.turns == 63 {
                        continue;
                    }
                    // Nonintegral departures use the graph's kick row,
                    // even if the first whole probe would cross two rows.
                    let Some(c) = probe.as_ref().map(|p| &p.controls) else {
                        continue;
                    };
                    let Some([out, back]) = graph.round_trip(b, c, b.total == 31) else {
                        continue;
                    };
                    let mut speed = (31..=63)
                        .rev()
                        .find(|&t| {
                            if c.clearance == row {
                                step(t) <= f64::from(row)
                            } else {
                                step(t) + b.phase() < f64::from(row + 1)
                            }
                        })
                        .unwrap_or(30);
                    // The last fraction can round up and nudge into
                    // the next row. One fewer turn more than pays for it.
                    let y = f64::from_bits(b.y);
                    if speed > 30
                        && c.clearance != row
                        && super::free_fall_y(y, step(speed)) > y.ceil() + f64::from(row)
                    {
                        speed -= 1;
                    }
                    let turns = if speed == 63 {
                        (63 - b.turns).next_multiple_of(2)
                    } else {
                        speed.saturating_sub(b.turns) & !1
                    };
                    if turns == 0 {
                        continue;
                    }
                    let g = &mut self.scratch;
                    b.load(g, now, false);
                    g.turn_motion(out);
                    g.turn_motion(back);
                    g.count_turns(turns - 2);
                    if let Some(body) =
                        flight.advance(g, Body::read(g, b.held), steps, now, end, false)
                        && closure.insert(body)
                    {
                        let pair = [
                            rotation_key(b.pose.rot, out.state.rot),
                            rotation_key(out.state.rot, b.pose.rot),
                        ];
                        self.links
                            .push(Link::new(link, now, Action::Charge(pair, turns)));
                        arrivals.push(Node {
                            body,
                            link: self.links.len(),
                        });
                        self.links.push(Link::new(
                            self.links.len() - 1,
                            end,
                            Action::Wait { soft: false },
                        ));
                    }
                }
                if arrivals.is_empty() {
                    self.possible.clear();
                    break;
                }
                self.scratch.gravity = clock.gravity;
                self.close_drops(end, &mut closure, &mut arrivals, beat == last);
                self.possible.clear();
                std::mem::swap(&mut starts, &mut arrivals);
            }
            self.scratch.gravity = self.initial.gravity;
            pending.retain(|_, keys| {
                keys.retain(|k| !self.locks.contains_key(k));
                !keys.is_empty()
            });
        }
        self.links.truncate(mark);
    }

    // Counters can be merged for a hard drop at this cut. Each
    // representative retains a real path for the next launch attempt.
    fn close_drops(
        &mut self,
        now: Time,
        closure: &mut TapClosure<'_>,
        queue: &mut Vec<Node>,
        last: bool,
    ) {
        let mut dropped = NodeSet::new();
        // Hold replaces this piece and its counters. Try both rates
        // once, from the first unheld prefix at this cut.
        let mut swap = self.swap;
        let opening = now == self.initial.now;
        let mut i = 0;
        while i < queue.len() {
            let node = queue[i];
            i += 1;
            let b = node.body;
            let probe = self.probe(b, closure.graph);
            let room = probe.as_ref().map(Probe::drop_rows);
            let hold = if b.held { None } else { swap.take() };
            // A plain shift must be available before its optional slam.
            // Retain the full transitions for split phases and raw turns
            // that can still create a second, charged successor.
            if let Some(p) = &probe
                && hold.is_none()
                && !self.scratch.is_20g(false)
                && closure.single_band(b.low)
                && (b.total == 31 || b.regular())
            {
                closure.projected_taps(&mut self.scratch, now, b, &p.controls, |body, action| {
                    queue.push(Node {
                        body,
                        link: self.links.len(),
                    });
                    self.links.push(Link::new(node.link, now, action));
                });
            } else {
                immediate(
                    &mut self.scratch,
                    now,
                    b,
                    hold,
                    probe.as_ref().map(|p| &p.controls),
                    |body, action| {
                        let link = self.links.len();
                        let via = Link::new(node.link, now, action);
                        if closure.insert(body) {
                            queue.push(Node { body, link });
                            self.links.push(via);
                        }
                        // A turn still on the raw height before immunity
                        // must have passed its in-place test. The inverse
                        // and the same turn restore both pose and Spin,
                        // unless the source itself was on the ceiling.
                        if body.total > b.total
                            && body.total < 31
                            && !body.regular()
                            && self.ceiling != Some(b.pose)
                        {
                            let extra = (31 - body.total).next_multiple_of(2);
                            let charged = Body {
                                turns: (body.turns + extra).min(63),
                                resets: (body.resets + extra).min(super::MAX_LOCK_RESETS),
                                total: 31,
                                ..body
                            };
                            if closure.insert(charged) {
                                if link == self.links.len() {
                                    self.links.push(via);
                                }
                                let pair = [
                                    rotation_key(body.pose.rot, b.pose.rot),
                                    rotation_key(b.pose.rot, body.pose.rot),
                                ];
                                queue.push(Node {
                                    body: charged,
                                    link: self.links.len(),
                                });
                                self.links
                                    .push(Link::new(link, now, Action::Charge(pair, extra)));
                            }
                        }
                    },
                );
            }
            if !opening && self.possible.is_empty() {
                continue;
            }
            // Several heights on one ray can share this exact hard drop.
            if let Some(rows) = room {
                let pose = b.pose.offset(0, -(rows as i8));
                if dropped.insert(Body { pose, ..b }.slot()) {
                    self.record(pose, b.spin, b.held, node.link, true);
                }
            } else {
                self.drop(now, node, None);
            }
            if last && self.possible.is_empty() {
                break;
            }
        }
    }
}

#[inline(always)]
fn immediate(
    g: &mut RealtimeGame,
    now: Time,
    b: Body,
    swap: Option<PieceState>,
    controls: Option<&reverse::Controls>,
    mut emit: impl FnMut(Body, Action),
) {
    use InputKey::*;
    // All successful taps spend the same reset before any slam. Reuse
    // the capped state for ordinary shifts and precomputed rotations.
    let resets = (b.resets + 1).min(super::MAX_LOCK_RESETS);
    let tapped = Body {
        resets,
        locking: if resets < super::MAX_LOCK_RESETS {
            0
        } else {
            b.locking
        },
        ..b
    };
    for (delta, key) in [(1, RotateCw), (3, RotateCcw), (2, Rotate180)] {
        if let Some(c) = controls {
            if let Some(rotation) = c.turn(b.pose, delta) {
                let y = super::turn_height(b.pose, f64::from_bits(b.y), b.total.into(), rotation);
                emit(
                    Body {
                        pose: rotation.state,
                        spin: rotation.spin,
                        y: y.to_bits(),
                        turns: (b.turns + 1).min(63),
                        total: (b.total + 1).min(31),
                        ..tapped
                    },
                    Action::Tap(key),
                );
            }
        } else {
            b.load(g, now, false);
            if g.rotate_to((b.pose.rot + delta) % 4, None) {
                emit(Body::read(g, b.held), Action::Tap(key));
            }
        }
        if b.pose.piece == crate::Piece::O {
            break;
        }
    }
    for soft in [false, true] {
        if soft && (!g.is_20g(true) || g.gravity >= 20.) {
            break;
        }
        let action = if soft { Action::Slam } else { Action::Tap };
        for (side, dx, key) in [(0, -1, MoveLeft), (1, 1, MoveRight)] {
            let (moved, bottom) = if let Some(c) = controls {
                let Some(y) = c.sides[side] else { continue };
                // A shift onto support already produced this exact body
                // with soft drop released, including its reset and Spin.
                if soft && y == b.pose.y {
                    continue;
                }
                // A boundary slam needs the physical first probe, even
                // when this shift itself was already compiled.
                (b.pose.offset(dx, 0), b.regular().then_some(y))
            } else {
                let Some(q) = crate::movement::shift(g.game.board(), b.pose, dx) else {
                    continue;
                };
                (q, None)
            };
            if g.is_20g(soft) {
                b.load(g, now, soft);
                g.shift_motion(moved, bottom);
                emit(Body::read(g, b.held), action(key));
            } else {
                emit(
                    Body {
                        pose: moved,
                        spin: Spin::None,
                        ..tapped
                    },
                    action(key),
                );
            }
        }
        if !b.held
            && let Some(pose) = swap
        {
            b.load(g, now, soft);
            g.game.active = pose;
            g.spin = Spin::None;
            g.reset_piece_timing();
            emit(Body::read(g, true), action(Hold));
        }
    }
}
