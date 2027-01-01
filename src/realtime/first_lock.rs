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

/// A complete menu with all input sequences in one reusable buffer.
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
        }
    }
}

impl FirstLockTable {
    fn clear(&mut self) {
        self.columns = &[];
        self.rows.clear();
        // Keep the fixed key slots. Extra routes occupy the tail.
        self.inputs.truncate(direct::PROGRAMS.len());
    }

    /// Borrow each result with its already generated sequence of inputs.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = FirstLock<&[InputEvent]>> {
        let direct = self.columns.len();
        (0..direct + self.rows.len()).map(move |i| {
            if let Some(c) = self.columns.get(i) {
                FirstLock {
                    at: self.at,
                    state: c.at(&self.heights),
                    spin: Spin::None,
                    used_hold: i >= self.first_held,
                    inputs: &self.inputs[c.start as usize..c.end as usize],
                }
            } else {
                self.rows[i - direct]
                    .clone()
                    .map_inputs(|range| &self.inputs[range])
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

    fn push(&mut self, lock: FirstLock) {
        let start = self.inputs.len();
        self.rows.push(lock.map_inputs(|tape| {
            self.inputs.extend_from_slice(&tape);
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

    // Just above an integer, rounding and the client's nudge stay in
    // this row. Just below it, the nudge can skip a row. Leave room for
    // rounding of the integer translations performed by kicks.
    fn regular(self) -> bool {
        let row = height_origin(self.pose.piece) - f64::from(self.pose.y);
        // The lower pad spans both endpoints of Window.translate's
        // signed coordinate range. Only the upper edge needs half a microcell.
        let lower = 1024.0 * f64::EPSILON;
        let upper = 1.0 - (0.0000005 + 64.0 * f64::EPSILON);
        (lower..=upper).contains(&(f64::from_bits(self.y) - (row - 1.0)))
    }

    // Reserve the rounding margin of Approach.Cool for all remaining
    // waits before hard drop opens, even if every wait touches support.
    fn timer_cold(self, beats: usize) -> bool {
        f64::from_bits(self.locking) + beats as f64 / 10. + 0.000001 < super::LOCK_DELAY_FRAMES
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

    // Both turn counts rise together. Their difference names the row
    // until one saturates; the other count then selects the lane.
    fn arrival(self, height_mask: u64, resets: u8) -> (Arrival, usize) {
        let (history, lane) = if self.total == 31 || self.pose.piece == crate::Piece::O {
            (31, self.turns)
        } else if self.turns == 63 {
            (-63, self.total)
        } else {
            (self.total as i8 - self.turns as i8, self.turns)
        };
        let arrival = Arrival {
            y: self.y & height_mask,
            locking: self.locking,
            row: self.row_key(history as u8, resets),
        };
        (arrival, usize::from(lane))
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
    Tap(InputKey),
    Slam(InputKey),
    Charge([InputKey; 2], u8),
    Wait { soft: bool },
}

#[derive(Clone, Copy)]
struct Link {
    parent: usize,
    at: Time,
    action: Action,
}

#[derive(Clone, Copy)]
struct Node {
    body: Body,
    link: usize,
}

#[derive(Clone, Copy)]
struct AirStep {
    launch: (Time, crate::Piece, u64, u8),
    row: i8,
    y: u64,
}

// Keep the last airborne step for each interval and rate. Gravity is
// fixed by launch time, and turns through 30 all have the same speed.
#[derive(Default)]
struct FreeFlight {
    steps: [[Option<AirStep>; 2]; 10],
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
        let launch = (now, b.pose.piece, b.y, b.turns.max(30));
        if b.low <= b.pose.y
            && let Some(rows @ 1..) = room
            && b.regular()
        {
            let dt = ((at - now).ticks() / 5) as usize;
            let step = &mut self.steps[dt - 1][soft as usize];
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
            save = Some(step);
        }
        b.load(g, now, soft);
        if g.advance_motion(at, room) {
            return None;
        }
        let next = Body::read(g, b.held);
        if let Some(step) = save
            && !g.grounded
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

struct Projection {
    poses: NodeSet,
    boundary: VisitSet<(usize, u64, u8)>,
}

impl Projection {
    fn new() -> Self {
        Self {
            poses: NodeSet::new(),
            boundary: VisitSet::default(),
        }
    }

    fn insert(&mut self, body: Body) -> bool {
        let b = body.key();
        if b.regular() {
            self.poses.insert(b.slot())
        } else {
            self.boundary.insert((b.slot(), b.y, b.total))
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
enum SampleCut {
    Open,
    Natural(usize),
    Unlock,
    AfterUnlock,
}

enum Visits<'a> {
    Opening(Vec<(u8, u8)>),
    Charged(Vec<u8>),
    Sample {
        seen: Rows<u64, f64>,
        opening_soft: Option<f64>,
        cut: SampleCut,
    },
    Exact {
        seen: Rows<Arrival, u64>,
        min_resets: Rows<Arrival, [u8; 64]>,
        height_mask: u64,
        graph: &'a reverse::Graph,
        last_wait: Option<Vec<smallvec::SmallVec<[Pressure; 1]>>>,
    },
    Terminal(Box<Projection>),
}

impl Visits<'_> {
    // Check repeated taps before evaluating reverse labels. A failed
    // rank must not claim a slot or replace an earlier approach.
    fn admit_ranked(&mut self, body: Body, rank: impl FnOnce() -> Option<usize>) -> Option<usize> {
        match self {
            // At the last cut no future gravity reads the counters.
            Self::Terminal(seen) => {
                if body.safe != 0 {
                    return None;
                }
                let bucket = rank()?;
                seen.insert(body).then_some(bucket)
            }
            // Witness passes keep the real body on the node. A miss
            // still goes to the exact pass with all outstanding goals.
            Self::Charged(seen) => {
                // This pass only launches at full charge. Sample a pose
                // before and after charging on each side of Hold.
                let slot = &mut seen[pose_index(body.pose)];
                let bit = 1 << (2 * u8::from(body.held) + u8::from(body.turns == 63));
                if *slot & bit != 0 {
                    return None;
                }
                let bucket = rank()?;
                *slot |= bit;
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
                opening_soft,
                cut,
            } => {
                let b = body.key();
                let unlock = matches!(cut, SampleCut::Unlock);
                let speed = match b.turns {
                    0..=30 => 0,
                    31..=49 => 1,
                    50..=62 => 2,
                    _ => 3,
                };
                let flags = if b.safe > 1 && b.regular() {
                    // At a record low, the last partial charges can put
                    // the next crossing on opposite sides of a row. A full
                    // charge there would erase the speed being sampled.
                    let crossing = opening_soft.is_some_and(|soft| {
                        let gap =
                            height_origin(b.pose.piece) - f64::from(b.low) - f64::from_bits(b.y);
                        soft < gap && gap <= soft + 1.65
                    });
                    // A long flight can spend the old delay after a new
                    // low. When probing such a natural lock, try the speed
                    // bands first. Exact still visits every partial charge.
                    let tune_low = b.low == b.pose.y
                        && (b.resets < super::MAX_LOCK_RESETS
                            || !matches!(cut, SampleCut::Natural(left) if !b.timer_cold(*left)));
                    // Above the record, a partial charge can carry through
                    // several one-beat waits without forcing a lock.
                    let carry = unlock && b.low < b.pose.y && b.resets < super::MAX_LOCK_RESETS;
                    if (tune_low || carry) && (50..63).contains(&b.turns)
                        || crossing
                            && b.low < b.pose.y
                            && b.total < 31
                            && (31..63).contains(&b.turns)
                    {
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
                // Natural locks may need every fraction of the descent.
                // At the first hard-drop cut, try each launch class once
                // before refining the remaining goals with exact heights.
                let y = if b.safe > 1 && !unlock {
                    f64::from_bits(b.y)
                } else {
                    0.
                };
                let row = seen.entry(b.row_key(flags, b.resets / super::MAX_LOCK_RESETS));
                if let Occupied(best) = &row
                    && y <= *best.get()
                {
                    return None;
                }
                let bucket = rank()?;
                row.insert_entry(y);
                Some(bucket)
            }
            Self::Exact {
                seen,
                min_resets,
                height_mask,
                graph,
                last_wait,
            } => {
                let mut b = body.key();
                let regular = b.regular();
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

    fn insert(
        &mut self,
        body: Body,
        via: Link,
        links: &mut Vec<Link>,
        queues: &mut [VecDeque<Node>],
        rank: impl FnOnce() -> Option<usize>,
    ) -> bool {
        let Some(bucket) = self.admit_ranked(body, rank) else {
            return false;
        };
        queues[bucket].push_back(Node {
            body,
            link: links.len(),
        });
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
    Sample(&'a reverse::Slice<'a>),
    Exact(&'a reverse::Slice<'a>, Time),
}

struct Search<'a> {
    initial: &'a RealtimeGame,
    scratch: RealtimeGame,
    swap: Option<PieceState>,
    deadline: Time,
    links: Vec<Link>,
    frontier: Vec<(Body, Link)>,
    locks: BTreeMap<Target, FirstLock>,
    possible: HashSet<Target>,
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
        out.iter()
            .map(|row| row.map_inputs(<[_]>::to_vec))
            .collect()
    }

    /// Replace the entire table, reusing its storage across independent queries.
    /// The deadline is inclusive, as in [`Self::first_locks_until`].
    pub fn first_locks_into(&self, deadline: Time, out: &mut FirstLockTable) {
        out.clear();
        if self.game.is_dead() || deadline < self.now {
            return;
        }
        let locks = if self.now.ticks().is_multiple_of(5) {
            let direct = self.direct_locks(deadline, out);
            match &direct {
                Some(missing) if missing.is_empty() => return,
                Some(_) => {}
                None => out.clear(),
            }
            let mut scratch = self.clone();
            scratch.last_horizontal = None;
            let mut search = Search {
                initial: self,
                scratch,
                swap: self.game.branch_start(true),
                deadline,
                links: vec![Link {
                    parent: 0,
                    at: self.now,
                    action: Action::Start,
                }],
                frontier: Vec::new(),
                locks: BTreeMap::new(),
                possible: HashSet::new(),
            };
            search.run(direct, out);
            search.locks
        } else {
            self.off_grid(deadline)
        };
        for lock in locks.into_values() {
            out.push(lock);
        }
        // Merge the projected witnesses with the later exact-search results.
        out.rows.sort_by_key(|l| l.at);
    }

    // A partial first frame is the only part where automatic repeats
    // cannot be replaced by immediate taps. The first cut may also be
    // the first lock. Keep it explicit even if the suffix starts later.
    #[cold]
    fn off_grid(&self, deadline: Time) -> BTreeMap<Target, FirstLock> {
        let mut best = BTreeMap::<Target, FirstLock>::new();
        let mut suffixes = FirstLockTable::default();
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
            if at.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut g.gravity, at.logic_frame_floor());
            }
            // Later first cuts often produce the same menu. Copy only
            // improving tapes before replacing this cut's scratch table.
            g.first_locks_into(deadline, &mut suffixes);
            for lock in suffixes.iter() {
                let key = (lock.used_hold, output_key(&lock.state, lock.spin));
                if best.get(&key).is_some_and(|old| old.at <= lock.at) {
                    continue;
                }
                let lock = lock.map_inputs(|inputs| {
                    if inputs[0].at == at {
                        return inputs.to_vec();
                    }
                    let mut tape = Vec::with_capacity(1 + inputs.len());
                    tape.push(InputEvent {
                        key: InputKey::HardDrop,
                        ..cut
                    });
                    tape.extend_from_slice(inputs);
                    tape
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
        if self.spin != Spin::None
            || active.y > spawn.y
            || !Body::read(self, self.game.hold_used()).regular()
            || self.gravity >= 20.0
        {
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
        if self.safe_lock_steps != 0 {
            let mut gravity = self.gravity;
            if self.now.logic_frame_floor() != at.logic_frame_floor() {
                crate::rules::finish_gravity_frame(&mut gravity, at.logic_frame_floor());
            }
            let sdf = self.handling.sdf as f64;
            let gap = active.y.min(swap.map_or(active.y, |p| p.y)) - top;
            if self.timing.sdf == 41
                || self.handling.instant(gravity, true)
                || (1.650002 + (gravity / 10.0).max(0.05) * sdf) * f64::from(self.safe_lock_steps)
                    + 1.0
                    >= f64::from(gap)
            {
                return None;
            }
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
                drops.as_ref().is_some_and(|d| d.vertical_minis),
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
            let mut extras = drops.extras;
            if self.safe_lock_steps != 0 {
                return None;
            }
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

// Every possible first wait starts in the same tap closure. Keep its
// links and reuse the counter table separately at each arrival time.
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

// First regular pose of the original piece. A kick can reach the same
// pose as a fall while retaining the old low and all its pressure.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Entrance {
    pose: PieceState,
    spin: Spin,
    fresh: bool,
}

impl Search<'_> {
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
        let mut stack = vec![root];
        let board = self.initial.game.board();
        let map = CollisionMap::new(board, start.pose.piece);
        let mut projected = Rows::default();
        let minimum = reverse::minimum_travel(self.initial.gravity, start.turns);
        let whole = minimum > 1.000003;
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
        while let Some(node) = stack.pop() {
            // Hold always starts regular. The projection needs just this
            // piece, but the real prefix must retain the actual O rotation.
            let b = if prefix.is_some() {
                node.body
            } else {
                node.body.key()
            };
            let g = &mut self.scratch;
            let kick_y = super::kick_row(b.pose, f64::from_bits(b.y), b.total.into());
            let key = (b.slot(), b.y, kick_y);
            let (moves, totals, steps) = projected.entry(key).or_insert_with(|| {
                b.load(g, now, false);
                let controls = reverse::Controls::new(board, &map, b.pose, kick_y);
                let room = controls.clearance as i8;
                let rest = b.pose.offset(0, -room);
                let falls = g.internal_fall(1.);
                let end = if falls { rest } else { b.pose };
                self.possible.insert((b.held, output_key(&end, b.spin)));
                // The first successful probe can cross two rows. The
                // remaining clearance costs one step per row.
                let first = b.pose.y - g.game.active().y;
                let steps = room - first + 1;
                if room > 0 && (falls || !whole) {
                    let crossing = if whole {
                        first
                    } else {
                        i8::from(f64::from_bits(b.y).fract() == 0.)
                    };
                    let least = (minimum as i8).max(crossing).min(room);
                    // Even the widest SRS kick shifts only two columns.
                    // Excess distance at a capped, old low forces this
                    // lock. A same-time slam would not spend that wait.
                    let taps = b.pose.x.abs_diff(start.pose.x).div_ceil(2);
                    let forced = whole
                        && !slam
                        && rest.y >= start.low
                        && start.resets + taps >= super::MAX_LOCK_RESETS
                        && minimum > f64::from(steps) + 0.000003;
                    if forced {
                        self.possible
                            .insert((b.held, output_key(&rest, Spin::None)));
                    }
                    for rows in least..=room - i8::from(forced) {
                        let pose = b.pose.offset(0, -rows);
                        entries.insert(Entrance {
                            pose,
                            spin: if rows == 0 { b.spin } else { Spin::None },
                            fresh: pose.y < start.low,
                        });
                    }
                }
                (controls, 0u32, falls.then_some(steps as u8))
            });
            if let Some(prefix) = &mut prefix {
                prefix.starts.push((node, *steps));
                immediate(g, now, b, swap.take(), Some(moves), |body, action| {
                    if !prefix.admit(body) {
                        return;
                    }
                    let via = Link {
                        parent: node.link,
                        at: now,
                        action,
                    };
                    if body.regular() {
                        if body.held == start.held {
                            entries.insert(Entrance {
                                pose: body.pose,
                                spin: body.spin,
                                fresh: false,
                            });
                        }
                        self.frontier.push((body, via));
                    } else {
                        stack.push(Node {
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
            let bit = 1 << b.total;
            if *totals & bit != 0 {
                continue;
            }
            *totals |= bit;
            for &turn in moves.turns.iter().flatten() {
                b.load(g, now, false);
                g.turn_motion(turn);
                let body = Body::read(g, b.held);
                if body.regular() {
                    entries.insert(Entrance {
                        pose: body.pose,
                        spin: body.spin,
                        fresh: false,
                    });
                } else {
                    stack.push(Node { body, link: 0 });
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
                            fresh: bottom < start.low,
                        });
                        continue;
                    }
                }
                stack.push(Node { body, link: 0 });
            }
        }
        prefix
    }

    // Settle direct locks only once their cut is due. Earlier cuts may
    // reach the same signature by splitting the wait and tapping again.
    fn first_wait(&mut self, prefix: &mut BoundaryPrefix, at: Time) {
        prefix.seen.clear();
        self.scratch.gravity = self.initial.gravity;
        for i in 0..prefix.starts.len() {
            let (node, steps) = prefix.starts[i];
            for soft in [false, true] {
                let g = &mut self.scratch;
                node.body.load(g, self.initial.now, soft);
                let via = Link {
                    parent: node.link,
                    at,
                    action: Action::Wait { soft },
                };
                // A failed whole probe leaves the partial step unresolved.
                // A successful one supplies a step budget, not a row count;
                // only the lock decision and Body are consumed here.
                if g.advance_motion(at, steps) {
                    g.slam(None);
                    let (p, spin) = (g.game.active(), g.spin);
                    let link = self.links.len();
                    self.links.push(via);
                    self.record(p, spin, node.body.held, link, false);
                    self.links.pop();
                } else if (self.deadline - at).ticks() >= 5 {
                    let body = Body::read(g, node.body.held);
                    if prefix.admit(body) {
                        self.frontier.push((body, via));
                    }
                }
            }
        }
    }

    fn record(&mut self, state: PieceState, spin: Spin, used_hold: bool, link: usize, hard: bool) {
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
        let inputs = self.tape(link, hard);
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

    fn tape(&self, mut link: usize, hard: bool) -> Vec<InputEvent> {
        use InputKey::*;
        use KeyEdge::*;
        let mut reversed = Vec::new();
        let mut emit = |at, key, edge| reversed.push(InputEvent { at, key, edge });
        let at = self.links[link].at;
        if hard {
            emit(at, HardDrop, Up);
            emit(at, HardDrop, Down);
        }
        loop {
            let Link { parent, at, action } = self.links[link];
            match action {
                Action::Start => {
                    reversed.extend(self.initial.releases().into_iter().rev());
                    break;
                }
                Action::Tap(k) => {
                    emit(at, k, Up);
                    emit(at, k, Down);
                }
                Action::Slam(k) => {
                    emit(at, SoftDrop, Up);
                    emit(at, k, Up);
                    emit(at, k, Down);
                    emit(at, SoftDrop, Down);
                }
                Action::Charge(pair, turns) => {
                    for key in pair.into_iter().rev().cycle().take(usize::from(turns)) {
                        emit(at, key, Up);
                        emit(at, key, Down);
                    }
                }
                Action::Wait { soft } => {
                    emit(at, SoftDrop, Up);
                    if soft {
                        emit(self.links[parent].at, SoftDrop, Down);
                    }
                }
            }
            link = parent;
        }
        reversed.reverse();
        reversed
    }

    // A matching lower bound and a real first-lock witness settle a goal
    // without enumerating the counter combinations that lead to it.
    fn forecast(&mut self, root: Node, out: &mut FirstLockTable) -> Pending {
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
                if let Some(openings) = envelope.openings(&releases, &mut out.inputs, finish) {
                    for (spin, state, inputs) in openings {
                        out.rows.push(FirstLock {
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
                    self.instant(g.now, root);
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
            }
        }
        pending
    }

    fn run(&mut self, direct: Option<Pending>, out: &mut FirstLockTable) {
        let now = self.initial.now;
        let root = Node {
            body: Body::read(self.initial, self.initial.game.hold_used()),
            link: 0,
        };
        let regular = root.body.regular();
        let mut first_cuts = cuts(now, self.deadline).peekable();
        let first = first_cuts.peek().copied();
        let mut prefix = None;
        let mut entries = VisitSet::default();
        let mut pending = if regular {
            let pending = direct.unwrap_or_else(|| self.forecast(root, out));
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
            self.instant(now, root);
            if first.is_none() {
                return;
            }
            // Instant shifts need real first-row probes, not the regular
            // column bottoms cached for the reusable prefix.
            let reuse = root.body.safe > 1
                && !self.initial.is_20g(true)
                && first.is_some_and(|t| (self.deadline - t).ticks() >= 5);
            prefix = self.boundary_landings(root, reuse, &mut entries);
            BTreeMap::new()
        };
        let Some(first) = first else { return };
        // A group of unresolved one-beat exits can share a single sweep
        // before the reverse graph has to consider every counter regime.
        if regular && root.body.safe <= 1 && pending.get(&1).is_some_and(|v| v.len() > 1) {
            self.possible.extend(pending.remove(&1).unwrap());
            self.until(root, first, Pass::Opening);
            self.links.truncate(1);
            if self.possible.is_empty() && pending.is_empty() {
                return;
            }
        }
        let deadline = (self.deadline - now).ticks() / 5;
        // With only one wait there is no future approach to rule out.
        // The last-turn masks check the actual counters at departure.
        let mut graph = reverse::Graph::new(self.initial, &entries);
        if !regular {
            self.possible
                .extend(graph.reachable(self.initial, &entries));
            self.possible.retain(|k| !self.locks.contains_key(k));
            if self.possible.is_empty() {
                return;
            }
        } else if deadline > 1 {
            let reachable = graph.reachable(self.initial, &entries);
            self.possible.retain(|k| reachable.contains(k));
            pending.retain(|_, keys| {
                keys.retain(|k| reachable.contains(k));
                !keys.is_empty()
            });
        }
        // Each pass settles only the earliest cut for the current set.
        let at = |beats: u64| Time::from_ticks(now.ticks() + beats * 5);
        let stable = (self.initial.clock().stable_ticks() - 1) / 5;
        let mut beats = 1;
        let mut sampled = 0;
        while beats <= deadline {
            if let Some(launch) = &mut prefix
                && let Some(t) = first_cuts.next_if_eq(&at(beats))
            {
                self.first_wait(launch, t);
                if first_cuts.peek().is_none() {
                    prefix = None;
                }
                if self.frontier.is_empty() {
                    if prefix.is_none() || self.possible.is_empty() {
                        return;
                    }
                    beats += 1;
                    continue;
                }
            }
            let mark = self.links.len();
            if self.possible.is_empty() {
                let Some((&next, _)) = pending.first_key_value() else {
                    return;
                };
                beats = u64::from(next);
            }
            if let Ok(t) = u16::try_from(beats)
                && let Some(targets) = pending.remove(&t)
            {
                self.possible.extend(targets);
            }
            // A new target, hard-drop permission or peak gravity can
            // change the reverse labels. Extend the same suffix while
            // the frame clock stays in its constant-gravity opening.
            let mut window = if prefix.is_some() {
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
            let mut slice = graph.slice(self.initial, &self.possible, at(window));
            let targets = self.possible.len();
            'windows: while beats <= window {
                // Probe each natural-lock cut before sweeping. Otherwise a
                // cheap witness one beat later can sit behind the entire
                // counter closure of an earlier cut.
                let check = if window < u64::from(root.body.safe) {
                    beats
                } else {
                    window.min(beats * 2)
                };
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
                        self.frontier.iter().any(|&(b, via)| {
                            let here = ((via.at - now).ticks() / 5) as usize;
                            here < cut && s.allows(b, here, cut)
                        })
                    };
                    let Some(cut) = slice.next(beats as usize, check as usize, possible) else {
                        break;
                    };
                    beats = cut as u64;
                    let first = at(beats);
                    // If the opening budget rules out full speed, keep
                    // the exact counter instead of sampling speed classes.
                    // During safety the probe drains the entire cut. On
                    // revisiting it, refine the misses with exact counters.
                    if slice.can_charge(63) && (root.body.safe <= 1 || sampled != beats) {
                        sampled = beats;
                        self.until(root, first, Pass::Sample(&slice));
                        self.links.truncate(mark);
                        if self.possible.len() != targets {
                            break 'windows;
                        }
                    }
                    let end = if sweep && beats < check {
                        slice.through(check as usize);
                        at(check)
                    } else {
                        first
                    };
                    let hit = self.until(root, end, Pass::Exact(&slice, first));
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
                if pending.is_empty() && !self.survives(root.body, at(check), &slice) {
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
        let mut seen = VisitSet::default();
        let mut stack = vec![(self.initial.now, self.initial.gravity, root)];
        while let Some((now, gravity, b)) = stack.pop() {
            if !useful(b, elapsed(now)) || !seen.insert((now, b.key())) {
                continue;
            }
            if now >= end {
                return true;
            }
            let g = &mut self.scratch;
            g.gravity = gravity;
            let controls = slice.graph.controls(b);
            immediate(g, now, b, self.swap, controls, |next, _| {
                if !seen.contains(&(now, next.key())) {
                    stack.push((now, gravity, next));
                }
            });
            let room = controls.map(|c| c.clearance);
            for t in cuts(now, self.deadline) {
                let mut next_g = gravity;
                if t.ticks().is_multiple_of(50) {
                    crate::rules::finish_gravity_frame(&mut next_g, t.logic_frame_floor());
                }
                for soft in [true, false] {
                    b.load(g, now, soft);
                    if g.advance_motion(t, room) {
                        if t > end {
                            g.slam(None);
                            if self
                                .possible
                                .contains(&(b.held, output_key(&g.game.active(), g.spin)))
                            {
                                return true;
                            }
                        }
                    } else {
                        let child = Body::read(g, b.held);
                        if useful(child, elapsed(t)) {
                            stack.push((t, next_g, child));
                        }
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
        let charge = matches!(pass, Pass::Charged { .. } | Pass::Sample(_));
        let mut target_count = self.possible.len();
        let mut pending_work = 0;
        let maps = [const { std::cell::OnceCell::new() }; 2];
        let start = self.initial.now;
        let last = ((end - start).ticks() / 5) as usize;
        let safe = usize::from(root.body.safe);
        let unlock_probe = matches!(pass, Pass::Sample(_)) && safe > 1 && safe == last;
        let mut held_only = unlock_probe && self.possible.iter().all(|&(held, _)| held);
        let charge_at_launch = safe <= last && (sweep || root.body.turns > 30);
        // In a multi-cut sweep the agenda is ordered by the earliest
        // possible finish. The visit key still uses the actual clock.
        let rank = |b: Body, here, bound| match pass {
            Pass::Opening => Some(here),
            Pass::Charged { held } => (b.held == held).then_some(here),
            Pass::Exact(s, _) if sweep => s.earliest(b, here, bound),
            Pass::Sample(s) | Pass::Exact(s, _) => s.allows(b, here, last).then_some(here),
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
                    Pass::Charged { .. } => Visits::Charged(vec![0; POSE_SLOTS]),
                    // If the last wait can only lock naturally, the
                    // same pressure dominance works in both passes.
                    Pass::Sample(_) if i + 1 < last || safe <= last => Visits::Sample {
                        seen: Rows::default(),
                        cut: if safe <= 1 {
                            SampleCut::Open
                        } else if unlock_probe {
                            SampleCut::Unlock
                        } else if safe > last {
                            SampleCut::Natural(last - i)
                        } else {
                            SampleCut::AfterUnlock
                        },
                        // If the first cut is compulsory, tune the launch
                        // before a new low costs us the old lock timer.
                        opening_soft: (i == 0
                            && start.ticks() % 50 == 45
                            && self.initial.timing.sdf != 41
                            && root.body.resets + 1 >= super::MAX_LOCK_RESETS
                            && f64::from_bits(root.body.locking) > super::LOCK_DELAY_FRAMES - 1.)
                            .then(|| {
                                (gravity / 10.).max(0.05) * f64::from(self.initial.handling.sdf)
                            }),
                    },
                    Pass::Exact(s, _) | Pass::Sample(s) => Visits::Exact {
                        seen: Rows::default(),
                        min_resets: Rows::default(),
                        height_mask,
                        graph: s.graph,
                        last_wait: (i + 1 == last && root.body.safe > 1)
                            .then(|| vec![smallvec::SmallVec::new(); s.graph.len()]),
                    },
                }
            };
            layers.push((t, gravity, visits, 0u8));
            queues.push(VecDeque::new());
        }
        let mut cursor = if sweep {
            ((earliest - start).ticks() / 5) as usize
        } else {
            0
        };
        if matches!(pass, Pass::Exact(..)) && !self.frontier.is_empty() {
            // Only materialize the final link after the reverse gate
            // and this pass's visit index have accepted the arrival.
            for &(body, via) in &self.frontier {
                let here = ((via.at - start).ticks() / 5) as usize;
                // Prefix arrivals are chronological and still have at
                // least one safety step, so they need another wait.
                if here >= last {
                    break;
                }
                if let Some(bucket) = rank(body, here, cursor)
                    && layers[here]
                        .2
                        .insert(body, via, &mut self.links, &mut queues, || Some(bucket))
                    && !sweep
                {
                    cursor = cursor.max(here);
                }
            }
        } else {
            queues[cursor].push_back(root);
            let _ = layers[0].2.admit_ranked(root.body, || Some(cursor));
        }
        let mut forced = None;
        let mut flight = FreeFlight::default();
        let mut refined: Option<reverse::Slice<'_>> = None;
        while cursor <= last {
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
            let node = if matches!(pass, Pass::Opening | Pass::Sample(_)) {
                queues[cursor].pop_front()
            } else {
                queues[cursor].pop_back()
            };
            let Some(node) = node else {
                if sweep {
                    cursor += 1;
                    // Within the same finish bound try the shortest suffix
                    // first. All lower buckets have already been exhausted.
                    if charge_at_launch && let Some(bucket) = queues.get_mut(cursor) {
                        bucket
                            .make_contiguous()
                            .sort_unstable_by_key(|n| self.links[n.link].at);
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
            let local;
            let controls = match pass {
                Pass::Sample(s) | Pass::Exact(s, _) => s.graph.controls(node.body),
                Pass::Opening | Pass::Charged { .. } => {
                    let board = self.initial.game.board();
                    let pose = node.body.pose;
                    let map = maps[node.body.held as usize]
                        .get_or_init(|| CollisionMap::new(board, pose.piece));
                    local = reverse::Controls::new(board, map, pose, pose.y);
                    Some(&local)
                }
            };
            let room = controls.map(|c| c.clearance);
            let last_wait = here + 1 == last && node.body.safe > 1;
            if now >= earliest && node.body.safe == 0 {
                self.drop(now, node, room);
                if self.possible.is_empty() || sweep && self.possible.len() != target_count {
                    return now;
                }
            } else if self.possible.len() != target_count {
                match pass {
                    Pass::Exact(s, _) if !last_wait => {
                        // Once hard drop opens, let the next window rebuild
                        // its suffix just once, after the terminal taps drain.
                        if last >= safe {
                            return end;
                        }
                        // The old labels still cover the remaining goals.
                        // Batch hits until we've popped one earlier-layer
                        // node per goal; last-wait nodes have their own gate.
                        pending_work += 1;
                        if pending_work >= self.possible.len() {
                            let mut remaining = s.graph.slice(self.initial, &self.possible, end);
                            remaining.through(last);
                            refined = Some(remaining);
                            target_count = self.possible.len();
                            pending_work = 0;
                        }
                    }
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
                    Pass::Opening => false,
                    Pass::Charged { held } => held,
                    Pass::Sample(s) | Pass::Exact(s, _) => s.hold_only[last - here],
                };
            let mut push = |body: Body, action| {
                if must_hold && !body.held {
                    return;
                }
                visits.insert(
                    body,
                    Link {
                        at: now,
                        parent: node.link,
                        action,
                    },
                    &mut self.links,
                    &mut queues,
                    || rank(body, here, cursor),
                );
            };
            // Try full speed early in a sweep or an already accelerated
            // flight. On the last natural-lock cut this arrival can also
            // subsume many shorter turn sequences.
            let burst = matches!(pass, Pass::Exact(..))
                && (last_wait || charge_at_launch && here == 0)
                && node.body.regular();
            let cycle = if (charge || burst) && !must_hold && here < last && node.body.turns < 63 {
                let g = &mut self.scratch;
                let b = node.body;
                b.load(g, now, false);
                let pair = match (controls, &pass) {
                    (Some(c), Pass::Sample(s) | Pass::Exact(s, _)) => {
                        s.graph.round_trip(b, c, charge).map(|[out, back]| {
                            g.turn_motion(out);
                            g.turn_motion(back);
                            [
                                rotation_key(b.pose.rot, out.state.rot),
                                rotation_key(out.state.rot, b.pose.rot),
                            ]
                        })
                    }
                    _ => {
                        // An integer kick changes its own test row. Only
                        // the in-place pair is repeatable on both phases.
                        let kick = charge
                            && super::kick_row(b.pose, g.falling_y, g.total_rotations) == b.pose.y;
                        crate::movegen::timed::charge_pair(
                            |p| g.game.board().collides_active(p),
                            b.pose,
                            kick,
                        )
                        .map(|(rot, pair)| {
                            g.rotate_to(rot, None);
                            g.rotate_to(b.pose.rot, None);
                            pair
                        })
                    }
                };
                pair.map(|keys| {
                    // The first pair fixed phase, Spin and the delay.
                    // A restored piece may be partway to any of the
                    // three caps. Stop as soon as all three are full.
                    let turns = (63 - b.turns)
                        .max(31 - b.total)
                        .max(super::MAX_LOCK_RESETS - b.resets)
                        .next_multiple_of(2);
                    g.count_turns(turns - 2);
                    (Body::read(g, b.held), Action::Charge(keys, turns))
                })
            } else {
                None
            };
            // The full-speed probe can do its taps after charging here.
            // The exact pass still explores all intermediate counts.
            if cycle.is_none() || !matches!(pass, Pass::Charged { .. }) {
                // Hold preserves only the safety countdown. Both swap
                // edges at this clock and countdown have already been
                // offered by the first unheld node, at no later rank.
                let swap = if !node.body.held && *swaps & (1 << node.body.safe) == 0 {
                    *swaps |= 1 << node.body.safe;
                    self.swap
                } else {
                    None
                };
                immediate(&mut self.scratch, now, node.body, swap, controls, &mut push);
            }
            if must_hold || here == last {
                continue;
            }
            if let Some((charged, action)) = cycle {
                push(charged, action);
            }
            // On support the next wait would force this very lock.
            // With hard drop available it was already possible now.
            if room == Some(0) && node.body.safe == 0 && node.body.resets == super::MAX_LOCK_RESETS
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
            let (until, drops): (_, &[bool]) = if matches!(pass, Pass::Charged { .. })
                || unlock_probe
                || matches!(pass, Pass::Sample(_)) && root.body.safe > 1 && fresh
            {
                // An instant shift or an infinite soft drop can close
                // the shaft. Also sample an airborne approach there.
                let choices: &[bool] = if self.initial.timing.sdf == 41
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
                for &soft in drops {
                    let via = Link {
                        parent: node.link,
                        at: t,
                        action: Action::Wait { soft },
                    };
                    let g = &mut self.scratch;
                    let Some(child) = flight.advance(g, node.body, room, now, t, soft) else {
                        // In a known clear column natural locking reaches
                        // the same support as a hard drop. A row crossing
                        // can still erase Spin, producing a distinct exit.
                        if room.is_some() {
                            if node.body.safe == 0 && g.spin == node.body.spin {
                                continue;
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
                        continue;
                    };
                    // Unlike same-time taps, many waits leave the search
                    // cone. Reject them before probing the next table.
                    if !natural_only
                        && let Some(bucket) = rank(child, next, cursor)
                        && layers[next]
                            .2
                            .insert(child, via, &mut self.links, &mut queues, || Some(bucket))
                        && !sweep
                    {
                        cursor = next;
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

    // For a hard drop at the current cut, counters are unobservable. Only
    // this terminal projection merges different physical approaches.
    fn instant(&mut self, now: Time, root: Node) {
        if root.body.safe != 0 {
            return;
        }
        let mut seen = Projection::new();
        seen.insert(root.body);
        let mut queue = vec![root];
        let mark = self.links.len();
        let mut i = 0;
        while i < queue.len() {
            let node = queue[i];
            i += 1;
            self.drop(now, node, None);
            immediate(
                &mut self.scratch,
                now,
                node.body,
                self.swap,
                None,
                |body, action| {
                    if seen.insert(body) {
                        queue.push(Node {
                            body,
                            link: self.links.len(),
                        });
                        self.links.push(Link {
                            parent: node.link,
                            at: now,
                            action,
                        });
                    }
                },
            );
        }
        self.links.truncate(mark);
    }
}

fn immediate(
    g: &mut RealtimeGame,
    now: Time,
    b: Body,
    swap: Option<PieceState>,
    controls: Option<&reverse::Controls>,
    mut emit: impl FnMut(Body, Action),
) {
    use InputKey::*;
    for (delta, key) in [(1, RotateCw), (3, RotateCcw), (2, Rotate180)] {
        if let Some(c) = controls {
            if let Some(rotation) = c.turns[usize::from(delta - 1)] {
                b.load(g, now, false);
                g.turn_motion(rotation);
                emit(Body::read(g, b.held), Action::Tap(key));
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
        b.load(g, now, soft);
        if soft && (!g.is_20g(true) || g.gravity >= 20.) {
            break;
        }
        let action = if soft { Action::Slam } else { Action::Tap };
        for (side, dx, key) in [(0, -1, MoveLeft), (1, 1, MoveRight)] {
            let (moved, bottom) = if let Some(c) = controls {
                let Some(y) = c.sides[side] else { continue };
                (b.pose.offset(dx, 0), Some(y))
            } else {
                let Some(q) = crate::movement::shift(g.game.board(), b.pose, dx) else {
                    continue;
                };
                (q, None)
            };
            b.load(g, now, soft);
            g.shift_motion(moved, bottom);
            emit(Body::read(g, b.held), action(key));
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
