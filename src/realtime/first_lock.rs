//! First lock on the replay grid, with no intervening external events.
//! See experiments/first-lock: horizontal repeats can be moved to the
//! start of their gravity segment, so input charge need not be a vertex.
use super::{HorizontalDirection, InputEvent, InputKey, KeyEdge, RealtimeGame, height_origin};
use crate::movegen::timed::{Envelope, FallState, rotation_key};
use crate::movegen::{CollisionMap, OutputKey, output_key};
use crate::{PieceState, Spin, Time, landings};
use std::collections::{BTreeMap, HashSet};

mod direct;
mod flight;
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

    fn verify(&mut self, game: &RealtimeGame, start: usize, key: OutputKey, held: bool) -> bool {
        if let Some(lock) = game.verify_path(key, held, &self.inputs[start..]) {
            self.rows
                .push(lock.map_inputs(|_| start..self.inputs.len()));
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

    // Only near a whole number can the client's six-digit nudge skip an
    // integer origin. After a kick from an integer the raw projection can
    // also differ from the SRS pose until the next successful fall.
    fn regular(self) -> bool {
        let row = height_origin(self.pose.piece) - f64::from(self.pose.y);
        let margin = 0.0000005 + 64.0 * f64::EPSILON;
        (margin..=1.0 - margin).contains(&(f64::from_bits(self.y) - (row - 1.0)))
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

    fn projection(self) -> (PieceState, Spin, bool, Option<(u64, u8)>) {
        let key = self.key();
        (
            key.pose,
            key.spin,
            key.held,
            (!key.regular()).then_some((key.y, key.total)),
        )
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

#[derive(Default)]
struct Layer {
    queue: Vec<Node>,
    seen: HashSet<Body>,
    sample: bool,
}

impl Layer {
    fn insert(&mut self, body: Body, via: Link, links: &mut Vec<Link>) {
        // The sample pass tries actual witnesses using one representative
        // per regime. Its misses must go through the lossless pass.
        let representative = if self.sample {
            Body {
                y: u64::from(f64::from_bits(body.y).fract() > 0.1),
                locking: 0,
                turns: match body.turns {
                    0..=30 => 0,
                    31..=49 => 31,
                    50..=62 => 50,
                    _ => 63,
                },
                total: body.total / 31,
                resets: body.resets / super::MAX_LOCK_RESETS,
                ..body
            }
        } else {
            body
        };
        if self.seen.insert(representative.key()) {
            self.queue.push(Node {
                body,
                link: links.len(),
            });
            links.push(via);
        }
    }
}

type Target = (bool, OutputKey);

// Group unresolved signatures by the earliest cut allowed by the projection.
type Pending = BTreeMap<u16, Vec<Target>>;

enum Pass<'a> {
    Charged { held: bool },
    Sample(&'a reverse::Slice<'a>),
    Exact(&'a reverse::Slice<'a>),
}

struct Search<'a> {
    initial: &'a RealtimeGame,
    scratch: RealtimeGame,
    swap: Option<PieceState>,
    deadline: Time,
    links: Vec<Link>,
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
    fn off_grid(&self, deadline: Time) -> BTreeMap<Target, FirstLock> {
        let mut best = BTreeMap::<Target, FirstLock>::new();
        for at in cuts(self.now, deadline) {
            let mut g = self.clone();
            let cut = InputEvent {
                at,
                key: InputKey::SoftDrop,
                edge: KeyEdge::Up,
            };
            if g.advance_motion(at, None) {
                while g.internal_fall(1.0) {}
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
            for mut l in g.first_locks_until(deadline) {
                let key = (l.used_hold, output_key(&l.state, l.spin));
                if best.get(&key).is_some_and(|old| old.at <= l.at) {
                    continue;
                }
                if l.inputs[0].at > at {
                    l.inputs.insert(
                        0,
                        InputEvent {
                            key: InputKey::HardDrop,
                            ..cut
                        },
                    );
                }
                best.insert(key, l);
            }
        }
        best
    }

    // All wall-legal columns can be reached by rotating in the middle
    // and then shifting. When they exhaust the geometric set there are
    // no tucks left to time. The same argument covers a safe-lock wait
    // if even maximum boost cannot touch the stack before it expires.
    fn direct_locks(&self, deadline: Time, locks: &mut FirstLockTable) -> Option<Pending> {
        use InputKey::*;
        let mut missing = Pending::new();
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
                return Some(missing);
            }
        }
        let mut releases;
        let prefix =
            if self.left.held || self.right.held || self.soft_drop_held || self.safe_lock_steps > 1
            {
                releases = self.releases();
                for t in 1..self.safe_lock_steps {
                    releases.push(InputEvent {
                        at: Time::from_ticks(self.now.ticks() + 5 * u64::from(t)),
                        key: SoftDrop,
                        edge: KeyEdge::Up,
                    });
                }
                releases.as_slice()
            } else {
                &[]
            };
        let shared = prefix.is_empty() && active.x == spawn.x && active.rot == spawn.rot;
        let plan = direct::plan(active.piece, swap.map(|s| s.piece));
        if shared {
            locks.at = at;
            locks.columns = plan.columns();
            locks.first_held = if self.game.hold_used() {
                0
            } else {
                plan.active_count
            };
            plan.stamp(&mut locks.inputs, at);
        } else {
            let direct = plan.columns().len();
            locks.rows.reserve(direct);
            locks.inputs.reserve(direct * (prefix.len() + 10));
        }
        let cols = board.cols.map(|c| (c | board.unknown_garbage_rows) as u32);
        for (hold, pose) in [(false, Some(active)), (true, swap)] {
            let Some(pose) = pose else { continue };
            let used_hold = hold || self.game.hold_used();
            let center = pose.piece.spawn().x;
            let align = |inputs: &mut Vec<InputEvent>, rot: u8, x: i8| {
                let start = inputs.len();
                inputs.extend_from_slice(prefix);
                if hold {
                    inputs.extend_from_slice(&tap(at, Hold));
                }
                if rot == pose.rot {
                    shift_taps(inputs, at, x - pose.x);
                } else {
                    // Even at a wall, a turn in the center is always
                    // in place and preserves the current subrow height.
                    shift_taps(inputs, at, center - pose.x);
                    inputs.extend_from_slice(&tap(at, rotation_key(pose.rot, rot)));
                    shift_taps(inputs, at, x - center);
                }
                start
            };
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
            let drops = crate::movegen::OpenLandings::scan(
                &cols,
                pose.piece,
                &mut locks.heights[hold as usize],
            );
            if !shared {
                let (active, other) = plan.columns().split_at(plan.active_count);
                for col in if hold { other } else { active } {
                    let state = col.at(&locks.heights);
                    let i = align(&mut locks.inputs, state.rot, state.x);
                    finish(locks, i, at, state, Spin::None);
                }
            }
            let Some(drops) = drops else { continue };
            let extras = drops.extras;
            if self.safe_lock_steps != 0 {
                return None;
            }
            // Without an instant slam, all taps at the initial height stay
            // in open air. An extra landing needs at least one later cut.
            let instant = self.is_20g(true);
            if !instant && top == pose.y {
                // A vertical pose can already be supported at spawn.
                // The first timed segment may force a lock before entry.
                return None;
            }
            let arrive = if instant {
                at
            } else if let Some(t) = cuts(at, deadline).next() {
                t
            } else {
                continue;
            };
            let count = extras.len();
            let branch = OpenBranch {
                board,
                top,
                spawn: pose,
                fall: self.fall_state().branch(hold, pose),
                hold,
                instant,
                vertical_minis: drops.vertical_minis,
                map: std::cell::OnceCell::new(),
            };
            let mut projection = None;
            let mut flight = None;
            let finite = !instant && self.timing.sdf != 41;
            let timed =
                finite || !instant && !hold && self.locking >= super::LOCK_DELAY_FRAMES - 0.1;
            let down = timed.then(|| {
                // On solid columns each downward SRS test has already
                // failed at the same x higher up. For the 2 -> 0 half
                // turn, the in-place test fits above the source cells.
                if branch.vertical_minis || cols.iter().all(|&col| col & (col + 1) == 0) {
                    i8::MIN
                } else {
                    branch.map().down_kick_top(pose)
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
                let i = align(inputs, entry.rot, entry.x - last);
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
            'goals: for (state, spin) in extras {
                use flight::Flight;
                let cut = if instant {
                    Flight::Slam { at, open: true }
                } else if let Some(down) = down {
                    self.flight_cut(&branch, down, state, spin, deadline)
                } else {
                    Flight::Drop
                };
                if let Flight::PastDeadline = cut {
                    continue;
                }
                // Once built, the instant layer already contains every
                // same-cut entry. Obstructed approaches need replay.
                if (!instant || projection.is_none())
                    && !matches!(cut, Flight::Search)
                    && let Some(path) =
                        branch.last_entry(state, spin, matches!(cut, Flight::At { .. }) && finite)
                {
                    let entry = path.from;
                    match cut {
                        Flight::At { arrive, soft } => {
                            // Several spins can leave the same shaft at the
                            // same cut. Only their final taps differ.
                            let inputs = &mut locks.inputs;
                            let i = inputs.len();
                            let request = (entry, arrive, soft);
                            let reached = if let Some((last, from, to)) = flight
                                && last == request
                            {
                                inputs.extend_from_within(from..to);
                                true
                            } else {
                                align(inputs, entry.rot, entry.x);
                                self.fly(&branch, entry, arrive, soft, inputs, i)
                            };
                            if reached {
                                flight = Some((request, i, inputs.len()));
                                path.emit(inputs, arrive);
                                finish(locks, i, arrive, path.end, spin);
                                continue;
                            }
                            inputs.truncate(i);
                        }
                        Flight::Slam { at: t, open } => {
                            let i = touch(&mut locks.inputs, entry, Some(t));
                            path.emit(&mut locks.inputs, t);
                            if open {
                                finish(locks, i, t, path.end, spin);
                                continue;
                            }
                            locks.inputs.extend_from_slice(&tap(t, HardDrop));
                            if locks.verify(self, i, output_key(&state, spin), used_hold) {
                                continue;
                            }
                        }
                        Flight::Drop
                            if hold
                                || entry.y < self.lowest_y
                                    && self.locking < super::LOCK_DELAY_FRAMES - 0.1 =>
                        {
                            let i = touch(&mut locks.inputs, entry, None);
                            path.emit(&mut locks.inputs, arrive);
                            finish(locks, i, arrive, path.end, spin);
                            continue;
                        }
                        _ => {}
                    }
                }
                let key = output_key(&state, spin);
                // A row with no incoming slam or kick requires a positive
                // cut. Try charging on a ledge and turning into free fall.
                if let Flight::Slam { at: slam_at, .. } = cut
                    && projection.is_none()
                    && branch.map().needs_fall(pose, state)
                {
                    let Some(next) = cuts(slam_at, deadline).next() else {
                        continue;
                    };
                    if let Some(exit) = branch.last_entry(state, spin, true) {
                        let span = (1.65 + self.gravity / 10.).ceil() as i8;
                        for dy in 1..=span {
                            let over = exit.from.offset(0, dy);
                            if over.y > pose.y || branch.map().collides(&over) {
                                break;
                            }
                            let Some(launch) = branch.last_entry(over, Spin::None, false) else {
                                continue;
                            };
                            let Some((rot, _)) =
                                crate::movegen::timed::charge_pair(board, launch.from, true)
                            else {
                                continue;
                            };
                            let inputs = &mut locks.inputs;
                            let start = touch(inputs, launch.from, Some(slam_at));
                            flight::turn_pairs(inputs, slam_at, launch.from.rot, rot, 32);
                            launch.emit(inputs, slam_at);
                            exit.emit(inputs, next);
                            inputs.extend_from_slice(&tap(next, HardDrop));
                            if locks.verify(self, start, key, used_hold) {
                                continue 'goals;
                            }
                        }
                    }
                }
                if projection.is_none() {
                    projection = Envelope::new(
                        &self.game,
                        self.clock(),
                        (self.fall_state(), self.spin),
                        self.handling,
                        hold,
                        deadline,
                        Some(count),
                    );
                }
                let envelope = projection.as_mut()?;
                let i = locks.inputs.len();
                if let Some(rest) = envelope.witness(key, prefix, &mut locks.inputs) {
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
                    if locks.verify(self, i, key, used_hold) {
                        continue;
                    }
                }
                // A failed route doesn't invalidate any of the other
                // witnesses. Keep them and search just the missing exits.
                let (_, beat) = envelope.goals().find(|&(k, _)| k == key)?;
                if beat == 0 {
                    return None;
                }
                missing.entry(beat).or_default().push((used_hold, key));
            }
        }
        Some(missing)
    }
}

struct Entry {
    from: PieceState,
    approach: Approach,
    key: InputKey,
    end: PieceState,
}

enum Approach {
    Slide(i8),
    Turn { via: u8, to: u8 },
}

impl Entry {
    fn emit(&self, inputs: &mut Vec<InputEvent>, at: Time) {
        match self.approach {
            Approach::Slide(dx) => shift_taps(inputs, at, dx),
            Approach::Turn { via, to } => {
                if self.from.rot != via {
                    inputs.extend_from_slice(&tap(at, rotation_key(self.from.rot, via)));
                }
                inputs.extend_from_slice(&tap(at, rotation_key(via, to)));
            }
        }
        inputs.extend_from_slice(&tap(at, self.key));
    }
}

struct OpenBranch<'a> {
    board: &'a crate::Board,
    top: i8,
    spawn: PieceState,
    fall: FallState,
    hold: bool,
    instant: bool,
    vertical_minis: bool,
    map: std::cell::OnceCell<CollisionMap>,
}

impl OpenBranch<'_> {
    fn map(&self) -> &CollisionMap {
        self.map
            .get_or_init(|| CollisionMap::new(self.board, self.spawn.piece))
    }

    // Invert the final tap. Verify that SRS+ picks this kick first,
    // not merely that the displacement is on its list.
    fn last_entry(&self, goal: PieceState, spin: Spin, airborne: bool) -> Option<Entry> {
        use crate::Piece;
        if self.vertical_minis {
            // The corner masks already checked the horizontal kick and
            // the direct column it leaves.
            let from = PieceState {
                rot: 0,
                x: if goal.rot == 1 {
                    goal.x + 1
                } else {
                    goal.x - 1
                },
                ..goal
            };
            return Some(Entry {
                from,
                approach: Approach::Slide(0),
                key: rotation_key(0, goal.rot),
                end: goal,
            });
        }
        let map = self.map();
        let spawn = self.spawn;
        let direct = |from: PieceState| {
            let top = PieceState { y: spawn.y, ..from };
            if map.collides(&top) {
                return false;
            }
            let rest = map.drop_y(&top);
            rest == from.y || airborne && rest < from.y
        };
        // Two legal orientations at the same origin are joined by a
        // no-kick turn. Only the last tap determines the returned Spin.
        let approach = |via: PieceState, key, end| {
            let entry = |from, approach| Entry {
                from,
                approach,
                key,
                end,
            };
            if direct(via) {
                return Some(entry(via, Approach::Slide(0)));
            }
            if map.collides(&via) {
                return None;
            }
            for d in [1, 3, 2] {
                let rot = (via.rot + d) % 4;
                let start = PieceState { rot, ..via };
                if direct(start) {
                    return Some(entry(
                        start,
                        Approach::Turn {
                            via: rot,
                            to: via.rot,
                        },
                    ));
                }
            }
            // The opening slam releases soft drop while natural gravity
            // is still below 20G. Slides at that cut can cross a gap.
            for dx in [-1, 1] {
                let mut p = via;
                while self.instant || map.collides(&p.offset(0, -1)) {
                    p = p.offset(dx, 0);
                    if map.collides(&p) {
                        break;
                    }
                    if direct(p) {
                        return Some(entry(p, Approach::Slide(via.x - p.x)));
                    }
                }
            }
            // A kick can lift the piece off its direct support before
            // the last tap. At its origin an in-place turn is free.
            for d in [1, 3, 2] {
                let rot = (via.rot + d) % 4;
                for (dx, dy) in crate::kicks::kick_offsets(via.piece, rot, via.rot) {
                    let origin = via.offset(-dx, -dy);
                    let source = PieceState { rot, ..origin };
                    if !map.collides(&origin)
                        || map.collides(&source)
                        || !map
                            .rotate(self.board, source, via.rot)
                            .is_some_and(|r| r.state == via)
                    {
                        continue;
                    }
                    for step in 0..4 {
                        let from = PieceState {
                            rot: (rot + step) % 4,
                            ..source
                        };
                        if direct(from) {
                            return Some(entry(
                                from,
                                Approach::Turn {
                                    via: rot,
                                    to: via.rot,
                                },
                            ));
                        }
                    }
                }
            }
            None
        };
        let mut best: Option<Entry> = None;
        let on_support = spin != Spin::None || map.collides(&goal.offset(0, -1));
        let other =
            (on_support && matches!(goal.piece, Piece::I | Piece::S | Piece::Z)).then(|| {
                let alt = if goal.rot == 0 {
                    goal.offset(0, 1)
                } else {
                    goal.offset(1, 0)
                };
                PieceState {
                    rot: goal.rot + 2,
                    ..alt
                }
            });
        for end in std::iter::once(goal).chain(other) {
            // Plain locks can enter a buried ray above the requested
            // support. A launch in mid-air must reach its exact row.
            let high = if spin == Spin::None && on_support {
                map.highest_entry(end)
            } else {
                end.y
            };
            for y in (end.y..=high).rev() {
                let site = PieceState { y, ..end };
                if spin == Spin::None {
                    for (dx, key) in [(1, InputKey::MoveRight), (-1, InputKey::MoveLeft)] {
                        let from = site.offset(-dx, 0);
                        if best.as_ref().is_none_or(|old| from.y > old.from.y)
                            && let Some(path) = approach(from, key, end)
                        {
                            if !airborne {
                                return Some(path);
                            }
                            best = Some(path);
                            break;
                        }
                    }
                }
                for d in [3, 1, 2] {
                    let rot = (end.rot + d) % 4;
                    for (dx, dy) in std::iter::once((0, 0))
                        .chain(crate::kicks::kick_offsets(end.piece, rot, end.rot))
                    {
                        let from = PieceState {
                            rot,
                            ..site.offset(-dx, -dy)
                        };
                        if best.as_ref().is_none_or(|old| from.y > old.from.y)
                            && !map.collides(&from)
                            && let Some(turn) = map.rotate(self.board, from, end.rot)
                            && turn.state == site
                            && turn.spin == spin
                            && let Some(entry) =
                                approach(from, rotation_key(from.rot, end.rot), end)
                        {
                            if !airborne {
                                return Some(entry);
                            }
                            best = Some(entry);
                        }
                    }
                }
            }
        }
        best
    }
}

impl Search<'_> {
    fn include_landings(&mut self, pose: PieceState, held: bool) {
        for (s, spin) in landings(self.initial.game.board(), pose).iter() {
            self.possible.insert((held, output_key(&s, spin)));
        }
    }

    // A whole-step probe starting on a rounding boundary may stop one
    // row early, or skip an obstruction after a phase-resetting kick.
    // Project those terminals explicitly up to the first successful fall;
    // subsequent heights are inside their rows again.
    fn boundary_landings(&mut self, start: Body) {
        self.include_landings(start.pose, start.held);
        if let Some(p) = self.swap {
            self.include_landings(p, true);
        }
        let mut queue = vec![start];
        let mut seen = HashSet::new();
        let mut extra = HashSet::new();
        let mut i = 0;
        while i < queue.len() {
            let b = queue[i];
            i += 1;
            if !seen.insert(b.projection()) {
                continue;
            }
            let g = &mut self.scratch;
            b.load(g, self.initial.now, false);
            while g.internal_fall(1.0) {}
            let end = g.game.active();
            self.possible.insert((b.held, output_key(&end, b.spin)));
            let below = b.pose.offset(0, -1);
            let skip = b.pose.offset(0, -2);
            if g.game.board().collides_active(&below)
                && !g.game.board().collides_active(&skip)
                && f64::from_bits(b.y).ceil() > height_origin(b.pose.piece) - f64::from(b.pose.y)
            {
                extra.insert(skip);
            }
            immediate(g, self.initial.now, b, None, |next, _| {
                if !next.regular() {
                    queue.push(next);
                }
            });
        }
        for pose in extra {
            self.include_landings(pose, start.held);
        }
    }

    fn record(&mut self, state: PieceState, spin: Spin, used_hold: bool, link: usize, hard: bool) {
        let at = self.links[link].at;
        let key = (used_hold, output_key(&state, spin));
        // The table already holds the settled exits. Only record
        // requested targets when exploring later cuts.
        if at != self.initial.now && !self.possible.contains(&key) {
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
                Action::Charge(pair, n) => {
                    for key in pair.into_iter().rev().cycle().take(n.into()) {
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

    fn complete(&self, now: Time) -> bool {
        self.locks.len() >= self.possible.len()
            && self
                .possible
                .iter()
                .all(|k| self.locks.get(k).is_some_and(|l| l.at <= now))
    }

    // A matching lower bound and a real first-lock witness settle a goal
    // without enumerating the counter combinations that lead to it.
    fn forecast(&mut self, root: Node, out: &mut FirstLockTable) -> Pending {
        let g = self.initial;
        let releases = g.releases();
        let mut pending = Pending::new();
        let mut project = root.body.safe == 0;
        for hold in [false, true] {
            let used = hold || g.game.hold_used();
            let Some(mut envelope) = Envelope::new(
                &g.game,
                g.clock(),
                (g.fall_state(), g.spin),
                g.handling,
                hold,
                self.deadline,
                None,
            ) else {
                continue;
            };
            if project {
                if let Some(openings) =
                    envelope.openings(g.is_20g(true), &releases, &mut out.inputs)
                {
                    for (spin, state, inputs) in openings {
                        out.rows.push(FirstLock {
                            at: g.now,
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
                    project = false;
                }
            }
            let goals = envelope
                .goals()
                .filter(|&(_, beat)| !project || beat != 0)
                .collect::<Vec<_>>();
            for (key, beat) in goals {
                let target = (used, key);
                if self.locks.contains_key(&target) {
                    continue;
                }
                let delay = crate::Duration::from_subframes(beat.into());
                if delay > self.deadline - g.now {
                    continue;
                }
                let start = out.inputs.len();
                if beat != 0
                    && envelope.witness(key, &releases, &mut out.inputs).is_some()
                    && out.verify(g, start, key, used)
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
        let mut pending = if let Some(pending) = direct {
            // A single missing exit often just needs a different sequence
            // of taps between full-speed falls. Try that at the projected
            // cut before building the reverse graph for both branches.
            if self.initial.timing.sdf != 41 && pending.len() == 1 {
                let (&beat, goals) = pending.first_key_value().unwrap();
                if let &[target] = goals.as_slice() {
                    let end = now + crate::Duration::from_subframes(beat.into());
                    self.possible.insert(target);
                    self.until(root, end, Pass::Charged { held: target.0 });
                    if self.complete(end) {
                        return;
                    }
                    self.possible.clear();
                    self.links.truncate(1);
                }
            }
            pending
        } else if regular {
            let pending = self.forecast(root, out);
            if pending.is_empty() {
                return;
            }
            pending
        } else {
            // A rounding-boundary origin can cross a row the geometric
            // graph cannot. Keep every unresolved target from beat one.
            self.boundary_landings(root.body);
            self.instant(now, root);
            self.possible.retain(|k| !self.locks.contains_key(k));
            if self.possible.is_empty() {
                return;
            }
            BTreeMap::new()
        };
        if cuts(now, self.deadline).next().is_none() {
            return;
        }
        let mut graph = reverse::Graph::new(self.initial);
        if regular {
            let reachable = graph.reachable(self.initial);
            pending.retain(|_, keys| {
                keys.retain(|k| reachable.contains(k));
                !keys.is_empty()
            });
        }
        // Unsettled signatures have no earlier witness. Search
        // successive cuts, so the first match is optimal even if
        // the work within a single deadline runs in depth order.
        let mark = self.links.len();
        let at = |beats: u64| Time::from_ticks(now.ticks() + beats * 5);
        let deadline = (self.deadline - now).ticks() / 5;
        let mut beats = 1;
        while beats <= deadline {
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
            // Reuse the reverse labels across a window. A later
            // peak gravity may admit extra paths but cannot rule
            // out a path at an earlier cut.
            let mut window = deadline.min(beats * 2);
            if let Some((&next, _)) = pending.first_key_value() {
                window = window.min(u64::from(next) - 1);
            }
            if beats < u64::from(root.body.safe) {
                window = window.min(u64::from(root.body.safe) - 1);
            }
            let slice = graph.slice(self.initial, &self.possible, at(window));
            while beats <= window && !slice.allows(root.body, beats as usize) {
                beats += 1;
            }
            if beats > window {
                if pending.is_empty() && !self.survives(root.body, at(window), &graph) {
                    return;
                }
                continue;
            }
            let end = at(beats);
            self.until(root, end, Pass::Sample(&slice));
            self.possible.retain(|key| !self.locks.contains_key(key));
            self.links.truncate(mark);
            if !self.possible.is_empty() {
                let exact = graph.slice(self.initial, &self.possible, end);
                if exact.allows(root.body, beats as usize) {
                    self.until(root, end, Pass::Exact(&exact));
                    self.possible.retain(|key| !self.locks.contains_key(key));
                    self.links.truncate(mark);
                }
            }
            if pending.is_empty()
                && !self.possible.is_empty()
                && !self.survives(root.body, end, &graph)
            {
                return;
            }
            beats += 1;
        }
    }

    // A relaxed deadline may stay feasible long after all physical
    // approaches have died. Independently test for *any* live prefix at
    // the horizon, including an uncut flight ending beyond it. No phase,
    // charge or deadline pruning from the attempted witness search applies.
    fn survives(&mut self, root: Body, end: Time, graph: &reverse::Graph) -> bool {
        if end >= self.deadline {
            return false;
        }
        let useful = graph.productive(&self.possible);
        let mut seen = HashSet::new();
        let mut stack = vec![(self.initial.now, self.initial.gravity, root)];
        while let Some((now, gravity, b)) = stack.pop() {
            if !seen.insert((now, b.key())) || !useful(b) {
                continue;
            }
            if now >= end {
                return true;
            }
            let g = &mut self.scratch;
            g.gravity = gravity;
            immediate(g, now, b, self.swap, |next, _| {
                if !seen.contains(&(now, next.key())) {
                    stack.push((now, gravity, next));
                }
            });
            let room = graph.clearance(b);
            for t in cuts(now, self.deadline) {
                let mut next_g = gravity;
                if t.ticks().is_multiple_of(50) {
                    crate::rules::finish_gravity_frame(&mut next_g, t.logic_frame_floor());
                }
                for soft in [true, false] {
                    b.load(g, now, soft);
                    if g.advance_motion(t, room) {
                        if t > end {
                            while g.internal_fall(1.0) {}
                            if self
                                .possible
                                .contains(&(b.held, output_key(&g.game.active(), g.spin)))
                            {
                                return true;
                            }
                        }
                    } else {
                        let child = Body::read(g, b.held);
                        if useful(child) {
                            stack.push((t, next_g, child));
                        }
                    }
                }
            }
        }
        false
    }

    fn until(&mut self, root: Node, end: Time, pass: Pass) {
        let sample = !matches!(pass, Pass::Exact(_));
        let allows = |b: Body, remaining| match pass {
            Pass::Charged { held } => b.held == held,
            Pass::Sample(s) | Pass::Exact(s) => s.allows(b, remaining),
        };
        let start = self.initial.now;
        let last = ((end - start).ticks() / 5) as usize;
        let mut layers = Vec::with_capacity(last + 1);
        let mut gravity = self.initial.gravity;
        for i in 0..=last {
            let t = Time::from_ticks(start.ticks() + 5 * i as u64);
            if i != 0 && t.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut gravity, t.logic_frame_floor());
            }
            layers.push((
                t,
                gravity,
                Layer {
                    sample,
                    ..Layer::default()
                },
            ));
        }
        layers[0].2.queue.push(root);
        layers[0].2.seen.insert(root.body.key());
        let mut terminal = HashSet::new();
        let mut cursor = 0;
        loop {
            let (now, gravity, layer) = &mut layers[cursor];
            let Some(node) = layer.queue.pop() else {
                if cursor == 0 {
                    break;
                }
                cursor -= 1;
                continue;
            };
            let now = *now;
            self.scratch.gravity = *gravity;
            if now == end {
                self.drop(now, node);
                if self.complete(now) {
                    return;
                }
            }
            let here = cursor;
            // Hold replaces the pose, phase and all piece counters. If
            // every useful exit here requires Hold, earlier taps at this
            // same timestamp cannot change the replacement.
            let must_hold = !node.body.held
                && match pass {
                    Pass::Charged { held } => held,
                    Pass::Sample(s) | Pass::Exact(s) => s.hold_only[last - here],
                };
            let mut push = |body: Body, action| {
                if must_hold && !body.held || !allows(body, last - here) {
                    return;
                }
                if here == last && !terminal.insert(body.projection()) {
                    return;
                }
                layer.insert(
                    body,
                    Link {
                        at: now,
                        parent: node.link,
                        action,
                    },
                    &mut self.links,
                );
            };
            immediate(&mut self.scratch, now, node.body, self.swap, &mut push);
            if must_hold {
                continue;
            }
            if sample && here != last && node.body.turns < 63 {
                charge(&mut self.scratch, now, node.body, &mut push);
            }
            let (room, until, drops): (_, _, &[bool]) = match pass {
                Pass::Charged { .. } => {
                    if node.body.turns < 63 || here == last {
                        continue;
                    }
                    (None, now + crate::Duration::from_subframes(1), &[true])
                }
                Pass::Sample(s) | Pass::Exact(s) => {
                    (s.graph.clearance(node.body), end, &[false, true])
                }
            };
            for t in cuts(now, until) {
                let next = ((t - start).ticks() / 5) as usize;
                for &soft in drops {
                    let g = &mut self.scratch;
                    node.body.load(g, now, soft);
                    let via = Link {
                        parent: node.link,
                        at: t,
                        action: Action::Wait { soft },
                    };
                    if g.advance_motion(t, room) {
                        while g.internal_fall(1.0) {}
                        let p = g.game.active();
                        let s = g.spin;
                        let key = (node.body.held, output_key(&p, s));
                        if self.possible.contains(&key) && !self.locks.contains_key(&key) {
                            self.links.push(via);
                            self.record(p, s, node.body.held, self.links.len() - 1, false);
                            if self.complete(end) {
                                return;
                            }
                        }
                    } else {
                        let b = Body::read(g, node.body.held);
                        if !allows(b, last - next) {
                            continue;
                        }
                        if next == last && (b.safe != 0 || !terminal.insert(b.projection())) {
                            continue;
                        }
                        layers[next].2.insert(b, via, &mut self.links);
                        cursor = next;
                    }
                }
            }
        }
    }

    fn drop(&mut self, now: Time, node: Node) {
        let g = &mut self.scratch;
        node.body.load(g, now, false);
        while g.internal_fall(1.0) {}
        let pose = g.game.active();
        self.record(pose, node.body.spin, node.body.held, node.link, true);
    }

    // For a hard drop at the current cut, counters are unobservable. Only
    // this terminal projection merges different physical approaches.
    fn instant(&mut self, now: Time, root: Node) {
        if root.body.safe != 0 {
            return;
        }
        let mut seen = HashSet::from([root.body.projection()]);
        let mut queue = vec![root];
        let mark = self.links.len();
        let mut i = 0;
        while i < queue.len() {
            let node = queue[i];
            i += 1;
            self.drop(now, node);
            immediate(
                &mut self.scratch,
                now,
                node.body,
                self.swap,
                |body, action| {
                    if seen.insert(body.projection()) {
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

// A horizontal kick and its inverse can charge even at a wall. The
// first pair accounts for any phase reset, Spin and lock delay.
fn charge(g: &mut RealtimeGame, now: Time, b: Body, mut emit: impl FnMut(Body, Action)) {
    if let Some((rot, pair)) = crate::movegen::timed::charge_pair(g.game.board(), b.pose, true) {
        b.load(g, now, false);
        g.rotate_to(rot);
        g.rotate_to(b.pose.rot);
        let after = Body::read(g, b.held);
        for n in [16u8, 32, 48, 64] {
            let mut next = after;
            next.turns = (b.turns + n).min(63);
            next.total = (b.total + n).min(31);
            next.resets = super::MAX_LOCK_RESETS;
            emit(next, Action::Charge(pair, n));
        }
    }
}

fn immediate(
    g: &mut RealtimeGame,
    now: Time,
    b: Body,
    swap: Option<PieceState>,
    mut emit: impl FnMut(Body, Action),
) {
    use InputKey::*;
    for (delta, key) in [(1, RotateCw), (3, RotateCcw), (2, Rotate180)] {
        b.load(g, now, false);
        if g.rotate_to((b.pose.rot + delta) % 4) {
            emit(Body::read(g, b.held), Action::Tap(key));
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
        for (dir, key) in [
            (HorizontalDirection::Left, MoveLeft),
            (HorizontalDirection::Right, MoveRight),
        ] {
            b.load(g, now, soft);
            if g.shift_once(dir) {
                emit(Body::read(g, b.held), action(key));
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
