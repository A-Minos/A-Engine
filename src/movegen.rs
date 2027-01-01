//! Path-aware placement enumeration with spin classification.
//!
//! Every reachable resting position is found via BFS over the input
//! graph (shift, rotate CW/CCW/180, soft drop). The last action that
//! produced the resting position decides spin status, so the same
//! final cells can appear twice (spin and non-spin) — they are
//! different moves under All-Mini+ and must not be merged.

use std::collections::HashMap;

#[cfg(feature = "test-utils")]
use std::cell::Cell;

use crate::attack::Spin;
use crate::board::Board;
use crate::game::{Game, LegalMove};
use crate::kicks::kick_offsets;
use crate::movement::{Rotation, fall, grants_full_override, rotate, rotate_with, shift};
use crate::piece::{Piece, PieceState};
use crate::realtime::InputKey;

#[cfg(feature = "test-utils")]
thread_local! {
    static PLACEMENTS_FROM_CALLS: Cell<usize> = const { Cell::new(0) };
}

#[cfg(feature = "test-utils")]
pub fn reset_placements_from_call_count() {
    PLACEMENTS_FROM_CALLS.set(0);
}

#[cfg(feature = "test-utils")]
pub fn placements_from_call_count() -> usize {
    PLACEMENTS_FROM_CALLS.get()
}

/// One legal placement: where the piece rests and how that affects rules.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Placement {
    pub state: PieceState,
    pub spin: Spin,
    /// Number of inputs on the shortest path (for speed cost models).
    pub steps: u32,
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InputPath {
    pub keys: Vec<InputKey>,
    /// Integer pose after each corresponding key, including hold and hard drop.
    /// Soft-drop poses are row-crossing waypoints, not timed key presses.
    pub states: Vec<PieceState>,
}

/// Discrete BFS allows one-row falls on demand. Timed route recovery
/// tracks movement and rotation resets separately: accelerated gravity
/// can force a lock before the next input on a geometric path.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Visit {
    steps: u32,
    /// Spin verdict decided AT ROTATION TIME and carried unchanged, the
    /// way `tetrio.js` stores it in the piece flags. A translation or
    /// row-crossing fall clears it; a terminal hard drop does not.
    verdict: Spin,
}

impl Visit {
    fn after_input(self, verdict: Spin) -> Self {
        Self {
            steps: self.steps + 1,
            verdict,
        }
    }

    fn after_fall(self) -> Self {
        Self {
            steps: self.steps + 1,
            verdict: Spin::None,
        }
    }
}

fn drop_y(board: &Board, s: &PieceState) -> i8 {
    let mut y = s.y;
    while !board.collides_active(&PieceState { y: y - 1, ..*s }) {
        y -= 1;
    }
    y
}

/// Fixed-size encoding of a BFS node, replacing the per-call HashMap.
///
/// Conservative domains (asserted at index time, exercised by the full
/// regression corpus): rot 0..4, x -8..=16, y -8..=48, verdict 0..2.
const NODE_X_N: usize = 25;
const NODE_Y_N: usize = 57;
const NODE_X_OFF: i8 = 8;
const NODE_Y_OFF: i8 = 8;
const VERDICT_N: usize = 3;
/// Conservative per-piece output bound: every output is emitted by at least one encoded BFS node.
pub const MAX_PLACEMENTS_PER_PIECE: usize = 4 * NODE_X_N * NODE_Y_N * VERDICT_N;
const NODE_COUNT: usize = MAX_PLACEMENTS_PER_PIECE;

// Legal origins run from x=-2 to x=8. Leave two collision columns
// on either side for the widest SRS kick.
const MAP_X_OFF: i8 = 4;
const MAP_WIDTH: usize = 16;

/// Legal origin heights for this piece, indexed by rotation and origin x.
/// A bit at y + NODE_Y_OFF means all four active cells are in rows 0..39
/// and avoid both concrete terrain and unresolved garbage.
pub(crate) struct CollisionMap {
    legal: [[u64; MAP_WIDTH]; 4],
}

// A bit at y + NODE_Y_OFF means some downward kick crosses the
// boundary from row y to y-1. A two-row kick crosses both boundaries.
#[derive(Clone, Copy, Default)]
pub(crate) struct DownKicks(u64);

impl DownKicks {
    pub(crate) fn highest(self) -> i8 {
        (u64::BITS - self.0.leading_zeros()) as i8 - NODE_Y_OFF - 1
    }

    pub(crate) fn covers(self, from: i8, to: i8) -> bool {
        let through = |y: i8| 2u64 << (y + NODE_Y_OFF);
        (through(from) - through(to)) & !self.0 == 0
    }
}

impl CollisionMap {
    pub(crate) fn new(board: &Board, piece: Piece) -> Self {
        // Row 39 blocks active cells. Zero padding covers the walls
        // for all bounding boxes, including the vertical I at x = -2.
        let mut free = [0u64; 16];
        let known = ((1u64 << 39) - 1) & !board.unknown_garbage_rows;
        for (x, &col) in board.cols.iter().enumerate() {
            free[x + 2] = known & !col;
        }
        // Specialize the four shapes so adjacent columns share loads and
        // each cell offset becomes a constant vector shift.
        #[inline(always)]
        fn plane(free: &[u64; 16], piece: Piece, rot: u8) -> [u64; MAP_WIDTH] {
            let [a, b, c, d] = piece.cells(rot);
            let mut columns = [0; MAP_WIDTH];
            for x in 0..12 {
                let at = |(dx, dy): (i8, i8)| free[x + dx as usize] << (NODE_Y_OFF - dy);
                columns[x + MAP_X_OFF as usize - 2] = at(a) & at(b) & at(c) & at(d);
            }
            columns
        }
        #[inline(always)]
        fn build(free: &[u64; 16], p: Piece) -> CollisionMap {
            CollisionMap {
                legal: [
                    plane(free, p, 0),
                    plane(free, p, 1),
                    plane(free, p, 2),
                    plane(free, p, 3),
                ],
            }
        }
        match piece {
            Piece::I => build(&free, Piece::I),
            Piece::O => build(&free, Piece::O),
            Piece::T => build(&free, Piece::T),
            Piece::L => build(&free, Piece::L),
            Piece::J => build(&free, Piece::J),
            Piece::S => build(&free, Piece::S),
            Piece::Z => build(&free, Piece::Z),
        }
    }

    pub(crate) fn collides(&self, state: &PieceState) -> bool {
        let xi = i32::from(state.x) + i32::from(MAP_X_OFF);
        let yi = i32::from(state.y) + i32::from(NODE_Y_OFF);
        if !(0..MAP_WIDTH as i32).contains(&xi) || !(0..NODE_Y_N as i32).contains(&yi) {
            return true;
        }
        self.legal[state.rot as usize][xi as usize] & (1u64 << yi) == 0
    }

    #[inline(always)]
    pub(crate) fn rotate(&self, board: &Board, s: PieceState, to: u8) -> Option<Rotation> {
        rotate_with(board, s, to, s.y, |p| self.collides(p))
    }

    pub(crate) fn lowest_origin(&self) -> i8 {
        let rows = self
            .legal
            .iter()
            .flatten()
            .fold(0u64, |all, &column| all | column);
        rows.trailing_zeros() as i8 - NODE_Y_OFF
    }

    // Source heights for every kick out of one column. Each turn
    // removes a source as soon as an earlier SRS test succeeds.
    #[inline(always)]
    fn column_kicks(&self, piece: Piece, x: usize, mut visit: impl FnMut(i8, i8, u64)) {
        #[inline(always)]
        fn pair(
            map: &CollisionMap,
            piece: Piece,
            from: u8,
            to: u8,
            x: usize,
            visit: &mut impl FnMut(i8, i8, u64),
        ) {
            let source = &map.legal[from as usize];
            let target = &map.legal[to as usize];
            let mut left = source[x] & !target[x];
            for (dx, dy) in kick_offsets(piece, from, to) {
                let dest = target[(x as i8 + dx) as usize];
                let hits = if dy < 0 { dest << -dy } else { dest >> dy };
                visit(dx, dy, left & hits);
                left &= !hits;
            }
        }
        // Constant turn pairs let LLVM fold all the offsets into shifts.
        macro_rules! scan {
            ($p:expr, $($from:literal),*) => {
                $({
                    let [cw, ccw, half] = rotation_targets($from);
                    pair(self, $p, $from, cw, x, &mut visit);
                    pair(self, $p, $from, ccw, x, &mut visit);
                    pair(self, $p, $from, half, x, &mut visit);
                })*
            };
        }
        match piece {
            Piece::O => {}
            Piece::I => {
                scan!(Piece::I, 0, 1, 2, 3);
            }
            // All other pieces use the same JLSTZ offsets.
            _ => {
                scan!(Piece::J, 0, 1, 2, 3);
            }
        }
    }

    #[inline(always)]
    fn vertical_kicks(&self, piece: Piece, mut visit: impl FnMut(i8, u64)) {
        for x in 2..MAP_WIDTH - 2 {
            self.column_kicks(piece, x, |_, dy, rows| {
                if dy != 0 {
                    visit(dy, rows);
                }
            });
        }
    }

    pub(crate) fn down_kicks(&self, spawn: PieceState) -> DownKicks {
        let mut down = 0;
        let mut double = 0;
        self.vertical_kicks(spawn.piece, |dy, origins| {
            if dy < 0 {
                down |= origins;
            }
            if dy == -2 {
                double |= origins;
            }
        });
        // From the row just under spawn a two-row kick can rise one
        // row above it. In open air even wall turns stay on their row.
        let reachable = (1u64 << (spawn.y + 1 + NODE_Y_OFF + 1)) - 1;
        DownKicks((down & reachable) | ((double & reachable) >> 1))
    }

    // At one timestamp a change of row must be a kick or a slam to
    // support from above. Account for the other SRS origin of I/S/Z.
    pub(crate) fn needs_fall(&self, spawn: PieceState, goal: PieceState) -> bool {
        let mut rows = 1u64 << (goal.y + NODE_Y_OFF);
        if goal.rot == 0 && matches!(goal.piece, Piece::I | Piece::S | Piece::Z) {
            rows |= rows << 1;
        }
        if rows & (1u64 << (spawn.y + NODE_Y_OFF)) != 0
            || self
                .legal
                .iter()
                .flatten()
                .any(|&v| rows & v & !(v << 1) & (v >> 1) != 0)
        {
            return false;
        }
        let mut entries = 0;
        self.vertical_kicks(spawn.piece, |dy, origins| {
            entries |= if dy < 0 {
                origins >> -dy
            } else {
                origins << dy
            };
        });
        rows & entries == 0
    }

    // The top of each buried ray is legal with an obstruction immediately
    // above. Exclude the upper edge of the playfield.
    pub(crate) fn highest_buried(&self, spawn: PieceState) -> i8 {
        let hidden = self
            .legal
            .iter()
            .flatten()
            .fold(0, |all, &v| all | (v & !(v >> 1)));
        let below = (1u64 << (spawn.y + NODE_Y_OFF)) - 1;
        (u64::BITS - (hidden & below).leading_zeros()) as i8 - NODE_Y_OFF - 1
    }

    // The highest origin that hard drops onto this support is just
    // below the first obstruction in the same column and orientation.
    pub(crate) fn highest_entry(&self, state: PieceState) -> i8 {
        let valid = self.legal[state.rot as usize][(state.x + MAP_X_OFF) as usize];
        let above = u64::MAX << (state.y + NODE_Y_OFF);
        (above & !valid).trailing_zeros() as i8 - 1 - NODE_Y_OFF
    }

    pub(crate) fn drop_y(&self, state: &PieceState) -> i8 {
        // The BFS only drops legal poses. The highest illegal origin
        // below this one is the obstacle immediately under its landing;
        // do not jump through an overhang into a lower free interval.
        let heights = self.legal[state.rot as usize][(state.x + MAP_X_OFF) as usize];
        let below = (1u64 << (state.y + NODE_Y_OFF)) - 1;
        let blocked = !heights & below;
        (u64::BITS - blocked.leading_zeros()) as i8 - NODE_Y_OFF
    }
}

/// Unit-cost BFS discovers each node by a shortest path on first insertion.
/// Packed bits avoid clearing a u16 distance for every possible node.
pub(crate) struct NodeSet([u64; NODE_COUNT.div_ceil(64)]);

impl NodeSet {
    pub(crate) fn new() -> Self {
        Self([0; NODE_COUNT.div_ceil(64)])
    }

    pub(crate) fn insert(&mut self, index: usize) -> bool {
        let bit = 1u64 << (index % 64);
        let word = &mut self.0[index / 64];
        let fresh = *word & bit == 0;
        *word |= bit;
        fresh
    }
}

fn node_index(rot: u8, x: i8, y: i8, verdict: Spin) -> usize {
    let xi = i32::from(x) + i32::from(NODE_X_OFF);
    let yi = i32::from(y) + i32::from(NODE_Y_OFF);
    assert!(
        (0..NODE_X_N as i32).contains(&xi) && (0..NODE_Y_N as i32).contains(&yi),
        "movegen node outside encoded domain: rot={rot} x={x} y={y}"
    );
    (((usize::from(rot) * NODE_X_N) + xi as usize) * NODE_Y_N + yi as usize) * VERDICT_N
        + verdict as usize
}
#[derive(Clone, Copy)]
struct Predecessor {
    previous: usize,
    input: InputKey,
    state: PieceState,
}

fn node_index_for(state: PieceState, visit: Visit) -> usize {
    node_index(state.rot, state.x, state.y, visit.verdict)
}

/// Resting cells in lexicographic order, then the full Spin class.
pub(crate) type OutputKey = (u32, Spin);

pub(crate) fn output_key(s: &PieceState, spin: Spin) -> OutputKey {
    // Number cells down each 40-row column. A translation changes only
    // the first index; the three offsets from it fit in seven bits each
    // (a 4×4 box spans at most 3×40 + 3). Sorting these keys therefore
    // gives the same order as sorting four (x, y) pairs and then Spin.
    const SHAPES: [[i32; 4]; 7] = {
        let mut keys = [[0; 4]; 7];
        let mut i = 0;
        while i < 4 * crate::PIECES.len() {
            let cells = crate::PIECES[i / 4].cells((i % 4) as u8);
            let mut mask = 0u128;
            let mut j = 0;
            while j < cells.len() {
                let (x, y) = cells[j];
                mask |= 1 << (40 * x + y);
                j += 1;
            }
            let first = mask.trailing_zeros();
            let mut key = first as i32;
            mask &= mask - 1;
            while mask != 0 {
                key = (key << 7) | (mask.trailing_zeros() - first) as i32;
                mask &= mask - 1;
            }
            keys[i / 4][i % 4] = key;
            i += 1;
        }
        keys
    };
    let origin = 40 * i32::from(s.x) + i32::from(s.y);
    let key = SHAPES[s.piece.index()][s.rot as usize] + (origin << 21);
    (key as u32, spin)
}

#[cfg(test)]
fn cells_key(mut cells: [(i8, i8); 4]) -> [(i8, i8); 4] {
    cells.sort_unstable();
    cells
}

/// Enumerate every reachable resting placement for `piece` on `board`.
pub fn placements(board: &Board, piece: Piece) -> Vec<Placement> {
    placements_from(board, piece.spawn())
}

/// Enumerate placements starting from an explicit spawn pose.
///
/// A Clutch Clear lifts the piece above a blocked spawn, so the search
/// has to start from the lifted pose — otherwise a rescued piece has no
/// legal moves and the rescue is meaningless.
pub fn placements_from(board: &Board, spawn: PieceState) -> Vec<Placement> {
    #[cfg(feature = "test-utils")]
    PLACEMENTS_FROM_CALLS.set(PLACEMENTS_FROM_CALLS.get() + 1);
    if board.collides_active(&spawn) {
        return Vec::new();
    }

    with_steps(board, spawn, landings(board, spawn).len())
}

pub(crate) fn with_steps(board: &Board, spawn: PieceState, count: usize) -> Vec<Placement> {
    let collisions = CollisionMap::new(board, spawn.piece);
    // In open air, horizontal and rotation inputs see the same walls as
    // on an empty board. If even the longest shortest input prefix stays
    // above the terrain, all direct drops keep their exact costs and ties.
    if spawn == spawn.piece.spawn() {
        use std::sync::LazyLock;
        static OPEN: LazyLock<[Vec<Placement>; 7]> = LazyLock::new(|| {
            let empty = Board::default();
            crate::PIECES.map(|piece| {
                shortest_placements(
                    &empty,
                    piece.spawn(),
                    &CollisionMap::new(&empty, piece),
                    None,
                )
            })
        });
        let open = &OPEN[spawn.piece.index()];
        if count == open.len() {
            let occupied = board
                .cols
                .iter()
                .fold(board.unknown_garbage_rows, |a, b| a | b);
            let gap = i32::from(spawn.y) - (64 - occupied.leading_zeros()) as i32;
            if open.iter().all(|p| p.steps as i32 <= gap) {
                let mut out = open.clone();
                for p in &mut out {
                    p.state.y = collisions.drop_y(&PieceState {
                        y: spawn.y,
                        ..p.state
                    });
                }
                out.sort_unstable_by_key(|p| output_key(&p.state, p.spin));
                return out;
            }
        }
    }
    shortest_placements(board, spawn, &collisions, Some(count))
}

// Unit-cost search preserves the original canonical pose and input distance.
// The bit-parallel set lets us stop as soon as all outcomes have a witness.
fn shortest_placements(
    board: &Board,
    spawn: PieceState,
    collisions: &CollisionMap,
    count: Option<usize>,
) -> Vec<Placement> {
    let mut seen = NodeSet::new();
    let mut projected = NodeSet::new();
    let mut queue: Vec<(PieceState, Visit)> = Vec::with_capacity(512);
    let mut out: Vec<(OutputKey, Placement)> = Vec::with_capacity(48);

    let start = Visit {
        steps: 0,
        verdict: Spin::None,
    };
    seen.insert(node_index(spawn.rot, spawn.x, spawn.y, start.verdict));
    queue.push((spawn, start));

    let mut head = 0;
    while head < queue.len() {
        let (s, v) = queue[head];
        head += 1;
        // Resting position: record a placement keyed by cells and spin.
        //
        // The terminal drop here is a HARD DROP, which does not clear the
        // rotation state: `tetrio.js` clears `ROTATION_ALL` only on
        // gravity/soft-drop crossing a row and on a successful horizontal
        // shift, while `Harddrop` goes through `_InternalFall` and skips
        // that clear. Cancelling it here would lose every rotate-then-
        // harddrop spin, which is how most T-spins are actually played.
        let rest_y = collisions.drop_y(&s);
        let rested = PieceState { y: rest_y, ..s };
        let spin = v.verdict;
        // Many air poses project to the same resting pose. BFS visits
        // them in nondecreasing path length, so the first projection is
        // already shortest. Only dedup equivalent rotations by cells
        // once per resting pose, not once per visited air pose.
        if projected.insert(node_index(rested.rot, rested.x, rested.y, spin)) {
            let key = output_key(&rested, spin);
            let cand = Placement {
                state: rested,
                spin,
                steps: v.steps + 1, // hard drop
            };
            if !out.iter().any(|(k, _)| *k == key) {
                out.push((key, cand));
                if count == Some(out.len()) {
                    break;
                }
            }
        }

        let mut push = |ns: PieceState, nv: Visit| {
            let index = node_index(ns.rot, ns.x, ns.y, nv.verdict);
            if seen.insert(index) {
                queue.push((ns, nv));
            }
        };
        // Horizontal shifts.
        for dx in [-1i8, 1] {
            let ns = s.offset(dx, 0);
            if !collisions.collides(&ns) {
                push(ns, v.after_input(Spin::None));
            }
        }
        // `Fall` exposes each crossed row (`tetrio.pretty.js`
        // 28215-28220), and `_InternalShift` acts at the current height
        // (29612-29614), so a one-row fall must remain an expandable node.
        let ns = s.offset(0, -1);
        if !collisions.collides(&ns) {
            push(ns, v.after_fall());
        }
        // Rotations with kicks.
        for to in rotation_targets(s.rot) {
            if let Some(turn) = collisions.rotate(board, s, to) {
                push(turn.state, v.after_input(turn.spin));
            }
        }
    }

    // Deterministic order: the dedup key defines an order that is a
    // property of the board alone, independent of thread or hash seed.
    out.sort_unstable_by_key(|(key, _)| *key);
    out.into_iter().map(|(_, p)| p).collect()
}
/// Reconstruct one shortest legal input sequence for a canonical move.
/// Soft-drop entries represent one crossed row; live timing remains the
/// emitter's responsibility.
pub fn input_path(game: &Game, mv: LegalMove) -> Option<InputPath> {
    game.validate_move(mv, game.time()).ok()?;
    let board = game.board();
    let spawn = game.branch_start(mv.uses_hold())?;
    let mut prefix = Vec::new();
    let mut prefix_states = Vec::new();
    if mv.uses_hold() {
        prefix.push(InputKey::Hold);
        prefix_states.push(spawn);
    }
    if board.collides_active(&spawn) {
        return None;
    }
    let target = mv.placement();
    let target_key = output_key(&target.state, target.spin);
    let start = Visit {
        steps: 0,
        verdict: Spin::None,
    };
    let start_index = node_index_for(spawn, start);
    let mut seen = [u16::MAX; NODE_COUNT];
    let mut predecessors: [Option<Predecessor>; NODE_COUNT] = [None; NODE_COUNT];
    let mut queue = Vec::with_capacity(512);
    seen[start_index] = 0;
    queue.push((spawn, start));

    let mut head = 0;
    while head < queue.len() {
        let (state, visit) = queue[head];
        head += 1;
        let rested = PieceState {
            y: drop_y(board, &state),
            ..state
        };
        if output_key(&rested, visit.verdict) == target_key {
            let mut node = node_index_for(state, visit);
            let mut reversed = vec![InputKey::HardDrop];
            let mut states = vec![rested];
            while node != start_index {
                let predecessor = predecessors[node]?;
                states.push(predecessor.state);
                reversed.push(predecessor.input);
                node = predecessor.previous;
            }
            reversed.reverse();
            states.reverse();
            prefix.extend(reversed);
            prefix_states.extend(states);
            return Some(InputPath {
                keys: prefix,
                states: prefix_states,
            });
        }

        let current = node_index_for(state, visit);
        let mut push = |next: PieceState, next_visit: Visit, input: InputKey| {
            let index = node_index_for(next, next_visit);
            if seen[index] > next_visit.steps as u16 {
                seen[index] = next_visit.steps as u16;
                predecessors[index] = Some(Predecessor {
                    previous: current,
                    input,
                    state: next,
                });
                queue.push((next, next_visit));
            }
        };
        if let Some(next) = shift(board, state, -1) {
            push(next, visit.after_input(Spin::None), InputKey::MoveLeft);
        }
        if let Some(next) = shift(board, state, 1) {
            push(next, visit.after_input(Spin::None), InputKey::MoveRight);
        }
        if let Some(next) = fall(board, state) {
            push(next, visit.after_fall(), InputKey::SoftDrop);
        }
        for to in rotation_targets(state.rot) {
            if let Some(rotation) = rotate(board, state, to) {
                let input = match (to + 4 - state.rot) % 4 {
                    1 => InputKey::RotateCw,
                    2 => InputKey::Rotate180,
                    3 => InputKey::RotateCcw,
                    _ => unreachable!("rotation target differs from source"),
                };
                push(rotation.state, visit.after_input(rotation.spin), input);
            }
        }
    }
    None
}

/// Exact symbolic placement enumeration for a board containing unresolved
/// garbage rows. Each queued state carries one sound product set of possible
/// holes. Incomparable sets stay separate; only a true superset subsumes
/// another state, so the search neither fabricates nor omits legal geometry
/// and never enumerates concrete worlds or consumes chance state.
pub(crate) fn conservative_placements_from(board: &Board, spawn: PieceState) -> Vec<Placement> {
    debug_assert_ne!(board.unknown_garbage_rows, 0);
    let piece = spawn.piece;
    let Some(start_holes) = constrain_holes(board, &spawn, initial_holes(board)) else {
        return Vec::new();
    };

    let mut seen_holes = HashMap::<usize, Vec<[u16; 40]>>::new();
    let mut queue: Vec<(PieceState, Visit, [u16; 40])> = Vec::with_capacity(512);
    let mut out: Vec<(OutputKey, Placement)> = Vec::with_capacity(96);
    let start = Visit {
        steps: 0,
        verdict: Spin::None,
    };
    let start_index = node_index(spawn.rot, spawn.x, spawn.y, start.verdict);
    seen_holes.insert(start_index, vec![start_holes]);
    queue.push((spawn, start, start_holes));

    let mut head = 0;
    while head < queue.len() {
        let (state, visit, holes) = queue[head];
        head += 1;
        if possibly_resting(board, &state, &holes) {
            let key = output_key(&state, visit.verdict);
            let candidate = Placement {
                state,
                spin: visit.verdict,
                steps: visit.steps + 1,
            };
            if let Some(existing) = out.iter_mut().find(|(existing, _)| *existing == key) {
                if candidate.steps < existing.1.steps {
                    existing.1 = candidate;
                }
            } else {
                out.push((key, candidate));
            }
        }

        let mut enqueue = |next: PieceState, next_visit: Visit, next_holes: [u16; 40]| {
            let index = node_index(next.rot, next.x, next.y, next_visit.verdict);
            if !insert_hole_constraints(seen_holes.entry(index).or_default(), next_holes) {
                return;
            }
            queue.push((next, next_visit, next_holes));
        };
        for dx in [-1_i8, 1] {
            let next = state.offset(dx, 0);
            if let Some(next_holes) = constrain_holes(board, &next, holes) {
                enqueue(next, visit.after_input(Spin::None), next_holes);
            }
        }
        let next = state.offset(0, -1);
        if let Some(next_holes) = constrain_holes(board, &next, holes) {
            enqueue(next, visit.after_fall(), next_holes);
        }
        for to in rotation_targets(state.rot) {
            let attempt = PieceState { rot: to, ..state };
            let mut unresolved = vec![holes];
            for (test_index, next) in std::iter::once(attempt)
                .chain(kick_offsets(piece, state.rot, to).map(|(dx, dy)| attempt.offset(dx, dy)))
                .enumerate()
            {
                let mut still_colliding = Vec::new();
                for branch in std::mem::take(&mut unresolved) {
                    if let Some(next_holes) = constrain_holes(board, &next, branch) {
                        for (verdict, verdict_holes) in symbolic_rotation_verdicts(
                            board,
                            &next,
                            test_index as u8 + 1,
                            next_holes,
                        ) {
                            enqueue(next, visit.after_input(verdict), verdict_holes);
                        }
                    }
                    for failed in colliding_hole_constraints(board, &next, branch) {
                        insert_hole_constraints(&mut still_colliding, failed);
                    }
                }
                unresolved = still_colliding;
                if unresolved.is_empty() {
                    break;
                }
            }
        }
    }

    out.sort_unstable_by_key(|(key, _)| *key);
    out.into_iter().map(|(_, placement)| placement).collect()
}

fn initial_holes(board: &Board) -> [u16; 40] {
    std::array::from_fn(|row| {
        if board.unknown_garbage_rows >> row & 1 == 1 {
            0b11_1111_1111
        } else {
            0
        }
    })
}

fn constrain_holes(board: &Board, state: &PieceState, mut holes: [u16; 40]) -> Option<[u16; 40]> {
    for (x, y) in state.cells() {
        if !(0..10).contains(&x) || !(0..39).contains(&y) || board.cols[x as usize] >> y & 1 == 1 {
            return None;
        }
        if board.unknown_garbage_at(y) {
            let required = 1_u16 << x;
            if holes[y as usize] & required == 0 {
                return None;
            }
            holes[y as usize] = required;
        }
    }
    Some(holes)
}

fn colliding_hole_constraints(
    board: &Board,
    state: &PieceState,
    holes: [u16; 40],
) -> Vec<[u16; 40]> {
    let mut required_holes = [None; 40];
    for (x, y) in state.cells() {
        if !(0..10).contains(&x) || !(0..39).contains(&y) || board.cols[x as usize] >> y & 1 == 1 {
            return vec![holes];
        }
        if board.unknown_garbage_at(y) {
            let required = &mut required_holes[y as usize];
            if required.is_some_and(|existing| existing != x) {
                return vec![holes];
            }
            *required = Some(x);
        }
    }

    let mut collisions = Vec::new();
    for (row, required) in required_holes.into_iter().enumerate() {
        let Some(required) = required else {
            continue;
        };
        let mut branch = holes;
        branch[row] &= !(1_u16 << required);
        if branch[row] != 0 {
            insert_hole_constraints(&mut collisions, branch);
        }
    }
    collisions
}

fn insert_hole_constraints(states: &mut Vec<[u16; 40]>, candidate: [u16; 40]) -> bool {
    if states
        .iter()
        .any(|known| hole_constraints_subsume(known, &candidate))
    {
        return false;
    }
    states.retain(|known| !hole_constraints_subsume(&candidate, known));
    states.push(candidate);
    true
}

fn symbolic_rotation_verdicts(
    board: &Board,
    state: &PieceState,
    test: u8,
    holes: [u16; 40],
) -> Vec<(Spin, [u16; 40])> {
    let mut verdicts = Vec::new();
    if let Some(falling) = constrain_holes(board, &state.offset(0, -1), holes) {
        insert_spin_constraints(&mut verdicts, Spin::None, falling);
    }
    for resting in colliding_hole_constraints(board, &state.offset(0, -1), holes) {
        if state.piece == Piece::T {
            for (corners, branch) in symbolic_t_corners(board, state, resting) {
                let filled = corners.count_ones();
                if filled >= 3 {
                    let facing = match state.rot {
                        0 => corners & 0b0011 == 0b0011,
                        1 => corners & 0b0110 == 0b0110,
                        2 => corners & 0b1100 == 0b1100,
                        _ => corners & 0b1001 == 0b1001,
                    };
                    let verdict = if facing || grants_full_override(test) {
                        Spin::Full
                    } else {
                        Spin::Mini
                    };
                    insert_spin_constraints(&mut verdicts, verdict, branch);
                } else {
                    insert_immobility_verdicts(board, state, branch, &mut verdicts);
                }
            }
        } else {
            insert_immobility_verdicts(board, state, resting, &mut verdicts);
        }
    }
    verdicts
}

fn symbolic_t_corners(board: &Board, state: &PieceState, holes: [u16; 40]) -> Vec<(u8, [u16; 40])> {
    let center_x = state.x + 1;
    let center_y = state.y + 1;
    let corners = [(-1, 1), (1, 1), (1, -1), (-1, -1)];
    let mut branches = vec![(0_u8, holes)];
    for (index, (dx, dy)) in corners.into_iter().enumerate() {
        let mut next = Vec::new();
        for (occupied, branch) in std::mem::take(&mut branches) {
            let (filled, empty) =
                split_terrain_occupied(board, center_x + dx, center_y + dy, branch);
            if let Some(filled) = filled {
                next.push((occupied | (1 << index), filled));
            }
            if let Some(empty) = empty {
                next.push((occupied, empty));
            }
        }
        branches = next;
    }
    branches
}

fn split_terrain_occupied(
    board: &Board,
    x: i8,
    y: i8,
    holes: [u16; 40],
) -> (Option<[u16; 40]>, Option<[u16; 40]>) {
    if !(0..10).contains(&x)
        || y < 0
        || ((0..40).contains(&y) && board.cols[x as usize] >> y & 1 == 1)
    {
        return (Some(holes), None);
    }
    if y >= 40 {
        return (None, Some(holes));
    }
    if !board.unknown_garbage_at(y) {
        return (None, Some(holes));
    }

    let bit = 1_u16 << x;
    let mut filled = holes;
    filled[y as usize] &= !bit;
    let mut empty = holes;
    empty[y as usize] &= bit;
    (
        (filled[y as usize] != 0).then_some(filled),
        (empty[y as usize] != 0).then_some(empty),
    )
}

fn insert_immobility_verdicts(
    board: &Board,
    state: &PieceState,
    holes: [u16; 40],
    verdicts: &mut Vec<(Spin, [u16; 40])>,
) {
    let mut immobile = vec![holes];
    let mut mobile = Vec::new();
    for (dx, dy) in [(-1, 0), (1, 0), (0, 1), (0, -1)] {
        let target = state.offset(dx, dy);
        let mut still_immobile = Vec::new();
        for branch in std::mem::take(&mut immobile) {
            if let Some(free) = constrain_holes(board, &target, branch) {
                insert_hole_constraints(&mut mobile, free);
            }
            for blocked in colliding_hole_constraints(board, &target, branch) {
                insert_hole_constraints(&mut still_immobile, blocked);
            }
        }
        immobile = still_immobile;
    }
    for branch in immobile {
        insert_spin_constraints(verdicts, Spin::Mini, branch);
    }
    for branch in mobile {
        insert_spin_constraints(verdicts, Spin::None, branch);
    }
}

fn insert_spin_constraints(states: &mut Vec<(Spin, [u16; 40])>, spin: Spin, candidate: [u16; 40]) {
    if states.iter().any(|(known_spin, known)| {
        *known_spin == spin && hole_constraints_subsume(known, &candidate)
    }) {
        return;
    }
    states.retain(|(known_spin, known)| {
        *known_spin != spin || !hole_constraints_subsume(&candidate, known)
    });
    states.push((spin, candidate));
}

fn hole_constraints_subsume(left: &[u16; 40], right: &[u16; 40]) -> bool {
    left.iter()
        .zip(right)
        .all(|(&left, &right)| right & !left == 0)
}

fn possibly_resting(board: &Board, state: &PieceState, holes: &[u16; 40]) -> bool {
    state.cells().into_iter().any(|(x, y)| {
        let below = y - 1;
        if below < 0 || board.cols[x as usize] >> below & 1 == 1 {
            return true;
        }
        board.unknown_garbage_at(below) && holes[below as usize] & !(1_u16 << x) != 0
    })
}

fn rotation_targets(from: u8) -> [u8; 3] {
    [(from + 1) % 4, (from + 3) % 4, (from + 2) % 4]
}

mod bits;
pub(crate) mod timed;

pub(crate) use bits::{Heights, OpenLandings, timed_landings_at};
pub use bits::{LandingSet, Positions, TimedLandings, geometry, landings, timed_landings};

#[cfg(test)]
mod tests {
    use std::collections::{HashSet, VecDeque};

    use super::*;

    fn board_from_rows(rows: &[&str]) -> Board {
        // rows given top-first, '#' = filled, 'g' = garbage
        let mut b = Board::default();
        for (i, row) in rows.iter().enumerate() {
            let y = rows.len() - 1 - i;
            for (x, ch) in row.chars().enumerate() {
                if ch != '.' {
                    b.cols[x] |= 1 << y;
                    if ch == 'g' {
                        b.garbage[x] |= 1 << y;
                    }
                }
            }
        }
        b
    }

    /// Reachability oracle intentionally separate from the production BFS:
    /// every edge is spelled out here, including one-row falls, and only
    /// final cells (not path cost or spin classification) are compared.
    fn reachable_cells_oracle(
        board: &Board,
        piece: Piece,
    ) -> std::collections::HashSet<[(i8, i8); 4]> {
        let spawn = piece.spawn();
        if board.collides_active(&spawn) {
            return std::collections::HashSet::new();
        }

        let mut seen = std::collections::HashSet::new();
        let mut queue = VecDeque::from([spawn]);
        let mut resting = std::collections::HashSet::new();
        seen.insert((spawn.rot, spawn.x, spawn.y));

        while let Some(state) = queue.pop_front() {
            let mut dropped = state;
            while !board.collides_active(&dropped.offset(0, -1)) {
                dropped = dropped.offset(0, -1);
            }
            resting.insert(cells_key(dropped.cells()));

            let mut enqueue = |next: PieceState| {
                if !board.collides_active(&next) && seen.insert((next.rot, next.x, next.y)) {
                    queue.push_back(next);
                }
            };
            enqueue(state.offset(-1, 0));
            enqueue(state.offset(1, 0));
            enqueue(state.offset(0, -1));

            for to in [
                (state.rot + 1) % 4,
                (state.rot + 3) % 4,
                (state.rot + 2) % 4,
            ] {
                let attempt = PieceState { rot: to, ..state };
                if !board.collides_active(&attempt) {
                    enqueue(attempt);
                    continue;
                }
                if let Some(next) = kick_offsets(piece, state.rot, to)
                    .map(|(dx, dy)| attempt.offset(dx, dy))
                    .find(|next| !board.collides_active(next))
                {
                    enqueue(next);
                }
            }
        }
        resting
    }

    #[test]
    fn open_board_placement_counts() {
        let b = Board::default();
        // On an empty board every piece has the classic reachable set:
        // I: 2 orientations x (7 + 10) = 17; O: 9; T/L/J: 4 x ~9 = 34; S/Z: 17.
        assert_eq!(placements(&b, Piece::O).len(), 9);
        assert_eq!(placements(&b, Piece::I).len(), 17);
        assert_eq!(placements(&b, Piece::S).len(), 17);
        assert_eq!(placements(&b, Piece::T).len(), 34);
        for piece in crate::PIECES {
            timed::check_masks([0; 10], piece, false, true);
        }
    }

    #[test]
    fn tsd_slot_is_detected_full() {
        // Classic TSD chamber: overhang over a T-shaped notch.
        let b = board_from_rows(&["##........", "#...######", "##.#######"]);
        let places = placements(&b, Piece::T);
        let spin_double = places.iter().find(|p| {
            p.spin == Spin::Full && {
                let mut nb = b.clone();
                nb.lock(&p.state);
                nb.clear_lines().0 == 2
            }
        });
        assert!(spin_double.is_some(), "TSD not found: {places:?}");
        timed::check_masks(b.cols.map(|v| v as u32), Piece::T, true, true);
    }

    #[test]
    fn sz_overhang_spin_is_mini() {
        // S-spin chamber: rotating into a covered slot, immobile at rest.
        let b = board_from_rows(&["##.....###", "###..#####", "##..######"]);
        timed::check_masks(b.cols.map(|v| v as u32), Piece::S, false, false);
        let places = placements(&b, Piece::S);
        assert!(
            places.iter().any(|p| p.spin == Spin::Mini),
            "expected an immobile S mini: {places:?}"
        );
    }

    #[test]
    fn collision_map_matches_active_cells_and_rowwise_drop() {
        let mut overhang = Board::default();
        overhang.cols[6] = (1 << 0) | (1 << 5) | (1 << 38) | (1 << 39);
        let mut unknown = board_from_rows(&["#..#......", ".#..#.....", "###..#####"]);
        unknown.unknown_garbage_rows = (1 << 0) | (1 << 17) | (1 << 38) | (1 << 39);
        let mut scattered = Board::default();
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for col in &mut scattered.cols {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *col = seed & ((1 << 40) - 1);
        }
        for board in [Board::default(), overhang, unknown, scattered] {
            for piece in crate::piece::PIECES {
                let collisions = CollisionMap::new(&board, piece);
                for rot in 0..4 {
                    // Include candidates just outside the encoded domain,
                    // as well as floor/ceiling and negative box origins.
                    for x in -9..=17 {
                        for y in -9..=49 {
                            let state = PieceState { piece, rot, x, y };
                            let expected = board.collides_active(&state);
                            assert_eq!(collisions.collides(&state), expected, "{state:?}");
                            if !expected {
                                assert_eq!(
                                    collisions.drop_y(&state),
                                    drop_y(&board, &state),
                                    "landing differs for {state:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn node_indices_are_unique_across_full_domain() {
        let verdicts = [Spin::None, Spin::Mini, Spin::Full];
        let mut indices = HashSet::with_capacity(NODE_COUNT);
        for rot in 0u8..4 {
            for x in -8i8..=16 {
                for y in -8i8..=48 {
                    for verdict in verdicts {
                        let index = node_index(rot, x, y, verdict);
                        assert!(
                            indices.insert(index),
                            "node index collision: rot={rot} x={x} y={y} verdict={verdict:?} index={index}"
                        );
                    }
                }
            }
        }
        assert_eq!(indices.len(), NODE_COUNT);
    }

    #[test]
    fn dedup_keys_separate_distinct_verdicts() {
        // Contract: at one (rot, x, y), states carrying different spin
        // verdicts must be distinct BFS nodes. Merging them drops the
        // rotation-arrival path, and with it every spin only reachable
        // that way.
        let s = PieceState {
            piece: Piece::T,
            rot: 1,
            x: 4,
            y: 3,
        };
        let keys = [Spin::None, Spin::Mini, Spin::Full]
            .map(|verdict| node_index(s.rot, s.x, s.y, verdict));
        for (i, a) in keys.iter().enumerate() {
            for b in &keys[i + 1..] {
                assert_ne!(a, b, "verdict keys collided: {keys:?}");
            }
        }
    }

    #[test]
    fn full_override_applies_only_to_kick_test_five() {
        // Code-level fact from the live tetrio.js: `3 === t.falling.kick`,
        // a 0-based offset index, i.e. our 1-based test 5. The equality is
        // load-bearing — 180 tables hold five offsets and their last one
        // (test 6) must not promote.
        assert!(!grants_full_override(1), "in-place attempt");
        assert!(!grants_full_override(4), "offset index 2");
        assert!(grants_full_override(5), "offset index 3 promotes");
        assert!(
            !grants_full_override(6),
            "offset index 4 exists only on 180 tables and must not promote"
        );
    }

    #[test]
    fn output_keys_distinguish_full_from_mini() {
        // Contract: identical resting cells with different spin class are
        // different moves under All-Mini+ (different attack and B2B).
        let s = PieceState {
            piece: Piece::T,
            rot: 2,
            x: 4,
            y: 3,
        };
        let keys = [
            output_key(&s, Spin::None),
            output_key(&s, Spin::Mini),
            output_key(&s, Spin::Full),
        ];
        for (i, a) in keys.iter().enumerate() {
            for b in &keys[i + 1..] {
                assert_ne!(a, b, "output keys collided: {keys:?}");
            }
        }
    }

    #[test]
    fn same_cells_spin_and_nonspin_coexist() {
        // Ledge nook: a T reaches these cells by sliding along the
        // surface (None) and by rotating against the ledge (Mini).
        let b = board_from_rows(&[".#....#...", "..........", "##########"]);
        timed::check_masks(b.cols.map(|v| v as u32), Piece::T, false, true);
        let variants: Vec<Spin> = placements(&b, Piece::T)
            .iter()
            .filter(|p| cells_key(p.state.cells()) == [(0, 2), (0, 3), (0, 4), (1, 3)])
            .map(|p| p.spin)
            .collect();
        assert!(
            variants.contains(&Spin::None) && variants.contains(&Spin::Mini),
            "expected both None and Mini at the nook, got {variants:?}"
        );
    }

    #[test]
    fn no_spins_on_empty_board() {
        // Rotating mid-air then falling must not count as a spin.
        let b = Board::default();
        for piece in crate::piece::PIECES {
            assert!(
                placements(&b, piece).iter().all(|p| p.spin == Spin::None),
                "{piece:?} produced a spin on an empty board"
            );
        }
    }
    #[test]
    fn placements_reject_an_i_pose_in_the_top_buffer_row() {
        // The spawn is clutched to (3, 36, 0) when column 3 blocks rows
        // 21..=37. An in-place CW rotation would occupy (5, 36..=39).
        let mut board = Board::default();
        for y in 21..=37 {
            board.cols[3] |= 1 << y;
        }
        // Make the illegal vertical pose rest at the ceiling so an
        // accidentally admitted rotation is observable in the output.
        board.cols[5] |= 1 << 35;
        let lifted = PieceState {
            piece: Piece::I,
            rot: 0,
            x: 3,
            y: 36,
        };
        let forbidden = PieceState {
            piece: Piece::I,
            rot: 1,
            x: 3,
            y: 36,
        };

        assert_eq!(forbidden.cells(), [(5, 39), (5, 38), (5, 37), (5, 36)]);
        timed::compare_public(&board, lifted);
        timed::compare_public(&board, forbidden);
        assert!(
            placements_from(&board, lifted)
                .iter()
                .all(|placement| placement.state != forbidden),
            "the clutched I must not rotate into engine row 39"
        );
        assert!(
            placements_from(&board, forbidden).is_empty(),
            "an active I pose touching engine row 39 is outside the asset playfield"
        );
    }

    #[test]
    fn sealed_starts_require_a_real_rotation_for_mini() {
        let mut board = Board::default();
        for piece in [Piece::O, Piece::T, Piece::I] {
            board.cols = [(1 << 40) - 1; 10];
            let start = PieceState {
                piece,
                x: 3,
                y: 34,
                rot: 3,
            };
            for (x, y) in start.cells() {
                board.cols[x as usize] &= !(1 << y);
            }
            timed::compare_public(&board, start);
            let set = landings(&board, start);
            assert_eq!(set.positions(Spin::None).len(), 1);
            assert_eq!(
                set.positions(Spin::Mini).len(),
                usize::from(piece != Piece::T)
            );
        }
    }

    #[test]
    fn o_can_fall_below_an_overhang_before_shifting() {
        let mut board = Board::default();
        board.cols[6] = (1 << 0) | (1 << 5);
        let tucked = [(5, 1), (5, 2), (6, 1), (6, 2)];

        let places = placements(&board, Piece::O);
        assert!(
            places.iter().any(|p| cells_key(p.state.cells()) == tucked),
            "missing fall-then-shift tuck; generated {} placements: {places:?}",
            places.len()
        );
    }

    #[test]
    fn placements_cover_independent_one_row_fall_reachability() {
        let mut overhang = Board::default();
        overhang.cols[6] = (1 << 0) | (1 << 5);
        let terrains = [
            overhang,
            board_from_rows(&[
                "..#.......",
                "..........",
                "..#...#...",
                ".##...##..",
                "####.#####",
            ]),
            board_from_rows(&[
                "...#......",
                "...#......",
                "..........",
                ".###...#..",
                "#####.####",
            ]),
        ];

        for (terrain_index, board) in terrains.iter().enumerate() {
            for piece in crate::piece::PIECES {
                let expected = reachable_cells_oracle(board, piece);
                let actual: std::collections::HashSet<_> = placements(board, piece)
                    .into_iter()
                    .map(|p| cells_key(p.state.cells()))
                    .collect();
                let missing: Vec<_> = expected.difference(&actual).copied().collect();
                assert!(
                    missing.is_empty(),
                    "terrain {terrain_index}, {piece:?}: missing {} independently reachable placements: {missing:?}",
                    missing.len()
                );
            }
        }
    }

    /// Ordinary surface play must keep its full placement set. This is the
    /// regression guard for BFS changes: anything that prunes reachable
    /// poses shows up here as a smaller count.
    #[test]
    fn ordinary_surface_placement_counts_are_stable() {
        let cases = [
            ([0, 1, 0, 2, 3, 1, 2, 0, 1, 0], [17, 9, 36, 34, 34, 17, 17]),
            ([4, 3, 5, 2, 0, 1, 4, 2, 3, 1], [17, 9, 35, 34, 34, 17, 17]),
        ];
        for (heights, expected) in cases {
            let mut board = Board::default();
            for (x, height) in heights.into_iter().enumerate() {
                board.cols[x] = (1u64 << height) - 1;
            }
            let actual = crate::piece::PIECES.map(|piece| placements(&board, piece).len());
            assert_eq!(actual, expected, "ordinary surface placements changed");
        }
    }
}
