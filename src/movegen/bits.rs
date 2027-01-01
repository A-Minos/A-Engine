//! A bit (x+2,y+2) marks a bounding-box origin, including negative I origins.
//! Low stacks start with direct drops. All other boards start at the actual
//! pose and use the same closure on 64-bit columns, including ceiling kicks.
use super::*;

mod time;
use time::time_extras;

const W: usize = 12;
type Mask<T = u32> = [T; W];
type Planes<T = u32> = [Mask<T>; 4];

use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not, Shl, Shr};
trait Column:
    Copy
    + Eq
    + From<u8>
    + BitAnd<Output = Self>
    + BitOr<Output = Self>
    + BitAndAssign
    + BitOrAssign
    + Not<Output = Self>
    + Shl<i8, Output = Self>
    + Shr<i8, Output = Self>
{
}
impl Column for u32 {}
impl Column for u64 {}

#[inline(always)]
fn legal(board: &[u32; 16], piece: Piece, rot: u8) -> Mask {
    let mut legal = [0; W];
    let [a, b, c, d] = piece.cells(rot);
    for x in 0..W {
        let at = |(dx, dy): (i8, i8)| {
            let col = board[x + dx as usize];
            if dy <= 2 {
                !col << (2 - dy)
            } else {
                (!col as i32 >> 1) as u32
            }
        };
        legal[x] = at(a) & at(b) & at(c) & at(d);
    }
    legal
}

// Fill everything below the highest collision, leaving the sky-facing ray.
#[inline(always)]
fn ray(mut m: Mask) -> Mask {
    for v in &mut m {
        let mut b = !*v;
        b |= b >> 1;
        b |= b >> 2;
        b |= b >> 4;
        b |= b >> 8;
        b |= b >> 16;
        *v = !b;
    }
    m
}

#[inline(always)]
fn shift<T: Column>(v: T, dy: i8) -> T {
    if dy >= 0 { v << dy } else { v >> -dy }
}

// A later SRS test is available only where all earlier destinations collide.
// Compute that predicate simultaneously for every source height in a column.
#[inline(always)]
fn kick_sources<T: Column>(
    valid: &Mask<T>,
    x: usize,
    mut origins: T,
    earlier: impl Iterator<Item = (i8, i8)>,
) -> T {
    if origins != T::from(0) {
        for (dx, dy) in earlier {
            let prev = (x as i8 + dx) as usize;
            if prev < W {
                origins &= !shift(valid[prev], -dy);
            }
        }
    }
    origins
}

// Every legal orientation at the same origin is one in-place turn away.
// Keep the union, and intersect with the requested source orientation when
// moving. Spin is a property of the last edge, recovered after reachability.
#[inline(never)]
fn finish(piece: Piece, free: &Planes, mut seen: Mask) -> Mask {
    let n = if piece == Piece::O { 1 } else { 4 };
    loop {
        let mut changed = false;
        for x in 0..W {
            if (free[0][x] | free[1][x] | free[2][x] | free[3][x]) & !seen[x] == 0 {
                continue;
            }
            let before = seen[x];
            for r in 0..n {
                let valid = &free[r];
                let missing = valid[x] & !seen[x];
                if missing == 0 {
                    continue;
                }
                let left = if x > 0 { seen[x - 1] & valid[x - 1] } else { 0 };
                let right = if x + 1 < W {
                    seen[x + 1] & valid[x + 1]
                } else {
                    0
                };
                let above = (seen[x] & valid[x]) >> 1;
                seen[x] |= missing & (left | right | above);
                if n == 1 || missing & !seen[x] == 0 {
                    continue;
                }
                for from in rotation_targets(r as u8) {
                    let source = &free[from as usize];
                    for (i, (dx, dy)) in kick_offsets(piece, from, r as u8).enumerate() {
                        let sx = (x as i8 - dx) as usize;
                        if sx >= W {
                            continue;
                        }
                        let origins = seen[sx] & source[sx] & !valid[sx] & shift(missing, -dy);
                        if origins != 0 {
                            let earlier = kick_offsets(piece, from, r as u8).take(i);
                            seen[x] |= shift(kick_sources(valid, sx, origins, earlier), dy);
                        }
                    }
                    if missing & !seen[x] == 0 {
                        break;
                    }
                }
            }
            changed |= before != seen[x];
        }
        if !changed {
            return seen;
        }
    }
}

// I/S/Z have two cell shapes but four kick origins. Translate the duplicate
// planes only when a move beyond a direct drop needs them.
#[inline(always)]
fn opposite(planes: &mut Planes) {
    for x in 0..W {
        planes[2][x] = planes[0][x] << 1;
        if x > 0 {
            planes[3][x] = planes[1][x - 1];
        }
    }
}

fn corners<T: Column>(board: &[T; 16], x: usize) -> (T, [T; 4]) {
    let a = board[x];
    let b = board[x + 2];
    let c = (b << 2) | T::from(3);
    let d = (a << 2) | T::from(3);
    (
        (a & b & (c | d)) | (c & d & (a | b)),
        [a & b, b & c, c & d, d & a],
    )
}

struct Timing<'a> {
    instant: bool,
    start: timed::Start,
    late: &'a mut Vec<(OutputKey, u16)>,
}

// Tell the open-column consumer which masks can contain anything
// besides its direct drops.
enum Extras {
    None,
    VerticalMinis,
    General,
}

#[inline(always)]
fn generate<const N: usize, const SPIN: bool, Out>(
    board: &[u32; 10],
    piece: Piece,
    timing: Option<Timing<'_>>,
    collect: impl FnOnce([&Planes; 3], Extras) -> Out,
) -> Out {
    let mut padded = [u32::MAX; 16];
    padded[2..12].copy_from_slice(board);
    let board = &padded;
    let mut free = [[0; W]; 4];
    let mut goals = [[0; W]; 4];
    let mut missing = 0;
    #[inline(always)]
    fn process(board: &[u32; 16], piece: Piece, r: u8) -> (Mask, Mask, u32) {
        let valid = legal(board, piece, r);
        let mut missing = 0;
        let mut rest = [0; W];
        for x in 0..W {
            rest[x] = valid[x] & !(valid[x] << 1);
            // A legal origin with an obstructed row above it is in a
            // buried interval. Test it in parallel with the supports.
            missing |= valid[x] & (!valid[x] >> 1);
        }
        (valid, rest, missing)
    }
    // Constant rotations let LLVM fold the cell tables and shifts into
    // vector operations. A loop here leaves the offsets dynamic.
    macro_rules! add {
        ($r:literal) => {{
            let m;
            (free[$r], goals[$r], m) = process(board, piece, $r);
            missing |= m;
        }};
    }
    add!(0);
    if N > 1 {
        add!(1);
    }
    if N > 2 {
        add!(2);
        add!(3);
    }
    // Each free interval contributes one support. A single interval is
    // open to the sky, so none of these placements can be immobile.
    // T corners can still give a spin even with room to move up.
    if missing == 0 {
        if !SPIN || piece != Piece::T {
            return collect([&goals, &[[0; W]; 4], &[[0; W]; 4]], Extras::None);
        }
        if timing.is_none() {
            // With every legal pose open above, a horizontal T has
            // both upper corners clear. A vertical T needs both lower
            // corners and the one behind it. Only the sideways kick
            // from rotation 0 can enter; the front upper corner is free.
            let mut mini = [[0; W]; 4];
            for x in 1..W - 1 {
                let lower = (board[x] & board[x + 2]) << 2;
                mini[1][x] = goals[1][x] & board[x] & lower & free[0][x + 1];
                mini[3][x] = goals[3][x] & board[x + 2] & lower & free[0][x - 1];
            }
            return collect([&goals, &mini, &[[0; W]; 4]], Extras::VerticalMinis);
        }
    }
    let mut seen = free;
    let mut union = [0; W];
    let mut complete = false;
    if missing != 0 {
        for r in 0..N {
            seen[r] = ray(free[r]);
        }
        if N == 2 {
            opposite(&mut free);
            opposite(&mut seen);
        }
        missing = 0;
        for x in 0..W {
            union[x] = seen[0][x] | seen[1][x] | seen[2][x] | seen[3][x];
            missing |= (goals[0][x] | goals[1][x] | goals[2][x] | goals[3][x]) & !union[x];
        }
        if missing != 0 {
            union = finish(piece, &free, union);
            complete = true;
            for x in 0..W {
                if N == 2 {
                    goals[0][x] &= union[x] | (union[x] >> 1);
                    goals[1][x] &= union[x] | if x + 1 < W { union[x + 1] } else { 0 };
                } else {
                    for g in &mut goals[..N] {
                        g[x] &= union[x];
                    }
                }
            }
        }
    }
    let mut mini = [[0; W]; 4];
    let mut full = [[0; W]; 4];
    if SPIN && N != 1 {
        // An immobile piece can only have entered by rotation. A T with
        // three occupied corners needs the actual final kick test as well.
        for r in 0..N {
            let valid = &free[r];
            for x in 0..W - 1 {
                let mobile = (valid[x] >> 1) | if x > 0 { valid[x - 1] } else { 0 } | valid[x + 1];
                mini[r][x] = goals[r][x] & !mobile;
                goals[r][x] &= mobile;
            }
        }
        if piece == Piece::T {
            let mut special = [0; W];
            let mut any = 0;
            for x in 1..W - 1 {
                let (three, _) = corners(board, x);
                let all = goals[0][x]
                    | goals[1][x]
                    | goals[2][x]
                    | goals[3][x]
                    | mini[0][x]
                    | mini[1][x]
                    | mini[2][x]
                    | mini[3][x];
                special[x] = three & all;
                any |= special[x];
            }
            if any != 0 {
                if !complete {
                    for x in 0..W {
                        union[x] = seen[0][x] | seen[1][x] | seen[2][x] | seen[3][x];
                    }
                    union = finish(piece, &free, union);
                }
                t_spins(
                    &free, &union, special, board, &mut goals, &mut mini, &mut full,
                );
            }
        }
    }
    if let Some(timing) = timing {
        let mut direct = seen;
        let mut extras = 0;
        for r in 0..N {
            for x in 0..W {
                direct[r][x] &= goals[r][x];
                extras |= (goals[r][x] & !direct[r][x]) | mini[r][x] | full[r][x];
            }
        }
        if extras != 0 {
            if N == 2 {
                opposite(&mut free);
                opposite(&mut direct);
            }
            time_extras(piece, timing, &free, &direct, [&goals, &mini, &full], board);
        }
    }
    collect([&goals, &mini, &full], Extras::General)
}

fn t_spins<T: Column>(
    free: &Planes<T>,
    union: &Mask<T>,
    special: Mask<T>,
    board: &[T; 16],
    normal: &mut Planes<T>,
    mini: &mut Planes<T>,
    full: &mut Planes<T>,
) {
    for r in 0..4 {
        for x in 1..W - 1 {
            let target = (normal[r][x] | mini[r][x]) & special[x];
            if target == T::from(0) {
                continue;
            }
            let valid = &free[r];
            let side = valid[x - 1] | valid[x + 1];
            normal[r][x] &= !target | side | ((union[x] & valid[x]) >> 1);
            mini[r][x] &= !target;
            let facing = corners(board, x).1[r];
            for from in rotation_targets(r as u8) {
                let source = &free[from as usize];
                let basic = target & source[x];
                full[r][x] |= basic & facing;
                mini[r][x] |= basic & !facing;
                for (i, (dx, dy)) in kick_offsets(Piece::T, from, r as u8).enumerate() {
                    let sx = (x as i8 - dx) as usize;
                    if sx >= W {
                        continue;
                    }
                    let origins = union[sx] & source[sx] & !valid[sx] & shift(target, -dy);
                    let earlier = kick_offsets(Piece::T, from, r as u8).take(i);
                    let bits = shift(kick_sources(valid, sx, origins, earlier), dy);
                    if grants_full_override(i as u8 + 2) {
                        full[r][x] |= bits;
                    } else {
                        full[r][x] |= bits & facing;
                        mini[r][x] |= bits & !facing;
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn masks<const SPIN: bool, Out>(
    cols: &[u32; 10],
    piece: Piece,
    timing: Option<Timing<'_>>,
    collect: impl FnOnce([&Planes; 3], Extras) -> Out,
) -> Out {
    match piece {
        Piece::I => generate::<2, SPIN, _>(cols, Piece::I, timing, collect),
        Piece::O => generate::<1, SPIN, _>(cols, Piece::O, timing, collect),
        Piece::S => generate::<2, SPIN, _>(cols, Piece::S, timing, collect),
        Piece::Z => generate::<2, SPIN, _>(cols, Piece::Z, timing, collect),
        Piece::J => generate::<4, SPIN, _>(cols, Piece::J, timing, collect),
        Piece::L => generate::<4, SPIN, _>(cols, Piece::L, timing, collect),
        Piece::T => generate::<4, SPIN, _>(cols, Piece::T, timing, collect),
    }
}

/// A deduplicated set of four-cell positions. Rotationally symmetric
/// pieces use the lowest equivalent rotation, independent of path cost.
#[derive(Clone, Debug)]
pub struct Positions {
    piece: Piece,
    masks: Storage,
}

#[derive(Clone, Debug)]
enum Storage {
    Narrow(Planes),
    Wide(Planes<u64>),
}

impl Positions {
    pub fn len(&self) -> usize {
        match &self.masks {
            Storage::Narrow(m) => m.iter().flatten().map(|v| v.count_ones() as usize).sum(),
            Storage::Wide(m) => m.iter().flatten().map(|v| v.count_ones() as usize).sum(),
        }
    }

    pub fn is_empty(&self) -> bool {
        match &self.masks {
            Storage::Narrow(m) => m.iter().flatten().all(|&v| v == 0),
            Storage::Wide(m) => m.iter().flatten().all(|&v| v == 0),
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = PieceState> + '_ {
        (0..4).flat_map(move |r| {
            (0..W).flat_map(move |x| {
                let mut bits = match &self.masks {
                    Storage::Narrow(m) => u64::from(m[r][x]),
                    Storage::Wide(m) => m[r][x],
                };
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let y = bits.trailing_zeros() as i8 - 2;
                    bits &= bits - 1;
                    let s = PieceState {
                        piece: self.piece,
                        x: x as i8 - 2,
                        y,
                        rot: r as u8,
                    };
                    Some(s)
                })
            })
        })
    }
}

pub(crate) type Heights = [[i8; W]; 4];

// With clear spawn height each wall-legal column has a top hard drop.
// Only buried supports and spins need a separate timing calculation.
pub(crate) struct OpenLandings {
    pub(crate) vertical_minis: bool,
    pub(crate) extras: smallvec::SmallVec<[(PieceState, Spin); 4]>,
}

impl OpenLandings {
    pub(crate) const fn rotations(piece: Piece) -> u8 {
        match piece {
            Piece::O => 1,
            Piece::I | Piece::S | Piece::Z => 2,
            _ => 4,
        }
    }

    pub(crate) const fn slot(hold: bool, rot: u8, x: i8) -> u8 {
        (hold as u8 * 4 + rot) * W as u8 + (x + 2) as u8
    }

    // Write the common case straight into the reusable table. Construct
    // a separate list only when a column can require additional inputs.
    pub(crate) fn scan(cols: &[u32; 10], piece: Piece, heights: &mut Heights) -> Option<Self> {
        masks::<true, _>(cols, piece, None, |masks, scan| {
            // Open origins are at most 20, so all support masks fit in
            // 23 bits. The binary32 exponent gives the exact highest bit
            // for a vector of columns; unused columns are never read.
            let height = |bits: u32| {
                let exponent = (bits as i32 as f32).to_bits() >> 23;
                (exponent as u8).wrapping_sub(127 + 2) as i8
            };
            // Only the rotations represented in the direct program
            // have consumers. Keep the fixed-size maps vectorizable.
            let n = Self::rotations(piece);
            heights[0] = masks[0][0].map(height);
            if n >= 2 {
                heights[1] = masks[0][1].map(height);
                if n == 4 {
                    heights[2] = masks[0][2].map(height);
                    heights[3] = masks[0][3].map(height);
                }
            }
            let mut out = Self {
                vertical_minis: matches!(scan, Extras::VerticalMinis),
                extras: smallvec::SmallVec::new(),
            };
            match scan {
                Extras::None => return None,
                Extras::VerticalMinis => {
                    for rot in [1, 3] {
                        out.collect(piece, rot, Spin::Mini, &masks[1][rot]);
                    }
                }
                Extras::General => {
                    for spin in [Spin::None, Spin::Mini, Spin::Full] {
                        for (rot, plane) in masks[spin as usize].iter().enumerate() {
                            out.collect(piece, rot, spin, plane);
                        }
                    }
                }
            }
            (!out.extras.is_empty()).then_some(out)
        })
    }

    fn collect(&mut self, piece: Piece, rot: usize, spin: Spin, plane: &Mask) {
        if spin != Spin::None && plane.iter().all(|&v| v == 0) {
            return;
        }
        for (x, &mask) in plane.iter().enumerate() {
            let mut bits = mask;
            // The highest normal bit is already in the direct table.
            while bits != 0 && (spin != Spin::None || !bits.is_power_of_two()) {
                let state = PieceState {
                    piece,
                    rot: rot as u8,
                    x: x as i8 - 2,
                    y: bits.trailing_zeros() as i8 - 2,
                };
                self.extras.push((state, spin));
                bits &= bits - 1;
            }
        }
    }
}

/// All distinct (four cells, Spin) outcomes, without shortest-input costs.
#[derive(Clone, Debug)]
pub struct LandingSet {
    sets: [Positions; 3],
}

impl LandingSet {
    pub fn len(&self) -> usize {
        self.sets.iter().map(Positions::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.sets.iter().all(Positions::is_empty)
    }

    pub fn positions(&self, spin: Spin) -> &Positions {
        &self.sets[spin as usize]
    }

    pub fn iter(&self) -> impl Iterator<Item = (PieceState, Spin)> + '_ {
        [Spin::None, Spin::Mini, Spin::Full]
            .into_iter()
            .flat_map(move |spin| self.positions(spin).iter().map(move |s| (s, spin)))
    }
}

pub(super) fn low(board: &Board, spawn: PieceState) -> Option<[u32; 10]> {
    if spawn != spawn.piece.spawn() {
        return None;
    }
    let occupied = board
        .cols
        .iter()
        .fold(board.unknown_garbage_rows, |a, b| a | b);
    // The entire bounding box must be above the stack for every rotation.
    (occupied < 1 << spawn.y).then(|| board.cols.map(|v| (v | board.unknown_garbage_rows) as u32))
}

// In a closed stack the initial reachable set is sparse, so propagate
// newly reached heights forward rather than probing every empty pocket.
fn flood(spawn: PieceState, free: &Planes<u64>) -> Mask<u64> {
    let start = (spawn.x + 2) as usize;
    let mut seen = [0u64; W];
    seen[start] = 1u64 << (spawn.y + 2);
    let mut done = [0u64; W];
    let mut pending = 1u16 << start;
    while pending != 0 {
        let x = pending.trailing_zeros() as usize;
        pending &= pending - 1;
        let fresh = seen[x] & !done[x];
        done[x] |= fresh;
        let mut push = |col: usize, bits: u64| {
            if bits & !seen[col] != 0 {
                seen[col] |= bits;
                pending |= 1 << col;
            }
        };
        for (r, valid) in free.iter().enumerate() {
            let here = valid[x] & fresh;
            if here == 0 {
                continue;
            }
            push(x, (here >> 1) & valid[x]);
            if x > 0 {
                push(x - 1, here & valid[x - 1]);
            }
            if x + 1 < W {
                push(x + 1, here & valid[x + 1]);
            }
            if spawn.piece == Piece::O {
                break;
            }
            for to in rotation_targets(r as u8) {
                let dest = &free[to as usize];
                let mut left = here & !dest[x];
                if left == 0 {
                    continue;
                }
                for (dx, dy) in kick_offsets(spawn.piece, r as u8, to) {
                    let z = (x as i8 + dx) as usize;
                    if z >= W {
                        continue;
                    }
                    let moved = shift(left, dy) & dest[z];
                    push(z, moved);
                    left &= !shift(moved, -dy);
                    if left == 0 {
                        break;
                    }
                }
            }
        }
    }
    seen
}

// All reachable rotations share an origin plane. Starting from a single
// legal pose also handles Clutch, a partially played piece and closed caves.
#[inline(never)]
fn wide<const SPINS: bool>(board: &Board, spawn: PieceState) -> [Planes<u64>; 3] {
    let mut goals = [[0u64; W]; 4];
    let mut mini = goals;
    let mut full = goals;
    if board.collides_active(&spawn) {
        return [goals, mini, full];
    }
    let piece = spawn.piece;
    let map = CollisionMap::new(board, piece);
    let free: Planes<u64> = std::array::from_fn(|r| {
        std::array::from_fn(|x| map.legal[r][x + MAP_X_OFF as usize - 2] >> (NODE_Y_OFF - 2))
    });
    let union = flood(spawn, &free);
    for r in 0..4 {
        let valid = &free[r];
        for x in 0..W {
            let rest = union[x] & valid[x] & !(valid[x] << 1);
            goals[r][x] = rest;
            if SPINS {
                let mut mobile = valid[x] >> 1;
                if x > 0 {
                    mobile |= valid[x - 1];
                }
                if x + 1 < W {
                    mobile |= valid[x + 1];
                }
                mini[r][x] = rest & !mobile;
                goals[r][x] &= mobile;
            }
        }
    }
    if SPINS && piece == Piece::T {
        let mut padded = [u64::MAX; 16];
        for (x, col) in board.cols.iter().enumerate() {
            padded[x + 2] = col | board.unknown_garbage_rows;
        }
        let special = std::array::from_fn(|x| corners(&padded, x).0);
        t_spins(
            &free, &union, special, &padded, &mut goals, &mut mini, &mut full,
        );
    }
    if SPINS {
        // Even a completely enclosed spawn can hard drop without rotating.
        let x = (spawn.x + 2) as usize;
        let y = map.drop_y(&spawn);
        let r = spawn.rot as usize;
        let bit = 1u64 << (y + 2);
        goals[r][x] |= bit;
        // An immobile spawn may be the only reachable state. In that
        // case a Mini still needs a successful rotation into the pose.
        if y == spawn.y
            && mini[r][x] & bit != 0
            && !rotation_targets(spawn.rot).iter().any(|&from| {
                if free[from as usize][x] & bit != 0 {
                    return true;
                }
                kick_offsets(piece, from, spawn.rot).any(|(dx, dy)| {
                    let src = PieceState {
                        rot: from,
                        ..spawn.offset(-dx, -dy)
                    };
                    let sx = (src.x + 2) as usize;
                    sx < W
                        && src.y >= -2
                        && (union[sx] & free[from as usize][sx] & (1u64 << (src.y + 2))) != 0
                        && map
                            .rotate(board, src, spawn.rot)
                            .is_some_and(|turn| turn.state == spawn)
                })
            })
        {
            mini[r][x] &= !bit;
        }
    }
    for set in [&mut goals, &mut mini] {
        match piece {
            Piece::I | Piece::S | Piece::Z => {
                for x in 0..W - 1 {
                    set[0][x] |= set[2][x] >> 1;
                    set[1][x] |= set[3][x + 1];
                }
                set[2..].fill([0; W]);
            }
            Piece::O => {
                set[0] = set[spawn.rot as usize];
                set[1..].fill([0; W]);
            }
            _ => {}
        }
    }
    [goals, mini, full]
}

/// Reachable four-cell placements from an explicit pose, ignoring Spin.
/// A colliding start returns an empty set. Use `game.active()` after Clutch.
pub fn geometry(board: &Board, spawn: PieceState) -> Positions {
    let piece = spawn.piece;
    let masks = match low(board, spawn) {
        Some(cols) => Storage::Narrow(masks::<false, _>(&cols, piece, None, |m, _| *m[0])),
        None => Storage::Wide(wide::<false>(board, spawn)[0]),
    };
    Positions { piece, masks }
}

/// Reachable four-cell placements with All-Mini+ classification.
/// Use `placements_from` when the shortest input count is needed too.
pub fn landings(board: &Board, spawn: PieceState) -> LandingSet {
    let piece = spawn.piece;
    let sets = match low(board, spawn) {
        Some(cols) => {
            masks::<true, _>(&cols, piece, None, |m, _| m.map(|v| *v)).map(|m| Positions {
                piece,
                masks: Storage::Narrow(m),
            })
        }
        None => wide::<true>(board, spawn).map(|m| Positions {
            piece,
            masks: Storage::Wide(m),
        }),
    };
    LandingSet { sets }
}

/// Optimistic first-lock delays for SDF ∞ and safelock off.
/// One search beat is one replay subframe. A delay is not a key sequence.
#[derive(Clone, Debug)]
pub struct TimedLandings {
    pub landings: LandingSet,
    late: Vec<(OutputKey, u16)>,
}

impl TimedLandings {
    pub(crate) fn delay(&self, state: PieceState, spin: Spin) -> crate::Duration {
        if self.late.is_empty() {
            return crate::Duration::ZERO;
        }
        let key = output_key(&state, spin);
        let beats = self
            .late
            .iter()
            .find(|(k, _)| *k == key)
            .map_or(0, |&(_, t)| t);
        crate::Duration::from_subframes(u64::from(beats))
    }

    pub fn iter(&self) -> impl Iterator<Item = (PieceState, Spin, crate::Duration)> + '_ {
        self.landings
            .iter()
            .map(|(state, spin)| (state, spin, self.delay(state, spin)))
    }
}

/// Timings from an explicit fresh pose. `hold` permits a same-timestamp
/// soft-drop slam on swap when `may_20g` is set. Assumes gravity ≤ 0.080025G,
/// SDF ∞, safelock off, and unlimited ordered inputs at 0.1-frame cuts.
/// Request a checked route from `RealtimeGame::timed_input_path` to execute.
pub fn timed_landings(
    board: &Board,
    spawn: PieceState,
    hold: bool,
    may_20g: bool,
) -> TimedLandings {
    timed_landings_at(
        board,
        spawn,
        hold,
        may_20g,
        timed::Start::fresh(timed::Clock::OPENING),
    )
}

pub(crate) fn timed_landings_at(
    board: &Board,
    spawn: PieceState,
    hold: bool,
    may_20g: bool,
    start: timed::Start,
) -> TimedLandings {
    let piece = spawn.piece;
    // The reverse fast path checks zero beats and one beat crossing up
    // to two rows. Longer paths need the actual clock even in a low stack.
    if start.clock.fall_bound(41) <= 2 * timed::ROW
        && let Some(cols) = low(board, spawn)
    {
        let mut late = Vec::new();
        let timing = Timing {
            instant: may_20g,
            start: start.branch(hold),
            late: &mut late,
        };
        let planes = masks::<true, _>(&cols, piece, Some(timing), |m, _| m.map(|v| *v));
        let landings = LandingSet {
            sets: planes.map(|m| Positions {
                piece,
                masks: Storage::Narrow(m),
            }),
        };
        return TimedLandings { landings, late };
    }
    let landings = landings(board, spawn);
    let mut late = Vec::new();
    timed::slow_bounds(board, spawn, hold, may_20g, start, &mut late);
    TimedLandings { landings, late }
}
