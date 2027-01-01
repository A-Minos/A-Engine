//! Four-cell reachability under the one-row force-lock rule in `enumerate`.
//! Each word holds all origin heights for one rotation and x. A bit in
//! `seeds` is both the new low and the height at which the counter reset.
use super::*;

const W: usize = 12;
type Planes = [[u64; W]; 4];

// Bit 0 is row 38, so addition carries downwards. A source in a run
// of free cells clears the bits through its bottom. Other source bits
// in the same run may stay set, so include them explicitly.
fn descend(valid: u64, sources: u64) -> u64 {
    sources | (valid & !valid.wrapping_add(sources))
}

fn shift(bits: u64, dy: i8) -> u64 {
    if dy >= 0 { bits >> dy } else { bits << -dy }
}

struct Search {
    piece: Piece,
    free: Planes,
    seeds: Planes,
    goals: Planes,
    limit: u8,
}

impl Search {
    // At fixed low, reaching an identical pose with fewer rotations dominates:
    // the only turn-dependent constraint is an upper bound. Close translations
    // and falls before each rotation. At the cap, keep rotating in this layer.
    fn sweep(&mut self, start: Planes, below: u64) -> bool {
        let mut seen = [[0; W]; 4];
        let mut now = start;
        let mut blocked = false;
        for turns in 0..=self.limit {
            let mut next = [[0; W]; 4];
            let mut rotated = false;
            loop {
                let mut work = false;
                for r in 0..4 {
                    let valid = &self.free[r];
                    for x in 0..W {
                        let here = now[r][x] & !seen[r][x];
                        if here == 0 {
                            continue;
                        }
                        work = true;
                        seen[r][x] |= here;
                        let rest = valid[x] & !(valid[x] >> 1);
                        let down = descend(valid[x], (here << 1) & valid[x]);
                        self.goals[r][x] |= (here | down) & rest;
                        // A kick below the low is recorded only by a fall. Even
                        // fractional motion (zero crossed rows) can do this.
                        self.seeds[r][x] |= (down | (here & !rest)) & below;
                        let mut fall = down & !below;
                        if turns == self.limit {
                            // The landing is a goal, but only a longer fall
                            // (which also crossed the row above) can continue.
                            let gate = fall & rest & !(fall << 1);
                            blocked |= gate != 0;
                            fall &= !gate;
                        }
                        now[r][x] |= fall;
                        for z in [x.wrapping_sub(1), x + 1] {
                            if z >= W {
                                continue;
                            }
                            let moved = here & valid[z];
                            now[r][z] |= moved;
                            if turns == self.limit {
                                // A shift with May20G slams before gravity.
                                // Only the one-row case needs an extra edge.
                                now[r][z] |= (moved << 1) & valid[z] & !(valid[z] >> 1) & !below;
                            }
                        }
                        for to in 0..4 {
                            if to == r {
                                continue;
                            }
                            let dest = &self.free[to];
                            let mut left = here;
                            for (dx, dy) in std::iter::once((0, 0))
                                .chain(kick_offsets(self.piece, r as u8, to as u8))
                            {
                                let z = (x as i8 + dx) as usize;
                                if z >= W {
                                    continue;
                                }
                                let moved = shift(left, dy) & dest[z];
                                // Earlier tests win even if already reached.
                                left &= !shift(moved, -dy);
                                let fresh = moved & !seen[to][z];
                                if turns == self.limit {
                                    now[to][z] |= fresh;
                                } else {
                                    next[to][z] |= fresh;
                                    rotated |= fresh != 0;
                                }
                                if left == 0 {
                                    break;
                                }
                            }
                        }
                    }
                }
                if !work {
                    break;
                }
            }
            if !rotated {
                break;
            }
            now = next;
        }
        blocked
    }
}

// Input placements are already known to be geometrically reachable.
// None means the force-lock rule removes nothing from that set.
pub(super) fn filter(
    board: &Board,
    spawn: PieceState,
    limit: u8,
) -> Option<impl Fn(&PieceState) -> bool> {
    let piece = spawn.piece;
    if piece == Piece::O {
        return None;
    }
    let mut occupied = 0;
    let mut holes = 0;
    for &col in &board.cols {
        let col = col | board.unknown_garbage_rows;
        occupied |= col;
        holes += 64 - col.leading_zeros() - col.count_ones();
    }
    // Every origin on a clear ray costs at most one turn to enter.
    // From the last such origin, a simple path needs at most two turns
    // per hidden origin: turn in place, then kick. Returning to an origin
    // is redundant since all legal orientations there communicate directly.
    let clear = spawn == piece.spawn() && occupied < 1 << spawn.y;
    let safe = |hidden: u32| 1 + 2 * hidden < u32::from(limit);
    // Each hidden origin covers a hole with some mino. There are at most
    // nine such offsets (twelve for I: the two middle rows and columns).
    if clear && safe(holes * if piece == Piece::I { 12 } else { 9 }) {
        return None;
    }
    let mut space = [0u64; 16];
    for (x, &col) in board.cols.iter().enumerate() {
        space[x + 2] = (!(col | board.unknown_garbage_rows)).reverse_bits() >> 25;
    }
    let free: Planes = std::array::from_fn(|r| {
        let offsets = piece.cells(r as u8);
        std::array::from_fn(|x| {
            offsets
                .iter()
                .fold(!0, |bits, &(dx, dy)| bits & (space[x + dx as usize] << dy))
        })
    });
    let high = (38 - spawn.y) as usize;
    if clear {
        // Tighten the hole estimate by counting actual hidden origins.
        let sky = (1u64 << high) - 1;
        let mut hidden = 0;
        for x in 0..W {
            let mut legal = 0;
            let mut direct = 0;
            for plane in &free {
                let valid = plane[x];
                legal |= valid;
                direct |= valid & !(valid | sky).wrapping_add(1);
            }
            hidden += (legal & !direct).count_ones();
        }
        if safe(hidden) {
            return None;
        }
    }
    let mut search = Search {
        piece,
        free,
        seeds: [[0; W]; 4],
        goals: [[0; W]; 4],
        limit,
    };
    let mut start = [[0; W]; 4];
    start[spawn.rot as usize][(spawn.x + 2) as usize] = 1 << high;
    // Charge every rotation, even across new lows. Until a fall actually
    // hits the cap, this cheaper pass already proves the complete result.
    if !search.sweep(start, 0) {
        return None;
    }
    // A fall that resets the counter strictly lowers the recorded low.
    // Process these layers in order; no later layer can add an earlier seed.
    search.seeds = start;
    for y in high..=40 {
        let low = 1 << y;
        let layer = search.seeds.map(|row| row.map(|bits| bits & low));
        if layer.iter().flatten().any(|&bits| bits != 0) {
            search.sweep(layer, !((low << 1) - 1));
        }
    }
    // Merge equivalent orientations only after propagation: their kicks differ.
    let masks = search.goals;
    Some(move |p: &PieceState| {
        let x = (p.x + 2) as usize;
        let bit = 1 << (38 - p.y);
        if masks[p.rot as usize][x] & bit != 0 {
            return true;
        }
        if !matches!(p.piece, Piece::I | Piece::S | Piece::Z) {
            return false;
        }
        match p.rot {
            0 => masks[2][x] & (bit >> 1) != 0,
            1 => masks[3][x + 1] & bit != 0,
            2 => masks[0][x] & (bit << 1) != 0,
            _ => masks[1][x - 1] & bit != 0,
        }
    })
}

pub(super) fn check(board: &Board, spawn: PieceState, limit: u8, expected: &BTreeSet<Cells>) {
    let all = geometry(board, spawn);
    let actual: BTreeSet<_> = match filter(board, spawn, limit) {
        Some(keep) => all.iter().filter(keep).map(cells).collect(),
        None => all.iter().map(cells).collect(),
    };
    assert_eq!(
        &actual, expected,
        "{spawn:?} limit {limit} {:?}",
        board.cols
    );
}
