//! Direct hard drops take zero beats. For the other outcomes, search
//! backwards from the required last edge until a top landing is reached.
//! A successful sideways tap with infinite soft drop can reach that landing
//! immediately with May20G; otherwise it costs one beat. Beyond one beat,
//! use the phase-aware search rather than assuming two rows per beat.
use super::*;

// All legal positions above a rest until the first obstruction.
fn column(bit: u32, valid: u32) -> u32 {
    let above = bit.wrapping_neg();
    let stop = above & !valid;
    above & stop.wrapping_sub(1) & valid
}

fn kicks(
    piece: Piece,
    free: &Planes,
    x: usize,
    r: usize,
    target: u32,
    filter: Option<(Spin, bool)>,
    set: &mut Mask,
) {
    if piece == Piece::O {
        return;
    }
    let valid = &free[r];
    for from in rotation_targets(r as u8) {
        let source = &free[from as usize];
        for (i, (dx, dy)) in kick_offsets(piece, from, r as u8).enumerate() {
            if let Some((spin, facing)) = filter
                && (spin == Spin::Full) != (facing || grants_full_override(i as u8 + 2))
            {
                continue;
            }
            let sx = (x as i8 - dx) as usize;
            if sx >= W {
                continue;
            }
            let origins = source[sx] & !valid[sx] & shift(target, -dy) & !set[sx];
            if origins != 0 {
                let earlier = kick_offsets(piece, from, r as u8).take(i);
                set[sx] |= exclude_earlier(valid, sx, origins, earlier);
            }
        }
    }
}

struct Reverse<'a> {
    piece: Piece,
    free: &'a Planes,
    starts: Mask,
    instant: bool,
    two_rows: bool,
}
impl Reverse<'_> {
    fn hits(&self, want: &mut Mask) -> bool {
        let mut done = [0; W];
        loop {
            let mut work = false;
            for x in 0..W {
                let incoming = want[x] & !done[x];
                if incoming == 0 {
                    continue;
                }
                if incoming & self.starts[x] != 0 {
                    return true;
                }
                done[x] |= incoming;
                work = true;
                for (r, v) in self.free.iter().enumerate() {
                    let at = incoming & v[x];
                    if at == 0 {
                        continue;
                    }
                    let mut sideways = at;
                    if self.instant {
                        let mut rest = at & !(v[x] << 1);
                        while rest != 0 {
                            sideways |= column(rest & rest.wrapping_neg(), v[x]);
                            rest &= rest - 1;
                        }
                    }
                    if x > 0 {
                        want[x - 1] |= sideways & v[x - 1];
                        if want[x - 1] & self.starts[x - 1] != 0 {
                            return true;
                        }
                    }
                    if x + 1 < W {
                        want[x + 1] |= sideways & v[x + 1];
                        if want[x + 1] & self.starts[x + 1] != 0 {
                            return true;
                        }
                    }
                    kicks(self.piece, self.free, x, r, at, None, want);
                }
            }
            if !work {
                return false;
            }
        }
    }

    fn time(&self, mut want: Mask) -> Option<u16> {
        if self.hits(&mut want) {
            return Some(if self.instant { 0 } else { 1 });
        }
        if !self.instant {
            return None;
        }
        // Undo one positive-time edge: an infinite soft drop to support,
        // or a natural crossing of one or two rows at low gravity.
        let mut prev = [0; W];
        for x in 0..W {
            if want[x] == 0 {
                continue;
            }
            for v in self.free {
                let at = want[x] & v[x];
                let one = (at << 1) & v[x];
                prev[x] |= one;
                if self.two_rows {
                    prev[x] |= (one << 1) & v[x];
                }
                let mut rest = at & !(v[x] << 1);
                while rest != 0 {
                    prev[x] |= column(rest & rest.wrapping_neg(), v[x]);
                    rest &= rest - 1;
                }
            }
        }
        self.hits(&mut prev).then_some(1)
    }
}

#[inline(never)]
pub(super) fn time_extras(
    piece: Piece,
    timing: Timing<'_>,
    free: &Planes,
    direct: &Planes,
    goals: [&Planes; 3],
    board: &[u32; 16],
) {
    let Timing {
        instant,
        start,
        late,
    } = timing;
    let starts = std::array::from_fn(|x| direct[0][x] | direct[1][x] | direct[2][x] | direct[3][x]);
    let graph = Reverse {
        piece,
        free,
        starts,
        instant,
        two_rows: start.phase + start.clock.fall_bound(41) > 2 * timed::ROW,
    };
    for (r, v) in free.iter().enumerate() {
        for x in 0..W {
            let mut todo = (goals[0][r][x] & !direct[r][x]) | goals[1][r][x] | goals[2][r][x];
            while todo != 0 {
                let bit = todo & todo.wrapping_neg();
                todo &= todo - 1;
                let mut corner = false;
                let mut facing = false;
                if piece == Piece::T {
                    let (three, front) = corners(board, x);
                    corner = three & bit != 0;
                    facing = front[r] & bit != 0;
                }
                for spin in [Spin::None, Spin::Mini, Spin::Full] {
                    if goals[spin as usize][r][x] & bit == 0
                        || spin == Spin::None && direct[r][x] & bit != 0
                    {
                        continue;
                    }
                    let mut want = [0; W];
                    // A T-spin needs a successful final rotation. A normal
                    // hard drop can start anywhere in the same clear interval.
                    if corner && spin != Spin::None {
                        if facing == (spin == Spin::Full)
                            && rotation_targets(r as u8)
                                .iter()
                                .any(|&from| free[from as usize][x] & bit != 0)
                        {
                            want[x] = bit;
                        }
                        kicks(piece, free, x, r, bit, Some((spin, facing)), &mut want);
                    } else {
                        want[x] = column(bit, v[x]);
                        if corner && (v[x - 1] | v[x + 1]) & bit == 0 {
                            want[x] &= !bit;
                        }
                        if matches!(piece, Piece::I | Piece::S | Piece::Z) {
                            if r == 0 {
                                want[x] |= want[x] << 1;
                            } else {
                                want[x + 1] = want[x];
                            }
                        }
                    }
                    if instant && want[x] & starts[x] != 0 {
                        continue;
                    }
                    let Some(t) = graph.time(want) else {
                        let b = Board {
                            cols: std::array::from_fn(|x| board[x + 2] as u64),
                            ..Board::default()
                        };
                        // In open air a shift can already slam into every
                        // spawn column, including the Hold replacement.
                        timed::slow_bounds(&b, piece.spawn(), false, instant, start, late);
                        return;
                    };
                    if t != 0 {
                        let s = PieceState {
                            piece,
                            rot: r as u8,
                            x: x as i8 - 2,
                            y: bit.trailing_zeros() as i8 - 2,
                        };
                        late.push((output_key(&s, spin), t));
                    }
                }
            }
        }
    }
}
