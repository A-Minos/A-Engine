//! A straight flight followed by same-cut taps can settle an extra landing
//! without searching the other columns. The timing bound applies to every
//! approach; the witness must reach it with the actual frame accumulator.
use super::{
    InputEvent, InputKey, KeyEdge, OpenBranch, PieceState, RealtimeGame, Spin, Time, height_origin,
    rotation_key, tap,
};
use crate::movegen::timed::{ROUNDING, Start};
use crate::realtime::{LOCK_DELAY_FRAMES, MAX_LOCK_RESETS, free_fall_y};
use crate::{Duration, Piece};

pub(super) enum Flight {
    Drop,
    At { arrive: Time, soft: Time },
    Slam { at: Time, open: bool },
    PastDeadline,
    Search,
}

#[inline(always)]
pub(super) fn turn_pairs(inputs: &mut Vec<InputEvent>, at: Time, from: u8, via: u8, pairs: usize) {
    let a = tap(at, rotation_key(from, via));
    let b = tap(at, rotation_key(via, from));
    let start = inputs.len();
    let batch = [[a[0], a[1], b[0], b[1]]; 4];
    let mut written = pairs.min(batch.len());
    inputs.extend_from_slice(batch[..written].as_flattened());
    // Doubling the written prefix copies timestamps and both edges in bulk.
    while written < pairs {
        let count = written.min(pairs - written);
        inputs.extend_from_within(start..start + 4 * count);
        written += count;
    }
}

impl RealtimeGame {
    pub(super) fn flight_cut(
        &self,
        branch: &OpenBranch,
        down: i8,
        mut state: PieceState,
        spin: Spin,
        deadline: Time,
    ) -> Flight {
        let hold = branch.hold;
        // A spin is set on support. For a plain lock, include the entire
        // unobstructed column from which a hard drop gives these cells.
        if spin == Spin::None {
            state.y = branch.map().highest_entry(state);
        }
        if state.rot == 0 && matches!(state.piece, Piece::I | Piece::S | Piece::Z) {
            state.y += 1;
        }
        // An earlier path must first reach either that column or the
        // origin of a downward kick. Before that all progress is bounded
        // by the air budget, including possible phase resets.
        let from = branch.spawn.y;
        let rows = from - state.y.max(down);
        if rows <= 0 {
            return Flight::Search;
        }
        let start = if hold {
            Start::fresh(self.clock())
        } else {
            Start::live(self.clock(), branch.fall)
        };
        let budget = ((deadline - self.now).ticks() / 5).min(u16::MAX.into()) as u16;
        let cut = |beats: u16| self.now + Duration::from_subframes(beats.into());
        // If even the shortest soft segment overshoots every column,
        // an expiring lock delay makes it a terminal edge. A new low
        // clears the counters, but only a subsequent tap clears the timer.
        let stale = !hold
            && self.locking + (0.1 - f64::EPSILON) > LOCK_DELAY_FRAMES
            && self.lock_resets + 1 >= MAX_LOCK_RESETS;
        if stale
            && (self.timing.sdf == 41
                || self.gravity / 10. * f64::from(self.handling.sdf)
                    > f64::from(from - branch.map().lowest_origin()) + 0.000003)
        {
            let low =
                (i16::from(from) - i16::from(self.lowest_y) + 1).clamp(1, i16::from(rows)) as i8;
            let Some((first, _)) = start.air_entry(from, low, 41, budget) else {
                return Flight::Search;
            };
            let soft = cut(first);
            let arrive = if start.air_entry(from, rows, 41, first).is_some() {
                soft
            } else if first < budget {
                cut(first + 1)
            } else {
                return Flight::Search;
            };
            return Flight::At { arrive, soft };
        }
        if self.timing.sdf == 41 {
            return Flight::At {
                arrive: cut(1),
                soft: self.now,
            };
        }
        let arrival = self.air_beats(branch, start, rows, budget);
        // Before the first possible airborne entry the only shortcut is
        // an instant shift or Hold. If enabled in time, try that cut first.
        let before = arrival.map_or(budget, |beats| beats - 1);
        if u64::from(before) * 5 >= 50 - self.now.ticks() % 50
            && let Some(at) = self.clock().first_slam(before, self.handling)
        {
            // If even maximum charge stays above the stack, the final
            // shift has the same unobstructed run as a slam at spawn.
            let beats = ((at - self.now).ticks() / 5) as u16;
            let open = self
                .air_beats(branch, start, from - branch.top, beats)
                .is_none();
            return Flight::Slam { at, open };
        }
        match arrival {
            Some(beats) => Flight::At {
                arrive: cut(beats),
                soft: self.now,
            },
            None => Flight::PastDeadline,
        }
    }

    // Lower bound on the time to cross `rows` without a downward kick
    // or slam. Use it both for the entry row and for open-air clearance.
    fn air_beats(&self, branch: &OpenBranch, start: Start, rows: i8, budget: u16) -> Option<u16> {
        let from = branch.spawn.y;
        let sdf = self.timing.sdf as u8;
        let (beats, excess) = start.air_entry(from, rows, sdf, budget)?;
        // Initial rounding grants up to one microcell, then up to three
        // per beat (two for drift plus the ceiling). A restored boost
        // may also be spent while kicks can still reset the phase.
        let fall = branch.fall;
        if excess > 1 + 3 * u32::from(beats) && !(fall.total <= 30 && fall.turns > 30) {
            return Some(beats);
        }

        // Rounded free fall is monotone in height and distance. Propagate
        // the farthest possible height from every cut in this frame.
        let origin = height_origin(branch.spawn.piece);
        let mut far = fall.raw_y;
        // As long as a phase reset is possible, the boost cannot exceed
        // the initial excess of local turns over lifetime rotations.
        let retained = if fall.total <= 30 {
            far = far.max(far.floor() + 0.1);
            Some(f64::from(fall.turns.saturating_sub(fall.total).min(33)))
        } else {
            None
        };
        let mut gravity = self.gravity;
        let mut launch = [0.; 10];
        let mut sub = (self.now.ticks() % 50 / 5) as usize;
        let mut first = sub;
        for beat in 1..=beats {
            launch[sub] = far;
            sub += 1;
            for (i, &y) in launch.iter().enumerate().take(sub).skip(first) {
                let frames = sub as f64 / 10. - i as f64 / 10.;
                let fall = (gravity * frames).max(0.05) * f64::from(sdf);
                far = far.max(free_fall_y(y, fall + 0.5 * frames * 33.));
                if let Some(extra) = retained {
                    let kept = free_fall_y(y, fall + 0.5 * frames * extra);
                    far = far.max(kept.floor() + 0.1);
                }
            }
            if sub == 10 {
                let end = self.now + Duration::from_subframes(beat.into());
                crate::rules::finish_gravity_frame(&mut gravity, end.logic_frame_floor());
                first = 0;
                sub = 0;
            }
        }
        let target = origin - f64::from(from - rows) - 1.;
        let earliest = beats + u16::from(far <= target);
        (earliest <= budget).then_some(earliest)
    }

    pub(super) fn fly(
        &self,
        branch: &OpenBranch,
        entry: PieceState,
        arrive: Time,
        soft: Time,
        inputs: &mut Vec<InputEvent>,
        start: usize,
    ) -> bool {
        let hold = branch.hold;
        let support = if branch.vertical_minis {
            entry.y
        } else {
            branch.map().drop_y(&entry)
        };
        let airborne = entry.y > support;
        let beats = (arrive - self.now).ticks() / 5;

        // Full charge gives 1.65 rows per beat, plus the larger of
        // gravity and the soft minimum for each segment. The frame end
        // is a mandatory cut, with its own gravity on either side.
        let frame = (50 - self.now.ticks() % 50) / 5;
        let mut gravity = self.gravity;
        let boundary = if beats > frame {
            crate::rules::finish_gravity_frame(&mut gravity, self.now.logic_frame_floor() + 1);
            frame
        } else {
            0
        };
        if self.timing.sdf != 41
            && beats <= frame + 10
            && (hold || entry.y < self.lowest_y && self.locking < LOCK_DELAY_FRAMES - 1.)
        {
            let from = branch.spawn.y;
            let y = branch.fall.raw_y;
            let lower = height_origin(entry.piece) - f64::from(entry.y) - y - 1.;
            let error = ROUNDING * beats as f64;
            let sdf = f64::from(self.handling.sdf);
            let boost = 1.65 * beats as f64;
            let soft_fall = |g: f64, n: u64| (g * (n as f64 / 10.)).max(0.05) * sdf;
            // Try one continuous charge per frame. Below 0.5G, splitting
            // off individual beats can earn additional soft minima.
            let mut cuts = 1 + u64::from(boundary != 0);
            let mut last = boundary;
            let mut prior = if boundary == 0 {
                0.
            } else {
                soft_fall(self.gravity, boundary)
            };
            let mut total = boost + prior + soft_fall(gravity, beats - last);
            if total <= lower + error && gravity <= 0.5 && cuts < beats {
                let base = 0.05 * sdf;
                cuts = (((lower + error - boost) / base).ceil() as u64).clamp(2, beats);
                // Pack the cuts together, moving the final charge to the
                // frame end if necessary. Only the last two spans may
                // exceed one beat; all single beats earn exactly `base`.
                last = (cuts - 1).max(boundary);
                let singles = cuts - 2;
                prior = singles as f64 * base + soft_fall(self.gravity, last - singles);
                total = boost + prior + soft_fall(gravity, beats - last);
            }
            let before = prior + last as f64 * 1.65 + error;
            if total > lower + error
                && before < lower
                && (!airborne || total + error < lower + 1.)
                && let Some(rot) = [2, 1, 3].into_iter().find_map(|d| {
                    // The inverted T one row up lies entirely in the
                    // clear rays of the horizontal approach to a Mini.
                    if branch.vertical_minis {
                        return Some(2);
                    }
                    let map = branch.map();
                    let alt = PieceState {
                        rot: (entry.rot + d) % 4,
                        y: from,
                        ..entry
                    };
                    (!map.collides(&alt)
                        && y + before <= height_origin(entry.piece) - f64::from(map.drop_y(&alt)))
                    .then_some(alt.rot)
                })
            {
                inputs.reserve(2 + 128 * cuts as usize);
                inputs.push(InputEvent {
                    at: self.now,
                    key: InputKey::SoftDrop,
                    edge: KeyEdge::Down,
                });
                for i in (0..cuts - 1).chain(std::iter::once(last)) {
                    turn_pairs(
                        inputs,
                        self.now + Duration::from_subframes(i),
                        entry.rot,
                        rot,
                        32,
                    );
                }
                inputs.push(InputEvent {
                    at: arrive,
                    key: InputKey::SoftDrop,
                    edge: KeyEdge::Up,
                });
                return true;
            }
        }

        inputs.reserve(2 + 128 * beats as usize);
        let mut g = self.clone();
        for &e in &inputs[start..] {
            if g.input(e).is_err() {
                return false;
            }
        }
        while g.now < arrive {
            // An earlier slam would invalidate the free-flight bound.
            if g.is_20g(true) {
                return false;
            }
            if g.now == soft {
                inputs.push(InputEvent {
                    at: g.now,
                    key: InputKey::SoftDrop,
                    edge: KeyEdge::Down,
                });
                g.soft_drop_held = true;
            }
            // Merge the tail if one charge can cross the last rows in
            // this frame. There may be no room to turn inside the shaft.
            let room = height_origin(entry.piece) - f64::from(entry.y) - g.falling_y;
            let frame = 50 - g.now.ticks() % 50;
            let ticks = if g.now < soft {
                (soft - g.now).ticks().min(frame)
            } else {
                (arrive - g.now).ticks()
            };
            let frames = ticks as f64 / 50.;
            let natural = g.gravity * frames;
            let mut base = if !g.soft_drop_held {
                natural
            } else if g.timing.sdf == 41 {
                400. * frames
            } else {
                natural.max(0.05) * f64::from(g.handling.sdf)
            };
            // A single long charge can overshoot support and lock before
            // the exit tap. Give a stale timer a new low and another tap
            // to clear it before merging the remainder.
            let stale =
                g.locking + frames > LOCK_DELAY_FRAMES && g.lock_resets + 1 >= MAX_LOCK_RESETS;
            let next =
                if g.now < soft || !stale && ticks <= frame && base + 16.5 * frames > room - 1. {
                    g.now + Duration::from_ticks(ticks)
                } else {
                    g.now + Duration::from_subframes(1)
                };
            let pose = g.game.active();
            if pose.y <= entry.y {
                return false;
            }
            let mut taps = 64;
            if next == arrive && airborne {
                // Aim at the middle of the entry row. A rotation pair
                // contributes one cell per frame above the first 30 turns.
                if base >= room && g.soft_drop_held {
                    inputs.push(InputEvent {
                        at: g.now,
                        key: InputKey::SoftDrop,
                        edge: KeyEdge::Up,
                    });
                    g.soft_drop_held = false;
                    base = natural;
                }
                taps = 2 * (15 + ((room - 0.5 - base) / frames).round().clamp(0., 17.) as u8);
            }
            if next == arrive && base > room - 1. {
                taps = if g.locking + frames > LOCK_DELAY_FRAMES {
                    2
                } else {
                    0
                };
            }
            if taps == 0 {
                // No space to turn is needed. Still cut the preceding
                // segment unless an edge or frame end already did so.
                if g.soft_drop_held && g.now != soft && !g.now.ticks().is_multiple_of(50) {
                    let [down, up] = tap(g.now, InputKey::SoftDrop);
                    inputs.extend_from_slice(&[up, down]);
                }
            } else {
                // In a narrow shaft an adjacent column may have room for
                // the same in-place pair. Return before time advances.
                let Some((dx, rot, _)) =
                    crate::movegen::timed::charge_site(branch.board, pose, g.total_rotations > 30)
                else {
                    return false;
                };
                let sideways = |dx| {
                    if dx < 0 {
                        InputKey::MoveLeft
                    } else {
                        InputKey::MoveRight
                    }
                };
                if dx != 0 {
                    inputs.extend_from_slice(&tap(g.now, sideways(dx)));
                }
                turn_pairs(inputs, g.now, pose.rot, rot, usize::from(taps / 2));
                g.count_turns(taps);
                if dx != 0 {
                    inputs.extend_from_slice(&tap(g.now, sideways(-dx)));
                    g.lock_resets = (g.lock_resets + 2).min(31);
                }
            }
            if g.advance_motion(next, Some((pose.y - support) as u8)) {
                return false;
            }
            if next.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut g.gravity, next.logic_frame_floor());
            }
        }
        if g.soft_drop_held {
            inputs.push(InputEvent {
                at: arrive,
                key: InputKey::SoftDrop,
                edge: KeyEdge::Up,
            });
        }
        g.game.active() == entry
    }
}
