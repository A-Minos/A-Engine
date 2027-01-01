//! A straight flight followed by same-cut taps can settle an extra landing
//! without searching the other columns. The timing bound applies to every
//! approach; the witness must reach it with the actual frame accumulator.
use super::{
    DownKicks, Envelope, Flights, InputEvent, InputKey, KeyEdge, OpenBranch, OutputKey, PieceState,
    RealtimeGame, Spin, Time, height_origin, reach_flight, rotation_key, tap,
};
use crate::movegen::timed::{ROUNDING, ROW, Start};
use crate::realtime::{LOCK_DELAY_FRAMES, MAX_LOCK_RESETS, free_fall_y, turn_pairs};
use crate::{Duration, Piece};

pub(super) enum Flight {
    Drop,
    At {
        arrive: Time,
        soft: Time,
        lowest: i8,
    },
    Slam {
        at: Time,
        open: bool,
    },
    PastDeadline,
    Search,
}

impl OpenBranch<'_> {
    // Spin is set on support. Plain locks admit the whole hard-drop
    // ray. The alternate horizontal I/S/Z origin is one row higher.
    pub(super) fn entry_ceiling(&self, state: PieceState, spin: Spin) -> i8 {
        let y = if spin == Spin::None {
            self.map().highest_entry(state)
        } else {
            state.y
        };
        y + i8::from(state.rot == 0 && matches!(state.piece, Piece::I | Piece::S | Piece::Z))
    }
}

impl RealtimeGame {
    pub(super) fn flight_cut(
        &self,
        branch: &OpenBranch,
        top: i8,
        down: DownKicks,
        state: PieceState,
        spin: Spin,
        deadline: Time,
    ) -> Flight {
        let hold = branch.hold;
        let target = branch.entry_ceiling(state, spin);
        // An earlier path must first reach either that column or the
        // origin of a downward kick. Before that all progress is bounded
        // by the air budget, including possible phase resets.
        let from = branch.spawn.y;
        let rows = from - target.max(down.highest());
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
        let stale = !hold && super::expiring(self.lock_resets, self.locking);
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
            return Flight::At {
                arrive,
                soft,
                lowest: i8::MIN,
            };
        }
        if self.timing.sdf == 41 {
            return Flight::At {
                arrive: cut(1),
                soft: self.now,
                lowest: i8::MIN,
            };
        }
        let mut arrival = self.air_beats(branch, start, rows, budget);
        // This is the first cut that can reach a downward kick. Before
        // another wait, only kicks can cross the remaining row boundaries.
        // Check for a newly enabled slam below, including this cut.
        if let Some((beat, lowest)) = arrival
            && lowest > target
            && !down.covers(lowest, target)
        {
            arrival = (beat < budget).then(|| {
                // Only the witness flies straight. If even a full charge
                // cannot reach the entrance by the next cut, look for a
                // kick from above it instead of trying a deeper column.
                let lowest = self
                    .air_beats(branch, start, from - target, beat + 1)
                    .map_or(target + 1, |(_, low)| low);
                (beat + 1, lowest)
            });
        }
        // Before the first possible airborne entry the only shortcut is
        // an instant shift or Hold. If enabled in time, try that cut first.
        let before = arrival.map_or(budget, |(beats, _)| beats - 1);
        if u64::from(before) * 5 >= 50 - self.now.ticks() % 50
            && let Some(at) = self.clock().first_slam(before, self.handling)
        {
            // If even maximum charge stays above the stack, the final
            // shift has the same unobstructed run as a slam at spawn.
            let beats = ((at - self.now).ticks() / 5) as u16;
            // A vertical pose can already be supported at spawn when
            // the stack is level with the origin. Replay that approach.
            let open = from > top && self.air_beats(branch, start, from - top, beats).is_none();
            return Flight::Slam { at, open };
        }
        match arrival {
            Some((beats, lowest)) => Flight::At {
                arrive: cut(beats),
                soft: self.now,
                lowest,
            },
            None => Flight::PastDeadline,
        }
    }

    // First possible crossing without a downward kick or slam, and the
    // lowest origin to try on that cut. A lower entrance needs a kick.
    fn air_beats(
        &self,
        branch: &OpenBranch,
        start: Start,
        rows: i8,
        budget: u16,
    ) -> Option<(u16, i8)> {
        let from = branch.spawn.y;
        let sdf = self.timing.sdf as u8;
        let (beats, excess) = start.air_entry(from, rows, sdf, budget)?;
        // Initial rounding grants up to one microcell, then up to three
        // per beat (two for drift plus the ceiling). A restored boost
        // may also be spent while kicks can still reset the phase.
        let fall = branch.fall;
        if excess > 1 + 3 * u32::from(beats) && !(fall.total <= 30 && fall.turns > 30) {
            return Some((beats, from - rows - (excess / ROW) as i8));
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
        if far > target {
            Some((beats, (origin - far.ceil()) as i8))
        } else {
            // The extra cut has no computed height bound.
            (beats < budget).then(|| (beats + 1, i8::MIN))
        }
    }

    // A high stack can leave a single shaft open. Approach the entry
    // at spawn height via an in-place turn, then use the same flight
    // and final-cut controls as on a completely open board.
    pub(super) fn projected_flight(
        &self,
        branch: &OpenBranch,
        envelope: &Envelope,
        key: OutputKey,
        flights: &mut Flights,
        inputs: &mut Vec<InputEvent>,
        prefix: &[InputEvent],
    ) -> Option<(Time, PieceState)> {
        let finite = self.safe_lock_steps <= 1 && self.timing.sdf != 41 && !branch.instant;
        if branch.vertical_minis || !finite && flights.is_empty() {
            return None;
        }
        envelope.through_air(key, inputs, |entry, t, inputs| {
            reach_flight(flights, entry, t, inputs, |inputs, start| {
                let mut from = branch.spawn;
                if !finite || entry.y >= from.y {
                    return false;
                }
                let map = branch.map();
                let top = PieceState { y: from.y, ..entry };
                if map.collides(&top) || map.drop_y(&top) > entry.y {
                    return false;
                }
                // Walk back in the exit orientation until a wall forces
                // the remaining shifts to use the initial orientation.
                let dx = (entry.x - from.x).signum();
                let mut pivot = top;
                while pivot.x != from.x && !map.collides(&pivot.offset(-dx, 0)) {
                    pivot.x -= dx;
                }
                while from.x != pivot.x {
                    from.x += dx;
                    if map.collides(&from) {
                        return false;
                    }
                }
                branch.align(inputs, prefix, self.now, pivot.x, entry);
                self.fly(branch, entry, t, self.now, inputs, start)
            })
        })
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
        let sideways = |dx| {
            if dx < 0 {
                InputKey::MoveLeft
            } else {
                InputKey::MoveRight
            }
        };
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
            && beats > 0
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
            let mandatory = 1 + u64::from(boundary != 0);
            let base = 0.05 * sdf;
            let minimum =
                || (((lower + error - boost) / base).ceil() as u64).clamp(mandatory, beats);
            let (cuts, last, prior, total) = if gravity <= 0.05 {
                // Even a full frame only earns the minimum. Every cut
                // contributes that same amount, regardless of its span.
                let cuts = minimum();
                let last = (cuts - 1).max(boundary);
                let total = boost + cuts as f64 * base;
                if total + error < lower {
                    return false;
                }
                (cuts, last, (cuts - 1) as f64 * base, total)
            } else {
                let prior = if boundary == 0 {
                    0.
                } else {
                    soft_fall(self.gravity, boundary)
                };
                let total = boost + prior + soft_fall(gravity, beats - boundary);
                if total <= lower + error && gravity <= 0.5 && mandatory < beats {
                    let cuts = minimum().max(2);
                    // Pack the cuts together, moving the final charge to the
                    // frame end if necessary. Only the last two spans may
                    // exceed one beat; all single beats earn exactly `base`.
                    let last = (cuts - 1).max(boundary);
                    let singles = cuts - 2;
                    let prior = singles as f64 * base + soft_fall(self.gravity, last - singles);
                    let total = boost + prior + soft_fall(gravity, beats - last);
                    (cuts, last, prior, total)
                } else {
                    (mandatory, boundary, prior, total)
                }
            };
            let before = prior + last as f64 * 1.65 + error;
            // The first 15 pairs give no boost. Each subsequent pair adds
            // one row per frame, up to the 63-turn cap. Keep a pair at a
            // soft-only cut so the controller integrates that segment.
            let span = (beats - last) as f64;
            let base = total - span * 1.65;
            let need = lower + error - base;
            let pairs = if need < 0. {
                1
            } else {
                16 + (need * 10. / span) as usize
            };
            // A preceding full charge crossed at least one row and reset
            // the local count if this flight started at its record low.
            let maximum = if !airborne || last > 0 && branch.fall.low < from {
                total
            } else {
                let carried = if last == 0 {
                    branch.fall.turns + u8::from(branch.spawn.rot != entry.rot)
                } else {
                    0
                };
                let turns = (usize::from(carried) + 2 * pairs).min(63);
                base + turns.saturating_sub(30) as f64 * 0.05 * span
            };
            if total > lower + error
                && before < lower
                && (!airborne || maximum + error < lower + 1.)
                && let Some((dx, rot)) = [0, -1, 1].into_iter().find_map(|dx| {
                    // The inverted T one row up lies entirely in the
                    // clear rays of the horizontal approach to a Mini.
                    if branch.vertical_minis {
                        return Some((0, 2));
                    }
                    // A wall or a narrow shaft may block every turn.
                    // Fly one column over until the last charge instead.
                    let map = branch.map();
                    let site = PieceState {
                        y: from,
                        ..entry.offset(dx, 0)
                    };
                    let floor = height_origin(entry.piece) - y - before;
                    // Even a fractional step probes the next row. Keep
                    // that row free in the column we descend through.
                    if dx != 0
                        && (map.collides(&site) || f64::from(map.drop_y(&site)) + 1. >= floor)
                    {
                        return None;
                    }
                    [2, 1, 3].into_iter().find_map(|d| {
                        let rot = (entry.rot + d) % 4;
                        let alt = PieceState { rot, ..site };
                        (!map.collides(&alt) && f64::from(map.drop_y(&alt)) <= floor)
                            .then_some((dx, rot))
                    })
                })
            {
                inputs.reserve(6 + 128 * (cuts - 1) as usize + 4 * pairs);
                inputs.push(InputEvent {
                    at: self.now,
                    key: InputKey::SoftDrop,
                    edge: KeyEdge::Down,
                });
                if dx != 0 {
                    inputs.extend_from_slice(&tap(self.now, sideways(dx)));
                }
                let pair = [rotation_key(entry.rot, rot), rotation_key(rot, entry.rot)];
                for i in 0..cuts - 1 {
                    turn_pairs(inputs, self.now + Duration::from_subframes(i), pair, 32);
                }
                let at = self.now + Duration::from_subframes(last);
                turn_pairs(inputs, at, pair, pairs);
                if dx != 0 {
                    inputs.extend_from_slice(&tap(at, sideways(-dx)));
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
            debug_assert_eq!(e.at, g.now);
            g.apply_edge(e.key, e.edge, None);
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
                let Some((dx, pair)) = crate::movegen::timed::charge_site(
                    |p| branch.board.collides_active(p),
                    pose,
                    g.total_rotations > 30,
                ) else {
                    return false;
                };
                if dx != 0 {
                    inputs.extend_from_slice(&tap(g.now, sideways(dx)));
                }
                turn_pairs(inputs, g.now, pair, usize::from(taps / 2));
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
