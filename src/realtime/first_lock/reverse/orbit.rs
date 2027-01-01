//! A capped launch near an integral speed may need many complete
//! frames to enter a narrow opening. Price the fractional drift, including
//! where each uncut flight can start, before building its tap sequence.
//!
//! With no lower record available, any overshoot locks immediately.
//! First find a cut in the graph where entry must be a live contact.
//! A phase bound rules out earlier waits. A concrete route that attains
//! it settles the entry and the next beat, or leaves the query intact
//! for the ordinary search.
use super::super::{
    Action, FirstLockTable, InputEvent, InputKey, KeyEdge, Link, Node, Pending, Rows, Search, Time,
    VisitSet, immediate, rotation_key, tap,
};
use super::{Body, Graph, MAX_LOCK_RESETS, Need, ROW, TURN_STEP, VecDeque, flight, minimum_probe};
use crate::realtime::{RealtimeGame, free_fall_y, height_origin};

mod decline;

#[derive(Clone, Copy)]
enum Launch {
    // On a rising trajectory, find the charge at the first chosen shaft.
    Rising(Node),
    // The descending trajectory already has an exact path to full charge.
    Charged(usize),
}

#[derive(Clone, Copy, Default)]
struct Step {
    beats: usize,
    // Bit y+3 marks a launch row attaining this bound.
    rows: u64,
    // End cell after paying the nominal rows. ROW marks a crossing.
    phase: u32,
}

struct Plan {
    prefix_phase: u32,
    prefix_beats: u32,
    steps: Vec<(Step, u32)>,
}

impl Plan {
    // A shared row can repeat the same climb after each descent. Keep
    // the crossing itself separate: it must land on the actual support.
    fn push(&mut self, step: Step, count: u32) {
        if let Some((last, n)) = self.steps.last_mut()
            && last.beats == step.beats
            && last.rows & step.rows != 0
            && step.phase < ROW
            && last.phase < ROW
        {
            last.rows &= step.rows;
            last.phase = step.phase;
            *n += count;
        } else {
            // A single-beat return between long flights need not go
            // back to the exit. Keep the neighboring shafts that attain
            // every cell of the return, if either can serve it.
            if step.beats > 1
                && let [.., (before, _), (middle, _)] = self.steps.as_mut_slice()
                && before.beats > 1
                && middle.beats == 1
                && middle.rows & (before.rows | step.rows) != 0
            {
                middle.rows &= before.rows | step.rows;
            }
            self.steps.push((step, count));
        }
    }

    #[inline]
    fn push_ties(&mut self, cell: &mut u32, beats: u32, inc: u32, slots: &[u64]) {
        for &rows in slots {
            *cell += inc;
            self.push(
                Step {
                    beats: beats as usize,
                    rows,
                    phase: *cell,
                },
                1,
            );
        }
    }

    // The whole steps put every rounding probe strictly inside its
    // integer row. A translation by 1/64 row is an even number of ulps
    // there and exactly 15625 microcells after scaling. Check that the
    // scaled probes also stay in one exponent, allowing a cell around
    // the half-cell threshold. Thus even ties round identically.
    fn repeat_ties(&mut self, base: f64, opening: u32, shift: u32, limit: u32, inc: u32) -> bool {
        let start = self
            .steps
            .partition_point(|(step, _)| step.phase <= opening);
        let mut rows = self.steps[start..].iter().fold(0, |r, (s, _)| r | s.rows);
        while rows != 0 {
            let y = base - f64::from(rows.trailing_zeros());
            rows &= rows - 1;
            let lo = y * f64::from(ROW) + f64::from(opening - 1);
            let hi = y * f64::from(ROW) + f64::from(limit + 1);
            if y < 1. || lo.to_bits() >> 52 != hi.to_bits() >> 52 {
                return false;
            }
        }

        // The first run can include launches before this block. Price
        // just the translated portion and keep all its input cuts.
        let mut current = opening + shift;
        let end = self.steps.len() - 1;
        // push may merge the seam into the template's final run.
        let last = self.steps[end].0;
        let mut offset = shift;
        while current < limit {
            for i in start..=end {
                let mut step = if i == end { last } else { self.steps[i].0 };
                step.phase = (step.phase + offset).min(limit);
                self.push(step, (step.phase - current) / inc);
                current = step.phase;
                if current == limit {
                    break;
                }
            }
            offset += shift;
        }
        true
    }
}

struct Shafts {
    whole: usize,
    // Possible launch rows by duration, and the rows entering a goal.
    launches: [u64; 10],
    // Launches which must spend the preceding beat without gaining
    // a cell before they can win a rounding tie.
    fed_late: [u64; 10],
    exit: u64,
    // Longest potential wait below full charge, and the maximum
    // first-beat phase on those approaches.
    slow_span: usize,
    first_phase: u32,
}

// Two adjacent launches in the same shaft, with the same respective
// rounding as the deep shaft and the exit. A single beat from the
// upper launch can feed the lower one without any return taps.
struct Shuttle {
    exit: u64,
    deep: u64,
    launch: u64,
    landing: u64,
    repeat: u64,
    last: u64,
}

impl Shuttle {
    fn select(&mut self, slots: &mut [u64; 10]) {
        for rows in slots {
            let consecutive = self.last & (self.landing | self.repeat) != 0;
            let nearby = consecutive || self.last == self.launch;
            *rows = if *rows & self.deep != 0 {
                if nearby { self.launch } else { self.deep }
            } else if *rows & self.exit != 0 && (nearby || *rows == self.exit) {
                // Only the first descent can coast from the upper
                // launch. Turn back on a nearby row for repeats.
                if consecutive {
                    self.repeat
                } else {
                    self.landing
                }
            } else {
                // Stay in the high shafts until a tie needs the exit.
                *rows & !self.exit
            };
            self.last = *rows;
        }
    }
}

impl Shafts {
    // Every wait begins with a whole step. The rounded opening cell is
    // an upper bound at every height. Only half-microcell ties depend on
    // the actual row where the fractional step is evaluated.
    fn after(&self, origin: f64, cell: u32, speed: f64, width: usize, rows: u64) -> (u32, u64) {
        let full = (width * self.whole) as f64;
        let add = (speed - full) * f64::from(ROW);
        let hi = (add + 0.5001) as u32;
        if (add + 0.4999) as u32 == hi {
            return (cell + hi, rows);
        }
        // The whole steps have already rounded the absolute start to
        // an integer number of microcells. For the fractional step we
        // only need to distinguish the two neighbors across the tie.
        if cell + hi > ROW {
            return (ROW, rows);
        }
        let mut allowed = rows;
        let mut hits = 0;
        while allowed != 0 {
            let bit = allowed.trailing_zeros();
            allowed &= allowed - 1;
            let base = (origin + 2. + full - f64::from(bit)) * f64::from(ROW) + f64::from(cell);
            if Self::wins(base, speed - full, hi) {
                hits |= 1 << bit;
            }
        }
        if hits == 0 {
            (cell + hi - 1, rows)
        } else {
            (cell + hi, hits)
        }
    }

    fn wins(base: f64, fraction: f64, hi: u32) -> bool {
        let moved = base / f64::from(ROW) + fraction;
        moved * f64::from(ROW) + 0.5 >= base + f64::from(hi)
    }

    fn precision(y: f64) -> Option<(u64, u64)> {
        let scale = (y * f64::from(ROW)).to_bits() >> 52;
        (y >= 1. && ((y + 1.) * f64::from(ROW)).to_bits() >> 52 == scale)
            .then_some((y.to_bits() >> 52, scale))
    }

    fn shuttle(&self, base: f64, deep: u64) -> Option<Shuttle> {
        let precision = |bit| Self::precision(base - f64::from(bit));
        let exit = self.exit.trailing_zeros();
        let shaft = deep.trailing_zeros();
        let low = precision(exit)?;
        let high = precision(shaft)?;
        let fall = self.whole as u32;
        let launch = (exit + fall + 1..=shaft).rev().find(|&bit| {
            self.launches[1] & (1 << bit) != 0
                && precision(bit) == Some(high)
                && precision(bit - fall) == Some(low)
        })?;
        let landing = launch - fall;
        let repeat = (exit..landing)
            .rev()
            .find(|&bit| self.launches[0] & (1 << bit) != 0 && precision(bit) == Some(low))?;
        Some(Shuttle {
            exit: 1 << exit,
            deep: 1 << shaft,
            launch: 1 << launch,
            landing: 1 << landing,
            repeat: 1 << repeat,
            last: 1 << launch,
        })
    }

    // An absolute launch rounded to a lattice of spacing u loses at
    // most u/2. Adding f to a lattice point advances it by at least
    // ceil(f/u - 1/2) steps, even on an even-mantissa tie. Stay above
    // the midpoint below the half-microcell boundary after scaling.
    fn all_phases(base: f64, fraction: f64, inc: u32) -> bool {
        let y = base / f64::from(ROW);
        if Self::precision(y).is_none() {
            return false;
        }
        let u = y.next_up() - y;
        let scaled = base.next_up() - base;
        let least = ((fraction / u - 0.5).ceil() - 0.5) * u * f64::from(ROW);
        least > f64::from(inc) - 0.5 - 0.5 * scaled
    }

    // Single beats try a witness per binary exponent, preferring the
    // exit and deepest shaft. Longer flights test every unfed launch.
    fn tied_launches(
        &self,
        origin: f64,
        gravity: f64,
        span: u32,
        inc: u32,
        offset: u32,
    ) -> (u64, impl FnMut(u32) -> [u64; 10]) {
        let full = (self.whole as u32 * span) as f64;
        let base = origin + 2. + full;
        let slot = span as usize - 1;
        let deep = *self.launches.iter().rfind(|&&rows| rows != 0).unwrap();
        let mut all = self.launches[slot] & !self.fed_late[slot];
        let mut probes = smallvec::SmallVec::<[(f64, u64); 8]>::new();
        let mut previous = None;
        while all != 0 {
            let bit = all.trailing_zeros();
            all &= all - 1;
            let row = 1u64 << bit;
            let y = base - f64::from(bit);
            let scaled = y * f64::from(ROW);
            // A whole-row translation preserves every rounding tie
            // when both the height and its scaled value keep the same
            // exponent. Do not pool a row that straddles a power of two.
            let group = if span == 1 {
                Some((y.to_bits() >> 52, 0))
            } else {
                Self::precision(y)
            };
            if group.is_some() && group == previous {
                let (base, mask) = probes.last_mut().unwrap();
                if span > 1 {
                    *mask |= row;
                } else {
                    let rank = |mask| (mask & self.exit != 0, mask & deep != 0);
                    if rank(row) > rank(*mask) {
                        *base = scaled;
                        *mask = row;
                    }
                }
            } else {
                probes.push((scaled, row));
            }
            previous = group;
        }
        let mut shuttle = if span == 1 {
            self.shuttle(base, deep)
        } else {
            None
        };
        let nearby = u64::MAX >> deep.leading_zeros();
        // Keep the two real endpoints for each slot. Test all of them
        // at one absolute launch height before moving to the next row.
        let per = (10 / span) as usize;
        let dt = u64::from(span);
        let mut rates = [0.; 10];
        for (j, rate) in rates.iter_mut().take(per).enumerate() {
            *rate = flight((u64::from(offset) + j as u64 * dt) * 5, gravity, dt)(63) - full;
        }
        let slowest = rates[..per].iter().copied().reduce(f64::min).unwrap();
        let uniform = probes
            .iter()
            .filter(|&&(base, _)| Self::all_phases(base, slowest, inc))
            .fold(0, |mask, &(_, rows)| mask | rows);
        let price = move |current| {
            let mut targets = [0; 10];
            for &(scaled, rows) in &probes {
                let first = scaled + f64::from(current);
                for j in 0..per {
                    if Self::wins(first + f64::from(j as u32 * inc), rates[j], inc) {
                        targets[j] |= rows;
                    }
                }
            }
            if let Some(shuttle) = &mut shuttle {
                shuttle.select(&mut targets);
            } else if span > 1 && self.launches[slot] & !nearby != 0 {
                // Avoid climbing beyond the deepest shaft when the
                // same tie can be won by a lower launch.
                for rows in &mut targets[..per] {
                    if *rows & nearby != 0 {
                        *rows &= nearby;
                    }
                }
            }
            targets
        };
        (uniform, price)
    }

    // None returns to exact search. An empty plan proves that the
    // entire window ends before any possible entry.
    fn schedule(&self, g: &RealtimeGame, b: Body, deadline: u64) -> Option<Plan> {
        let mut clock = g.clock();
        let raw = b.phase() * f64::from(ROW);
        let upper = ((raw + 0.5001) as u32).clamp(1, ROW - 1);
        let lower = ((raw + 0.4999) as u32).clamp(1, ROW - 1);
        let mut current = if b.total <= 30 {
            upper.max(ROW / 10)
        } else {
            upper
        };
        let mut plan = Plan {
            prefix_beats: 0,
            prefix_phase: current,
            steps: Vec::new(),
        };
        let origin = height_origin(b.pose.piece);
        // Before saturation each turn can recover at most two rows.
        // Each paid beat loses at least one. A fresh kick restarts at
        // .1; a nudge at the grid line can supply one microcell.
        let young = if self.slow_span != 0 {
            u32::from(b.pose.y.abs_diff(b.low)) + 2 * u32::from(62 - b.turns)
        } else {
            0
        };
        let mut residue = if lower / TURN_STEP == upper / TURN_STEP {
            (upper % TURN_STEP).max(1)
        } else {
            TURN_STEP - 1
        };
        let mut elapsed = 0u32;
        let mut rose = true;
        // stable_ticks exceeds a frame only before the first gravity
        // increase. Each failed witness resumes at the same slot rates.
        let mut tied = None;
        let mut delayed = None;
        let mut uniform = 0;
        loop {
            let at = clock.now.ticks();
            let span = (10 - (at % 50) / 5).min(deadline - u64::from(elapsed)) as usize;
            if span == 0 {
                plan.steps.clear();
                return Some(plan);
            }
            if clock.gravity >= 20. || (clock.gravity + 16.5) / 10. >= self.whole as f64 + 1. {
                return None;
            }
            // Bound each full frame before choosing a partition to attain it.
            if elapsed >= young && at.is_multiple_of(50) && clock.stable_ticks() > 50 {
                let delta = ((clock.gravity + 16.5) / 10. - self.whole as f64) * f64::from(ROW);
                let gain = |k: u32| (delta * f64::from(k) + 0.5001) as u32;
                let mut span = 1;
                for k in 2..=10 {
                    if self.launches[k as usize - 1] == 0 {
                        break;
                    }
                    if gain(k) * span > gain(span) * k {
                        span = k;
                    }
                }
                let inc = gain(span);
                // Over any d beats this envelope rises by at least
                // floor(d * inc / span) >= gain(d). Reset the fractional
                // remainder at each frame cut, including for the feeder.
                let peak = move |i| i * inc / span;
                let cap = peak(10);
                let rising = cap > peak(9);
                let stable = clock.stable_ticks() / 5;
                let left = deadline - u64::from(elapsed);
                if left <= stable
                    && left / 10 * u64::from(cap) + u64::from(peak((left % 10) as u32))
                        < u64::from(ROW - current)
                {
                    plan.steps.clear();
                    return Some(plan);
                }
                let frames = (stable.min(left) / 10) as u32;
                let frames = if cap == 0 {
                    frames
                } else {
                    frames.min((ROW - 1 - current) / cap)
                };
                let ties = |k| gain(k) != (delta * f64::from(k) + 0.4999) as u32;
                // Two fives can match the frame bound of two fours
                // plus a tail. Otherwise keep the concrete short leg.
                if !10u32.is_multiple_of(span)
                    && let Some(tile) = [5, 10]
                        .into_iter()
                        .find(|&k| self.launches[k as usize - 1] != 0 && gain(k) * (10 / k) == cap)
                {
                    span = tile;
                }
                let per = 10 / span;
                let rem = 10 % span;
                let inc = gain(span);
                if frames > 0 && per * inc + gain(rem) == cap && !ties(rem) {
                    if tied.is_none() && uniform == 0 && ties(span) {
                        let (always, probes) = self.tied_launches(origin, g.gravity, span, inc, 0);
                        if always != 0 {
                            uniform = always;
                        } else {
                            tied = Some(probes);
                            if rem != 0 {
                                delayed =
                                    Some(self.tied_launches(origin, g.gravity, span, inc, rem).1);
                            }
                        }
                    }
                    let rows = if uniform != 0 {
                        uniform
                    } else if span == 1 {
                        self.exit
                    } else {
                        self.launches[span as usize - 1]
                    };
                    // A strict best rate with no remainder forces every
                    // slot to win its tie in a frame attaining the cap.
                    let split = tied.is_some()
                        && span > 1
                        && rem == 0
                        && !ties(1)
                        && gain(1) * span + 1 == inc
                        && (1..=10).all(|k| {
                            k == span
                                || self.launches[k as usize - 1] == 0
                                || gain(k) * span < inc * k
                        });
                    let batch = if tied.is_some() || rem != 0 {
                        1
                    } else {
                        frames
                    };
                    let mut completed = 0;
                    let mut anchor = None;
                    // ROW / 64 == 5^6. Divide out the factors already
                    // present in the gain of a complete frame.
                    let mut period = ROW / 64;
                    if tied.is_some() && rem == 0 {
                        let mut stride = cap;
                        while period > 1 && stride.is_multiple_of(5) {
                            period /= 5;
                            stride /= 5;
                        }
                    }
                    while completed < frames {
                        if let Some(launches) = &mut tied {
                            // Only repeat equal-length, full-gain launches
                            // inside this stable interval, before crossing.
                            if let Some((start, opening)) = anchor
                                && completed == start + period
                                && current == opening + period * cap
                                && plan.repeat_ties(
                                    origin + 2. + (self.whole as u32 * span) as f64,
                                    opening,
                                    current - opening,
                                    opening + (frames - start) * cap,
                                    inc,
                                )
                            {
                                current = opening + (frames - start) * cap;
                                completed = frames;
                                break;
                            }
                            let targets = launches(current);
                            let targets = &targets[..per as usize];
                            if let Some(gap) = targets.iter().position(|&r| r == 0) {
                                let shifted;
                                let (width, count, start) = if let Some(delayed) = &mut delayed {
                                    // Spend the remainder at the missed tie.
                                    // Only extend the flight if the launch
                                    // after a separate short fall still loses.
                                    shifted = delayed(current + gain(rem));
                                    if shifted[gap] != 0 {
                                        (rem, 1, gap)
                                    } else {
                                        let width = span + rem;
                                        if self.launches[width as usize - 1] == 0
                                            || ties(width)
                                            || gain(width) != inc + gain(rem)
                                        {
                                            break;
                                        }
                                        (width, 1, gap + 1)
                                    }
                                } else {
                                    // All but late feeders were tested. Every
                                    // earlier slot had to gain; at the frame
                                    // start that needs the previous bound.
                                    if !split
                                        || self.fed_late[span as usize - 1] != 0
                                            && (clock.gravity != g.gravity || gap == 0 && !rose)
                                    {
                                        break;
                                    }
                                    // Real single beats in this slot attain
                                    // cap - 1 if the tail wins a cell lower.
                                    shifted = launches(current - 1);
                                    (1, span, gap + 1)
                                };
                                let tail = &shifted[start..per as usize];
                                if tail.contains(&0) {
                                    break;
                                }
                                let opening = current;
                                plan.push_ties(&mut current, span, inc, &targets[..gap]);
                                current += gain(width) * count;
                                plan.push(
                                    Step {
                                        beats: width as usize,
                                        rows: self.launches[width.max(span) as usize - 1],
                                        phase: current,
                                    },
                                    count,
                                );
                                plan.push_ties(&mut current, span, inc, tail);
                                rose = current - opening > peak(9);
                                completed += 1;
                                continue;
                            }
                            plan.push_ties(&mut current, span, inc, targets);
                            // A forced row cuts the dependence of run
                            // selection on any earlier intersection.
                            if rem == 0
                                && anchor.is_none()
                                && completed + period + 1 < frames
                                && targets.iter().any(|mask| mask.is_power_of_two())
                            {
                                anchor = Some((completed + 1, current));
                            }
                        } else {
                            current += per * batch * inc;
                            plan.push(
                                Step {
                                    beats: span as usize,
                                    rows,
                                    phase: current,
                                },
                                per * batch,
                            );
                        }
                        if rem != 0 {
                            // Keep the short return in the same shaft.
                            current += gain(rem);
                            plan.push(
                                Step {
                                    beats: rem as usize,
                                    rows,
                                    phase: current,
                                },
                                1,
                            );
                        }
                        rose = rising;
                        completed += batch;
                    }
                    if completed > 0 {
                        let beats = completed * 10;
                        elapsed += beats;
                        clock.now = Time::from_ticks(at + u64::from(beats) * 5);
                        crate::rules::finish_gravity_frame(
                            &mut clock.gravity,
                            clock.now.logic_frame_floor(),
                        );
                        if completed == frames {
                            continue;
                        }
                        // The next full frame already missed its witness.
                        // Solve it at the new tick without pricing it twice.
                    }
                }
            }
            let at = clock.now.ticks();
            // Within a frame, maximize the reachable cell over every
            // split of the wait. A zero-duration predecessor denotes a
            // still-unsaturated approach, to be found by the lead search.
            let mut best = [current; 11];
            let mut pred = [Step::default(); 11];
            let slow = if elapsed < young {
                (1..=self.slow_span as u32)
                    .map(|n| {
                        let gain = ((clock.gravity + 16.5) * 100_000.
                            - (self.whole as u32 * ROW) as f64)
                            * f64::from(n);
                        ((gain + 0.5001) as u32).div_ceil(n)
                    })
                    .max()
                    .unwrap_or(0)
            } else {
                0
            };
            let mut hit = None;
            for end in 1..=span {
                let rate = flight(at + (end as u64 - 1) * 5, clock.gravity, 1)(63);
                let (mut height, mut rows) =
                    self.after(origin, best[end - 1], rate, 1, self.launches[0]);
                if height >= ROW {
                    if rows & self.exit != 0 {
                        hit = Some((end - 1, rows & self.exit));
                        break;
                    }
                    // Only a rounding tie can leave all the exit rows
                    // one microcell short while another row crosses.
                    rows = self.exit;
                    height = ROW - 1;
                }
                best[end] = height;
                pred[end] = Step {
                    beats: 1,
                    rows,
                    phase: height,
                };
                for dt in 2..=end {
                    let rows = self.launches[dt - 1];
                    if rows == 0 || best[end] == ROW - 1 {
                        break;
                    }
                    let distance = flight(at + (end - dt) as u64 * 5, clock.gravity, dt as u64)(63);
                    let high =
                        ((distance - (dt * self.whole) as f64) * f64::from(ROW) + 0.5001) as u32;
                    if best[end - dt] + high <= best[end] {
                        continue;
                    }
                    let t = end - dt;
                    let gained = if t == 0 { rose } else { best[t] > best[t - 1] };
                    let rows = if gained && clock.gravity == g.gravity && high == 1 {
                        rows & !self.fed_late[dt - 1]
                    } else {
                        rows
                    };
                    if rows == 0 {
                        continue;
                    }
                    let (high, rows) = self.after(origin, best[t], distance, dt, rows);
                    if high.min(ROW - 1) > best[end] {
                        best[end] = high.min(ROW - 1);
                        pred[end] = Step {
                            beats: dt,
                            rows,
                            phase: high,
                        };
                    }
                }
                if elapsed + end as u32 <= young {
                    residue = (residue + slow).min(TURN_STEP - 1);
                    let high = if elapsed == 0 && end == 1 {
                        self.first_phase
                    } else {
                        ROW - TURN_STEP + residue
                    };
                    if high > best[end] {
                        best[end] = high;
                        pred[end] = Step::default();
                    }
                }
            }
            // The full recurrence sometimes rounds every partition
            // back to the opening cell. Every remaining identical
            // frame then has the same optimum and the same witness.
            if hit.is_none()
                && span == 10
                && elapsed >= young
                && !rose
                && best[10] == current
                && clock.stable_ticks() > 50
            {
                let beats = (clock.stable_ticks() / 5) as u32;
                if deadline - u64::from(elapsed) <= u64::from(beats) {
                    plan.steps.clear();
                    return Some(plan);
                }
                plan.push(
                    Step {
                        beats: 1,
                        rows: self.exit,
                        phase: current,
                    },
                    beats,
                );
                clock.now = Time::from_ticks(at + u64::from(beats) * 5);
                crate::rules::finish_gravity_frame(
                    &mut clock.gravity,
                    clock.now.logic_frame_floor(),
                );
                elapsed += beats;
                rose = false;
                continue;
            }
            let mut n = hit.map_or(span, |p| p.0);
            let mut frame = [Step::default(); 10];
            let mut i = frame.len();
            while n > 0 {
                let step = pred[n];
                if step.beats == 0 {
                    plan.prefix_phase = best[n];
                    plan.prefix_beats = elapsed + n as u32;
                    plan.steps.clear();
                    break;
                }
                i -= 1;
                frame[i] = step;
                n -= step.beats;
            }
            for mut step in frame[i..].iter().copied() {
                if clock.gravity == g.gravity
                    && step.rows & !self.fed_late[step.beats - 1] == 0
                    && step.beats < 10
                    && let Some((last, n)) = plan.steps.last_mut()
                    && last.beats == 1
                    && last.phase + 1 == step.phase
                {
                    // A one-beat fall in the same shaft feeds this
                    // height. The frame clock cuts it for free; inside
                    // a frame the combined flight pays the same cell.
                    let rows = (step.rows << self.whole) & self.launches[step.beats];
                    if rows != 0 {
                        *n -= 1;
                        if *n == 0 {
                            plan.steps.pop();
                        }
                        step.beats += 1;
                        step.rows = rows;
                    }
                }
                plan.push(step, 1);
            }
            if let Some((_, rows)) = hit {
                plan.push(
                    Step {
                        beats: 1,
                        rows,
                        phase: ROW,
                    },
                    1,
                );
                return Some(plan);
            }
            rose = best[span] > best[span - 1];
            current = best[span];
            clock.advance(span as u16);
            elapsed += span as u32;
        }
    }
}

impl Graph {
    pub(in super::super) fn orbit(
        &self,
        s: &mut Search<'_>,
        root: Node,
        pending: &Pending,
        deadline: u64,
    ) -> bool {
        let g = s.initial;
        let m = ((g.gravity + 16.5) / 10.) as usize;
        if root.body.resets != MAX_LOCK_RESETS
            || g.gravity >= 20.
            || minimum_probe(g.gravity, root.body.turns) < 1.
            || minimum_probe(g.gravity, 63) <= m as f64
            || pending.is_empty()
        {
            return false;
        }
        let keys: VisitSet<_> = pending.values().flatten().copied().collect();
        let mut zone = vec![Need::NEVER; self.len()];
        let mut queue = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if v.pose.0.y < root.body.low {
                return false;
            }
            if keys.contains(&v.target) {
                zone[i] = Need::ANY;
                queue.push_back(i);
            }
        }
        self.close(&mut zone, true, false, |_| false, &mut queue);
        if zone[0] != Need::NEVER {
            return false;
        }
        // The first entry into the terminal tap closure must land on
        // support alive. A flight longer than one beat overshoots it.
        let mut plan = Shafts {
            whole: m,
            launches: [0; 10],
            fed_late: [0; 10],
            exit: 0,
            slow_span: 0,
            first_phase: 0,
        };
        let step = flight(g.now.ticks(), g.gravity, 1);
        let raw = root.body.phase() * f64::from(ROW);
        let cell = |pad: f64| ((raw + pad) as u32).clamp(1, ROW - 1);
        let mut ports = Vec::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if zone[i] != Need::NEVER {
                continue;
            }
            let ray = self.below(v);
            let row = 1u64 << (v.pose.0.y + 3);
            let turns = v.min_charge.max(root.body.turns);
            let least = minimum_probe(g.gravity, turns);
            for (n, &j) in ray.iter().enumerate() {
                if zone[j] == Need::NEVER {
                    continue;
                }
                if n + 1 != ray.len()
                    || ray.len() > 2 * m
                    || keys.contains(&self.vertices[j].target)
                    || least <= m as f64
                {
                    return false;
                }
                if ray.len() == m + 1 {
                    ports.push((i, j));
                    plan.exit |= row;
                }
            }
            for dt in 1..=10 {
                if turns < 63 && least * dt as f64 <= ray.len() as f64 + 0.000001 {
                    plan.slow_span = plan.slow_span.max(dt);
                    if dt == 1 {
                        let base = height_origin(v.pose.0.piece) - 1. - f64::from(v.pose.0.y);
                        for n in turns..63 {
                            let speed = step(n);
                            if speed > ray.len() as f64 {
                                break;
                            }
                            for cell in (cell(0.4999)..=cell(0.5001))
                                .chain((root.body.total < 31).then_some(ROW / 10))
                            {
                                let y = free_fall_y(base + f64::from(cell) / f64::from(ROW), speed);
                                let first = ((y - y.floor()) * f64::from(ROW)).round() as u32;
                                plan.first_phase = plan.first_phase.max(first);
                            }
                        }
                    }
                }
                if m * dt < ray.len() {
                    plan.launches[dt - 1] |= row;
                }
            }
        }
        if ports.is_empty() {
            return false;
        }
        if self.pays_rows(g, m, deadline) {
            plan.slow_span = 0;
        }
        let delta = ((g.gravity + 16.5) / 10. - m as f64) * f64::from(ROW);
        if let Some(width) = (2..=10)
            .find(|&k| plan.launches[k - 1] != 0 && (delta * k as f64 - 0.5).abs() <= 0.0001)
        {
            // Only the first flight long enough to round up can need
            // a feeder. Grant every arrival below full charge and every
            // capped fall of that duration or longer, then close taps.
            let mut seen = vec![false; self.len()];
            queue.push_back(0);
            for v in &self.vertices {
                let floor = if v.min_charge.max(root.body.turns) == 63 {
                    m * width
                } else {
                    1
                };
                queue.extend(self.below(v).iter().skip(floor - 1).copied());
            }
            let mut late = plan.launches[width - 1];
            while let Some(i) = queue.pop_front() {
                if seen[i] {
                    continue;
                }
                seen[i] = true;
                let v = &self.vertices[i];
                if self.below(v).len() > m * width {
                    late &= !(1 << (v.pose.0.y + 3));
                }
                queue.extend(self.exits(v).iter().map(|&(j, _)| usize::from(j)));
            }
            plan.fed_late[width - 1] = late;
        }
        let Some(path) = plan.schedule(g, root.body, deadline) else {
            return false;
        };
        if path.steps.is_empty() {
            return true;
        }
        let on_cut = self.at_entry(&ports);
        let mark = s.links.len();
        let from = s.out.inputs.len();
        let end = self.bounce(s, Launch::Rising(root), &ports, &path, m);
        s.links.truncate(mark);
        let Some(game) = end else {
            s.out.inputs.truncate(from);
            return false;
        };
        let at = game.now();
        let next = if (s.deadline - at).ticks() >= 5 {
            Time::from_ticks(at.ticks() + 5)
        } else {
            at
        };
        // The entry is the first possible cut. An exit outside the
        // same-time closure needs one more beat. Accept this prefix
        // only if it settles every outstanding signature in time.
        let mut suffixes = FirstLockTable::default();
        game.first_locks_into(next, &mut suffixes);
        let prefix = from..s.out.inputs.len();
        let start = s.out.rows.len();
        for lock in suffixes.iter() {
            let key = (lock.used_hold, super::output_key(&lock.state, lock.spin));
            if keys.contains(&key) && (lock.at == at || !on_cut.contains(&key)) {
                s.out.push(lock);
            }
        }
        let needed = if next == at {
            keys.iter().filter(|k| on_cut.contains(k)).count()
        } else {
            keys.len()
        };
        if s.out.rows.len() - start != needed {
            s.out.rows.truncate(start);
            s.out.inputs.truncate(from);
            return false;
        }
        // This finishes the query. Only these suffixes follow the prefix.
        s.out.shared.get_or_insert_default().prefix = prefix;
        true
    }

    fn at_entry(&self, ports: &[(usize, usize)]) -> VisitSet<super::Target> {
        let mut on_cut = VisitSet::default();
        let mut seen = vec![false; self.len()];
        let mut stack = ports.iter().map(|&(_, j)| j).collect::<Vec<_>>();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            let v = &self.vertices[i];
            on_cut.insert(v.target);
            stack.extend(self.exits(v).iter().map(|&(j, _)| usize::from(j)));
        }
        on_cut
    }

    fn taps_between(
        &self,
        from: usize,
        to: usize,
        next: &mut [usize],
        queue: &mut Vec<usize>,
        head: &mut usize,
    ) -> Option<Vec<InputEvent>> {
        // Different flight lengths in a shaft share the climb back to
        // its launch. Resume the search from the previous depth.
        if queue.first() != Some(&to) {
            next.fill(usize::MAX);
            queue.clear();
            queue.push(to);
            next[to] = to;
            *head = 0;
        }
        while next[from] == usize::MAX {
            let i = *queue.get(*head)?;
            *head += 1;
            for &(j, _) in self.incoming(&self.vertices[i]) {
                let j = j as usize;
                if next[j] == usize::MAX {
                    next[j] = i;
                    queue.push(j);
                }
            }
        }
        let mut inputs = Vec::new();
        let mut i = from;
        while i != to {
            let j = next[i];
            let p = self.vertices[i].pose.0;
            let r = self.vertices[j].pose.0;
            let key = if p.rot != r.rot {
                rotation_key(p.rot, r.rot)
            } else if p.x < r.x {
                InputKey::MoveRight
            } else {
                InputKey::MoveLeft
            };
            let slam = p.rot == r.rot && p.y != r.y;
            let soft = tap(Time::ZERO, InputKey::SoftDrop);
            if slam {
                inputs.push(soft[0]);
            }
            inputs.extend(tap(Time::ZERO, key));
            if slam {
                inputs.push(soft[1]);
            }
            i = j;
        }
        if inputs.is_empty() {
            inputs.push(InputEvent {
                at: Time::ZERO,
                key: InputKey::SoftDrop,
                edge: KeyEdge::Up,
            });
        }
        Some(inputs)
    }

    fn lead(&self, s: &mut Search<'_>, root: Node, plan: &Plan, goal: usize) -> Option<Node> {
        if plan.prefix_beats > 1 {
            return None;
        }
        let mut game = s.initial.clone();
        let start = game.now().ticks();
        let time = |n| Time::from_ticks(start + n * 5);
        let mut lead = vec![root];
        let mut best = None;
        for t in 0..=u64::from(plan.prefix_beats) {
            let mut seen = VisitSet::default();
            let mut queue: VecDeque<_> = lead.drain(..).collect();
            while let Some(node) = queue.pop_front() {
                let b = node.body;
                let i = self.index_of(b)?;
                let v = &self.vertices[i];
                let cell = (b.phase() * f64::from(ROW) + 0.5001) as u32;
                if t == 0 && plan.prefix_beats == 1 && b.turns == 63 {
                    continue;
                }
                if !seen.insert((i, cell, b.turns, b.total)) {
                    continue;
                }
                if b.turns == 63 && b.total == 31 && i == goal && t == u64::from(plan.prefix_beats)
                {
                    if cell >= plan.prefix_phase {
                        return Some(node);
                    }
                    if best.is_none_or(|(top, _)| cell > top) {
                        best = Some((cell, node));
                    }
                }
                if t == 0 && plan.prefix_beats == 1 && v.controls.clearance != 0 {
                    b.load(&mut game, time(0), false);
                    if !game.advance_motion(time(1), Some(v.controls.clearance)) {
                        lead.push(Node {
                            body: Body::read(&game, true),
                            link: s.links.len(),
                        });
                        s.links
                            .push(Link::new(node.link, time(1), Action::Wait { soft: false }));
                    }
                }
                immediate(
                    &mut game,
                    time(t),
                    b,
                    None,
                    Some(&v.controls),
                    |body, action| {
                        queue.push_back(Node {
                            body,
                            link: s.links.len(),
                        });
                        s.links.push(Link::new(node.link, time(t), action));
                    },
                );
            }
        }
        best.map(|(_, n)| n)
    }

    fn bounce(
        &self,
        s: &mut Search<'_>,
        launch: Launch,
        ports: &[(usize, usize)],
        plan: &Plan,
        m: usize,
    ) -> Option<RealtimeGame> {
        let falling = matches!(launch, Launch::Charged(_));
        let mut used = [0; 10];
        let exits = ports.iter().fold(0u64, |mask, &(i, _)| {
            mask | 1 << (self.vertices[i].pose.0.y + 3)
        });
        for (step, _) in &plan.steps {
            let gates = step.rows & exits;
            used[step.beats - 1] |= if step.beats == 1 && gates != 0 {
                gates
            } else {
                step.rows
            };
        }
        let mut next = vec![0; self.len()];
        let mut queue = Vec::with_capacity(self.len());
        let mut head = 0;
        let mut taps = |from, to| self.taps_between(from, to, &mut next, &mut queue, &mut head);
        let mut loops: [Vec<_>; 10] = std::array::from_fn(|_| Vec::new());
        for (i, v) in self.vertices.iter().enumerate() {
            let ray = self.below(v);
            for (d, &rows) in used.iter().enumerate() {
                let depth = m * (d + 1);
                // Just below an integer speed, even the last free row
                // can be reached without an excess probe.
                if depth > ray.len() || !falling && depth == ray.len() {
                    break;
                }
                if rows & (1 << (v.pose.0.y + 3)) == 0 {
                    continue;
                }
                let j = ray[depth - 1];
                let Some(keys) = taps(j, i) else {
                    continue;
                };
                let gate = ports.iter().any(|&(k, _)| k == i);
                loops[d].push((!gate, i, j, keys));
            }
        }
        let mut cheapest = [0u64; 10];
        for (d, list) in loops.iter_mut().enumerate() {
            list.sort_unstable_by_key(|(plain, i, _, keys)| (keys.len(), *plain, *i));
            for (_, i, _, keys) in list.iter() {
                if keys.len() != list[0].3.len() {
                    break;
                }
                cheapest[d] |= 1 << (self.vertices[*i].pose.0.y + 3);
            }
        }
        let mut game = s.initial.clone();
        let mut routes: Rows<(usize, usize), Vec<InputEvent>> = Rows::default();
        let mut pos: Option<usize> = None;
        let begin = s.out.inputs.len();
        let mut expected = plan.prefix_phase;
        if let Launch::Charged(link) = launch {
            let path = s.tape(link, false, None);
            for &input in &s.out.inputs[path] {
                if !game.input(input).ok()?.is_empty() {
                    return None;
                }
            }
            let b = Body::read(&game, true);
            if b.turns != 63
                || b.total != 31
                || game.now() != s.links[link].at
                || (b.phase() * f64::from(ROW)).round() as u32 != expected
            {
                return None;
            }
            pos = Some(self.index_of(b)?);
        }
        let mut at = game.now();
        for (index, &(Step { beats, rows, phase }, count)) in plan.steps.iter().enumerate() {
            let last = index + 1 == plan.steps.len();
            // A falling phase can wrap once just before the first rise.
            // Replay that cut: it lands one row above the usual return.
            let wrap = falling && !last && phase > expected;
            // A rotation has no automatic repeat. Its release can make
            // the next cut while its press still cuts the previous wait.
            if beats == 1
                && count == 1
                && !last
                && !wrap
                && phase < ROW
                && at != game.now()
                && let Some(i) = pos
                && rows == 1 << (self.vertices[i].pose.0.y + 3)
                && self.below(&self.vertices[i]).len() > m
                && let [.., press, release] = &mut s.out.inputs[begin..]
                && press.at == release.at
                && release.edge == KeyEdge::Up
                && matches!(
                    release.key,
                    InputKey::RotateCw | InputKey::RotateCcw | InputKey::Rotate180
                )
            {
                release.at = at;
                at = Time::from_ticks(at.ticks() + 5);
                expected = phase;
                pos = Some(self.below(&self.vertices[i])[m - 1]);
                continue;
            }
            let choices = &loops[beats - 1];
            // When the landing is already above the next shaft, use
            // the highest certified row with the same cheap climb.
            let peers = rows & cheapest[beats - 1];
            let rows = if beats > 1
                && peers != 0
                && let Some(i) = pos
                && peers.ilog2() < (self.vertices[i].pose.0.y + 3) as u32
            {
                1 << peers.ilog2()
            } else {
                rows
            };
            let &(_, from, to, ref returns) = choices
                .iter()
                .find(|&&(plain, i, _, _)| {
                    (!last || !plain) && rows & (1 << (self.vertices[i].pose.0.y + 3)) != 0
                })
                .or_else(|| choices.first())?;
            let v = &self.vertices[from];
            let (p, spin, _) = v.pose;
            let to = if last {
                ports.iter().find(|&&(i, _)| i == from)?.1
            } else if wrap {
                self.below(v)[m * beats - 2]
            } else {
                to
            };
            if let Launch::Rising(root) = launch
                && pos.is_none()
            {
                let start = self.lead(s, root, plan, from)?;
                let path = s.tape(start.link, false, None);
                for &input in &s.out.inputs[path] {
                    if !game.input(input).unwrap().is_empty() {
                        return None;
                    }
                }
                at = game.now();
            }
            let dt = 5 * beats as u64;
            let mut stamp = |keys: &[InputEvent], at: Time, n: u32| {
                if n > 1 {
                    s.out.inputs.reserve(n as usize * keys.len());
                }
                for j in 0..n {
                    let at = Time::from_ticks(at.ticks() + dt * u64::from(j));
                    s.out
                        .inputs
                        .extend(keys.iter().map(|&e| InputEvent { at, ..e }));
                }
            };
            let align = |game: &mut RealtimeGame| {
                game.falling_y += f64::from(game.game.active().y - p.y);
                game.game.active = p;
                game.spin = spin;
            };
            // Stamp all taps at their actual times. Consecutive priced
            // runs can share one clock update until a live probe is due.
            let scheduled = at != game.now();
            if let Some(i) = pos {
                let keys = match routes.entry((i, from)) {
                    std::collections::hash_map::Entry::Vacant(e) => e.insert(taps(i, from)?),
                    std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                };
                stamp(keys, at, 1);
                if !scheduled {
                    align(&mut game);
                }
            }
            let start = at.ticks();
            let at_cell = || {
                let y = crate::realtime::fall_step_y(game.falling_y, 1.);
                ((y - y.floor()) * f64::from(ROW)).round() as u32 == expected
            };
            // The chosen row attains the scheduled cells throughout
            // this run. With both counters capped the return taps do
            // not affect the next flight after its first whole step.
            if !wrap && phase < ROW && rows & (1 << (p.y + 3)) != 0 && (scheduled || at_cell()) {
                if count > 1 {
                    stamp(returns, Time::from_ticks(start + dt), count - 1);
                }
                at = Time::from_ticks(start + dt * u64::from(count));
            } else {
                if scheduled {
                    let first =
                        (crate::rules::GRAVITY_MARGIN + 1).max(game.now().logic_frame_floor() + 1);
                    for frame in first..=at.logic_frame_floor() {
                        crate::rules::finish_gravity_frame(&mut game.gravity, frame);
                    }
                    game.now = at;
                    // Interior cells survive every integral tap translation.
                    // Restore the launch only when resuming actual motion.
                    let base = height_origin(p.piece) - 1. - f64::from(p.y);
                    game.falling_y = (base * f64::from(ROW) + f64::from(expected)) / f64::from(ROW);
                    game.game.active = p;
                    game.spin = spin;
                    game.grounded = false;
                }
                for n in 0..count {
                    if n != 0 {
                        stamp(returns, game.now(), 1);
                        align(&mut game);
                    }
                    let at = Time::from_ticks(game.now().ticks() + dt);
                    if !game.advance_to(at).ok()?.is_empty() {
                        return None;
                    }
                    if game.game.active() != self.vertices[to].pose.0 {
                        return None;
                    }
                }
                at = game.now();
            }
            expected = phase.min(ROW - 1);
            pos = Some(to);
        }
        s.out.inputs.push(InputEvent {
            at: game.now(),
            key: InputKey::SoftDrop,
            edge: KeyEdge::Up,
        });
        Some(game)
    }
}
