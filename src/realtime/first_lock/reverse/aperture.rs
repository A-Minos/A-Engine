//! Single-row airborne entrances into successive tap closures. Between
//! two entrances with no new record or kick reset, charge only increases.
//! Every short crossing must spend some of the same fractional row.

use super::super::Search;
use super::{Edge, Graph, Need, ROW, Slice, TURN_STEP, minimum_probe};

pub(in super::super) enum Crossing {
    Open,
    Closed,
    Later(usize),
    Tight { start: usize, chamber: Chamber },
}

pub(in super::super) enum Chamber {
    Airborne(Vec<bool>),
    Charged(usize),
    Record,
    Metered { first_turn: usize },
}

struct Mouth {
    from: usize,
    to: usize,
}

// Even the first microcell would round up into the second row,
// followed by the integer nudge. Ties at 1.5 cells stay open.
const SKIP_ONE: f64 = 2. - 1.4999 / ROW as f64;

impl Graph {
    // Give up the bound if any entrance could be a longer fall, or a
    // blocked drop onto support. A single wait may skip intermediate poses.
    fn mouths(
        &self,
        outside: impl Fn(usize) -> bool,
        inside: impl Fn(usize) -> bool,
    ) -> Option<Vec<Mouth>> {
        let mut mouths = Vec::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if !outside(i) {
                continue;
            }
            for (n, &j) in self.below(v).iter().enumerate() {
                if inside(j) {
                    if n != 0 || v.below.len() == 1 {
                        return None;
                    }
                    mouths.push(Mouth { from: i, to: j });
                }
            }
        }
        Some(mouths)
    }

    // Include every same-time predecessor. A later return to this room
    // has to pass through an entrance again, even after leaving it by slam.
    fn chamber(
        &self,
        exits: &[Mouth],
        low: i8,
        outside: impl Fn(usize) -> bool,
    ) -> Option<Vec<bool>> {
        let mut inside = vec![false; self.len()];
        let mut stack = Vec::new();
        for m in exits {
            inside[m.from] = true;
            stack.push(m.from);
        }
        while let Some(i) = stack.pop() {
            let v = &self.vertices[i];
            if v.pose.0.y < low {
                return None;
            }
            for &(j, _) in self.incoming(v) {
                let j = usize::from(j);
                if outside(j) && !inside[j] {
                    inside[j] = true;
                    stack.push(j);
                }
            }
        }
        Some(inside)
    }

    // Grant every row crossing for free. Only rotations count against
    // the lifetime allowance before immunity, even across a new record.
    fn young(&self, doors: &[Mouth], total: u64, source: impl Fn(usize) -> bool) -> bool {
        if total > 30 {
            return false;
        }
        let mut cost = vec![u8::MAX; self.len()];
        let mut stack = Vec::new();
        for m in doors {
            cost[m.from] = total as u8;
            stack.push(m.from);
        }
        while let Some(i) = stack.pop() {
            if source(i) {
                return true;
            }
            let n = cost[i];
            let v = &self.vertices[i];
            let mut offer = |j: usize, need| {
                if need <= 30 && need < cost[j] {
                    cost[j] = need;
                    stack.push(j);
                }
            };
            for &(j, e) in self.incoming(v) {
                offer(
                    usize::from(j),
                    n + u8::from(matches!(e, Edge::Turn | Edge::Kick)),
                );
            }
            for j in v.above() {
                offer(j, n);
            }
        }
        false
    }

    // A live wait descending n rows can spend at most floor(n/2) beats
    // of shortfall. A tap spends none. Every turn uses one round, since
    // the speed on the second crossing must still be below two rows.
    fn enough_descent(
        &self,
        inside: &[bool],
        entries: &[Mouth],
        exits: &[Mouth],
        loss: u32,
    ) -> bool {
        let mut paid = vec![0usize; self.len()];
        let mut stack = Vec::new();
        let mut turns = Vec::new();
        for m in entries {
            // Count the first crossing here. The second must take the
            // sum strictly over one row, so floor(ROW / loss) suffices.
            paid[m.to] = 1;
            stack.push(m.to);
        }
        for _ in 0..=30 + loss / TURN_STEP {
            while let Some(i) = stack.pop() {
                let v = &self.vertices[i];
                let value = paid[i];
                for &(j, e) in self.exits(v) {
                    let j = usize::from(j);
                    if inside[j] && value > paid[j] {
                        if matches!(e, Edge::Turn | Edge::Kick) {
                            turns.push((j, value));
                        } else {
                            paid[j] = value;
                            stack.push(j);
                        }
                    }
                }
                for (n, &j) in self.below(v).iter().enumerate() {
                    let next = value + n.div_ceil(2);
                    if inside[j] && next > paid[j] {
                        paid[j] = next;
                        stack.push(j);
                    }
                }
            }
            if exits.iter().any(|m| paid[m.from] >= (ROW / loss) as usize) {
                return true;
            }
            for (j, value) in turns.drain(..) {
                if value > paid[j] {
                    paid[j] = value;
                    stack.push(j);
                }
            }
            if stack.is_empty() {
                break;
            }
        }
        false
    }
}

impl Slice<'_> {
    // The launch row itself may sit in a pocket entered only from
    // above. Follow every tap predecessor. An airborne arrival must
    // have spent at least one whole beat from some higher origin.
    pub(super) fn fed(&self, mut launches: Vec<usize>) -> bool {
        let graph = self.graph;
        let g = self.game;
        let mut seen = vec![false; graph.len()];
        let mut above = Vec::new();
        while let Some(i) = launches.pop() {
            if seen[i] {
                continue;
            }
            seen[i] = true;
            let v = &graph.vertices[i];
            if i == 0 || v.below.is_empty() || v.may_recharge {
                return true;
            }
            above.extend(v.above());
            while let Some(j) = above.pop() {
                let from = &graph.vertices[j];
                let rows = from.pose.0.y - v.pose.0.y;
                let turns = from.min_charge.max(g.rotation_resets);
                if from.may_recharge || minimum_probe(g.gravity, turns) < f64::from(rows + 1) {
                    return true;
                }
                above.extend(from.above());
            }
            launches.extend(graph.incoming(v).iter().map(|&(j, _)| usize::from(j)));
        }
        false
    }

    // Without a record every approach skips the terminal gate.
    // If the whole tap chamber is above the low, a record must
    // be followed by a second airborne entrance into that chamber.
    pub(super) fn reentry_price(&self) -> Option<usize> {
        let graph = self.graph;
        let g = self.game;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let exits = graph.mouths(|i| !terminal(i), terminal)?;
        if exits.iter().any(|m| {
            let turns = graph.vertices[m.from].min_charge.max(g.rotation_resets);
            minimum_probe(g.gravity, turns) < 2.
        }) {
            return None;
        }
        let chamber = graph.chamber(&exits, g.lowest_y, |i| !terminal(i))?;
        graph.mouths(|i| !terminal(i) && !chamber[i], |i| chamber[i])?;
        // A new low clears the local charge, not lifetime immunity.
        // Two one-row waits cannot together spend three rows.
        let root = super::Body::read(g, true);
        let start = (root.phase() * f64::from(ROW) + 0.4999) as u32;
        let stride = |gravity: f64| (gravity * 100_000. + 0.4999) as u32;
        let mut clock = g.clock();
        clock.advance(1);
        let skips =
            root.total == 31 && start + stride(g.gravity) + stride(clock.gravity) >= 3 * ROW;
        Some(2 + usize::from(skips))
    }

    // Before the first live wait every tap starts on the same phase
    // grid or kicks to .1. A capped launch with no record available
    // cannot stall for a different frame endpoint.
    fn start_misses(&self, root: super::Body, loss: u32, horizon: u64) -> bool {
        let g = self.game;
        if loss >= TURN_STEP || g.gravity >= 20. || !root.regular() {
            return false;
        }
        let last = if g.gravity + crate::rules::GRAVITY_STEP >= 20. {
            horizon.min(g.clock().stable_ticks() / 5)
        } else {
            horizon
        };
        if last >= u64::from(TURN_STEP.div_ceil(loss)) {
            return false;
        }
        let inside = |cell: u32, elapsed: u32| {
            (cell.max(1) - 1) % TURN_STEP < (last as u32 - elapsed) * loss
        };
        let cell = root.phase() * f64::from(ROW);
        let low = ((cell + 0.4999) as u32).clamp(1, ROW - 1);
        let high = ((cell + 0.5001) as u32).clamp(1, ROW - 1);
        let graph = self.graph;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        if !inside(low, 0) && !inside(high, 0) {
            return true;
        }
        if root.resets < super::MAX_LOCK_RESETS {
            return false;
        }
        let mut seen = vec![false; graph.len()];
        let mut work = vec![0];
        seen[0] = true;
        let ticks = g.now.ticks();
        let max = last.min(10 - ticks % 50 / 5);
        while let Some(i) = work.pop() {
            let v = &graph.vertices[i];
            let p = v.pose.0;
            for &(j, e) in graph.exits(v) {
                let j = usize::from(j);
                if matches!(e, Edge::Slam) && graph.vertices[j].pose.0.y < p.y.min(root.low) {
                    return false;
                }
                if !seen[j] {
                    seen[j] = true;
                    work.push(j);
                }
            }
            let ray = graph.below(v);
            if ray.is_empty() {
                continue;
            }
            if p.y - (ray.len() as i8) < root.low {
                return false;
            }
            let row = super::super::height_origin(p.piece) - f64::from(p.y);
            for dt in 1..=max {
                let step = super::flight(ticks, g.gravity, dt);
                if step(root.turns) > ray.len() as f64 {
                    break;
                }
                for charge in root.turns.max(30)..=63 {
                    let travel = step(charge);
                    if travel > ray.len() as f64 {
                        break;
                    }
                    for c in low..=high {
                        let y = (row * f64::from(ROW) + f64::from(c)) / f64::from(ROW);
                        let end = crate::realtime::free_fall_y(y, travel - 1.);
                        if terminal(ray[(end.ceil() - row) as usize - 1])
                            || inside((end.fract() * f64::from(ROW)).round() as u32, dt as u32)
                        {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    // For a route retaining its charge, price each vertex by the least
    // possible value of elapsed * current rate - phase. Each paid row
    // adds one, while a turn raises the rate retroactively for at least
    // the elapsed time already proved. Slams keep the same fraction.
    fn climb_price(&self, gates: &[usize], first: usize, end: usize) -> usize {
        use super::{Body, KICK_PHASE, VecDeque};
        let g = self.game;
        let graph = self.graph;
        let root = Body::read(g, true);
        let mut best = end as u32;
        let mut cost = vec![i32::MAX; graph.len()];
        let mut next = cost.clone();
        let mut queue = VecDeque::from([0]);
        cost[0] = -((root.phase() * f64::from(ROW) + 2.) as i32);
        for turns in root.turns..63 {
            if minimum_probe(g.gravity, turns) >= SKIP_ONE {
                break;
            }
            let fresh = root.total + turns - root.turns <= 30;
            let rate = self.segments[0].natural + 2 + u32::from(turns - 30) * TURN_STEP;
            while let Some(i) = queue.pop_front() {
                let v = &graph.vertices[i];
                let value = cost[i];
                let spent = (value.max(0) as u32).div_ceil(rate);
                if spent >= best {
                    continue;
                }
                // No intermediate stop is required. All the rows of an
                // uncut wait contribute before the next tap can charge.
                if let Some(&j) = graph.below(v).first() {
                    let lower = value + ROW as i32;
                    if lower < cost[j] {
                        cost[j] = lower;
                        queue.push_back(j);
                    }
                }
                if self.limit(i, end) < Some(turns) {
                    continue;
                }
                // With a spare reset, infinite soft drop can reach
                // support alive in one beat. Its whole probes clear
                // Spin but preserve the fraction and local charge.
                if root.resets < super::MAX_LOCK_RESETS
                    && v.keeps_excess
                    && let Some(&j) = graph.below(v).last()
                    && value + (rate as i32) < cost[j]
                {
                    cost[j] = value + rate as i32;
                    queue.push_back(j);
                }
                for &(j, e) in graph.exits(v) {
                    let j = usize::from(j);
                    if matches!(e, Edge::Turn | Edge::Kick) {
                        let charge = if fresh && matches!(e, Edge::Kick) {
                            (spent * (rate + TURN_STEP)) as i32 - KICK_PHASE as i32
                        } else {
                            value + (spent * TURN_STEP) as i32
                        };
                        next[j] = next[j].min(charge);
                    } else if value < cost[j] {
                        cost[j] = value;
                        queue.push_front(j);
                    }
                }
            }
            for &i in gates {
                best = best.min((cost[i].max(0) as u32).div_ceil(rate));
            }
            if (best as usize) < first {
                break;
            }
            std::mem::swap(&mut cost, &mut next);
            next.fill(i32::MAX);
            queue.extend(self.active.iter().copied().filter(|&i| cost[i] != i32::MAX));
        }
        first.max(best as usize + 1)
    }

    // Find a mandatory one-row airborne exit. A ray that can enter
    // on support, or after a record, does not meet this certificate.
    fn metered_price(&self, first: usize, end: usize) -> Option<(usize, usize)> {
        let g = self.game;
        let graph = self.graph;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let mut gates = Vec::new();
        let mut least = 63;
        // Every live stop before the first entrance has a turn
        // limit. Even a record in an uncut wait would have to leave
        // such a stop below the original low.
        for &i in &self.active {
            if terminal(i) {
                continue;
            }
            let v = &graph.vertices[i];
            if v.pose.0.y < g.lowest_y {
                return None;
            }
            let ray = graph.below(v);
            for (n, &j) in ray.iter().enumerate() {
                if !terminal(j) {
                    continue;
                }
                if n != 0 {
                    return None;
                }
                let charge = v.min_charge.max(g.rotation_resets);
                if ray.len() == 1 {
                    if self.goal[j]
                        || graph.vertices[j].pose.0.y < v.highest_low
                        || g.lock_resets < super::MAX_LOCK_RESETS && v.keeps_excess
                        || minimum_probe(g.gravity, charge) <= 1.
                    {
                        return None;
                    }
                } else {
                    least = least.min(charge);
                    gates.push(i);
                }
            }
        }
        if gates.is_empty() {
            return None;
        }
        if minimum_probe(g.gravity, 63) >= SKIP_ONE {
            return Some((self.climb_price(&gates, first, end), 0));
        }
        // With full pressure every live wait uses its whole distance.
        // Prior rows, including slams and kicks after immunity, change
        // the sum only by integers. The residual must still leave room
        // for the final one-row wait at its inherited speed.
        let root = super::Body::read(g, true);
        let step = minimum_probe(g.gravity, root.turns);
        if root.total != 31 || root.resets != super::MAX_LOCK_RESETS || step < 1. {
            return None;
        }
        let start = root.phase() * f64::from(ROW);
        let low = ((start + 0.4999) as u32).max(1);
        let high = ((start + 0.5001) as u32).max(1);
        // Include uncut waits: rounding a single beat down or up
        // need not bound the average for a longer interval.
        let mut slow = u32::MAX;
        let mut fast = 0;
        for (i, segment) in self.segments[..end].iter().enumerate() {
            let width = i as u32 + 1;
            slow = slow.min(segment.min_travel / width);
            fast = fast.max(segment.natural.div_ceil(width));
        }
        slow += u32::from(root.turns - 30) * TURN_STEP;
        fast += super::MAX_BOOST;
        let exit = (minimum_probe(g.gravity, least) * f64::from(ROW) + 0.4999) as u32;
        for cut in first..=end {
            let elapsed = cut as u32 - 1;
            let paid = (high + elapsed * fast) / ROW;
            let spent = low + elapsed * slow + exit;
            let budget = (paid + 2) * ROW;
            if spent < budget {
                // A first turn raises every remaining approach beat.
                // For the witness, delay it until the aperture can pay.
                let turn = if root.turns == 63 {
                    0
                } else {
                    elapsed.saturating_sub((budget - spent - 1) / TURN_STEP)
                };
                return Some((cut, turn as usize));
            }
        }
        Some((end + 1, 0))
    }

    // A high-stack search has already used Hold, has infinite soft
    // drop, and can hard-drop now. Without a new low or a kick reset,
    // price the smallest fraction at each pose and charge.
    pub(in super::super) fn coast_entry(&mut self, search: &mut Search<'_>) {
        let g = self.game;
        let graph = self.graph;
        let spare = g.lock_resets < super::MAX_LOCK_RESETS;
        if graph.boundary
            || g.gravity >= 3.5
            || spare && self.peak >= 4.
            || self.levels[0].get(0) != Need::NEVER
            || minimum_probe(g.gravity, g.rotation_resets) < 1.
        {
            return;
        }
        // The turn limits cover this window only. An unrestricted
        // projection needs the entire geometric basin of the goals.
        let shaft = spare
            .then(|| self.shaft_floor())
            .flatten()
            .filter(|&y| y >= g.lowest_y);
        let single = shaft.is_some();
        let low = shaft.unwrap_or(g.lowest_y);
        if !single {
            let paths = std::cell::OnceCell::new();
            if graph.vertices.iter().enumerate().any(|(i, v)| {
                v.pose.0.y < low
                    && paths.get_or_init(|| graph.productive(g, &self.goal, None))[i] != usize::MAX
                    || self.levels[0].get(i) == Need::NEVER
                        && graph.below(v).last().is_some_and(|&j| {
                            self.goal[j]
                                || spare && v.keeps_excess && self.levels[0].get(j) != Need::NEVER
                        })
            }) {
                return;
            }
        }
        let width = graph.len();
        let lanes = usize::from(64 - g.rotation_resets);
        let size = width * lanes;
        let deadline = (search.deadline - g.now()).ticks() / 5;
        let window = if single {
            self.horizon as u64
        } else {
            deadline
        };
        let end = window.min(u64::from(ROW / TURN_STEP)) as usize;
        let mut prev = vec![0usize; size * (end + 1)];
        let mut seen = vec![0u64; width];
        let mut seeds = Vec::new();
        let start = super::Body::read(g, true).phase();
        // With no new low, full charge lasts through the gate.
        let short = (2. - minimum_probe(g.gravity, 63)) * f64::from(ROW);
        let skip = u64::from(single && super::pair::skips_air(g, start, short, end as u64)) << 63;
        let opening = start * f64::from(ROW);
        let phase = ((opening + 0.4999) as u32).clamp(1, ROW - 1);
        // If there is no budget for a second short row, every earlier
        // free fall spent two rows per beat. The very first one already
        // needed enough charge to do so from the opening fraction.
        // If that speed cannot shed the fraction by the gate, only
        // whole slams and blocked waits can precede the entrance.
        let direct = single && {
            let loss = |turns| {
                end as f64 * ((2. - minimum_probe(g.gravity, turns)) * f64::from(ROW) + 0.5001)
            };
            let high = ((opening + 0.5001) as u32).clamp(1, ROW - 1);
            let reach = (self.peak * 100_000. + 1.5001) as u32;
            let charge = 30 + (2 * ROW - high - reach).div_ceil(TURN_STEP) as u8;
            loss(g.rotation_resets) <= f64::from(ROW + phase)
                && (charge > 63 || loss(charge) <= f64::from(phase))
        };
        let mut later = Vec::new();
        let mut queue = super::VecDeque::new();
        // A low phase can price a two-row jump without reaching its
        // second row. On a miss keep individual speeds for the witness.
        let mut first_hit = None;
        'pass: loop {
            let witness = first_hit.is_some();
            let mut clock = g.clock();
            let mut residue = phase % TURN_STEP;
            let mut spread = ((opening + 0.5001) as u32).clamp(1, ROW - 1) - phase;
            later.clear();
            seeds.push((phase, g.rotation_resets, 0usize, 0usize));
            for t in 0..first_hit.unwrap_or(end) {
                let base = size * t;
                let travel = clock.gravity * 100_000.;
                // A third row after a gravity rise needs a near-integer
                // launch. An airborne one-row gate excludes that speed.
                let high = (travel + 0.0001).ceil() as u32 + 1;
                let third = !single
                    && clock.gravity >= 3.5
                    && (spare || residue + spread + high + super::MAX_BOOST >= 2 * ROW + TURN_STEP);
                let rows = 2 + usize::from(third);
                // A wait spans at most ten beats. A deficit below .05
                // microcell per beat rounds away even without a split.
                let natural = (travel + 0.0499) as u32;
                let opening_tie = t == 0 && travel - f64::from(natural) > 0.2501;
                // Turns and paid rows are multiples of .05. With no spare
                // reset, every beat must spend gravity. The fractional part
                // stays on that grid up to rounding and one nudge per beat.
                residue = (residue + natural) % TURN_STEP;
                spread += high - natural;
                let floor = if !spare && residue + spread < TURN_STEP {
                    residue
                } else {
                    0
                };
                let mut hit = None;
                // Taps keep phase. Once the lower fractions have flooded
                // the graph, only a lower charge can improve a pose.
                seeds.sort_unstable_by_key(|&(cell, turns, ..)| cell * 64 + u32::from(turns));
                seen.fill(skip);
                let step = super::flight(clock.now.ticks(), clock.gravity, 1);
                for (cell, turns, from, parent) in seeds.drain(..) {
                    if seen[from] & (1 << turns) != 0 {
                        continue;
                    }
                    queue.push_back((from, turns, parent));
                    while let Some((i, turns, parent)) = queue.pop_front() {
                        if seen[i] & (1 << turns) != 0 {
                            continue;
                        }
                        seen[i] |= if witness {
                            1u64 << turns
                        } else {
                            u64::MAX << turns
                        };
                        let v = &graph.vertices[i];
                        let stride = natural + u32::from(turns - 30) * TURN_STEP;
                        // The next entrance must spend the entire cell as
                        // shortfall from two rows. Neither the charge nor
                        // gravity can fall on the approach.
                        if v.pose.0.y < low
                            || single && cell >= (end - t) as u32 * (2 * ROW).saturating_sub(stride)
                        {
                            continue;
                        }
                        let slot = base + usize::from(turns - g.rotation_resets) * width + i;
                        prev[slot] = parent;
                        for &(j, edge) in graph.exits(v) {
                            let j = usize::from(j);
                            let after = if matches!(edge, Edge::Turn | Edge::Kick) {
                                (turns + 1).min(63)
                            } else {
                                turns
                            };
                            if seen[j] & (1 << after) == 0 {
                                // At saturation all taps have the same cost.
                                // FIFO avoids a long detour on the way in.
                                if after == turns && (!spare || turns < 63) {
                                    queue.push_front((j, after, slot));
                                } else {
                                    queue.push_back((j, after, slot));
                                }
                            }
                        }
                        // With one reset left an overrun can survive only
                        // before the first tap. Grant support immediately
                        // and on every later beat, at the unchanged cell.
                        if spare && v.keeps_excess {
                            let bottom = graph.below(v).last().copied().unwrap_or(i);
                            later.push((cell, turns, bottom, slot));
                        }
                        // Interpolate the actual microcell displacement
                        // over an uncut wait. A virtual cut can have zero
                        // phase even though real cuts nudge off integers.
                        let exact = || {
                            let base = super::super::height_origin(v.pose.0.piece)
                                - 1.
                                - f64::from(v.pose.0.y);
                            let fall = |y| crate::realtime::free_fall_y(y, step(turns)) - base;
                            let end = fall(base + f64::from(cell.max(1)) / f64::from(ROW));
                            if !witness && cell <= 1 {
                                end.min(fall(base))
                            } else {
                                end
                            }
                        };
                        let mut sum = cell + stride;
                        if witness {
                            if step(turns) > f64::from(v.controls.clearance) {
                                continue;
                            }
                            sum = (exact() * f64::from(ROW)).round() as u32;
                        } else if opening_tie && !v.below.is_empty() {
                            // The opening beat starts a real wait. If more
                            // than a quarter cell per beat was rounded away,
                            // every longer wait also gains at least one cell.
                            sum += u32::from(exact() * f64::from(ROW) > f64::from(sum) + 0.5);
                        }
                        for (n, &j) in graph.below(v).iter().take(rows).enumerate() {
                            let delta = (n as u32 + 1) * ROW;
                            if witness && sum < delta {
                                continue;
                            }
                            let next = sum.saturating_sub(delta).max(floor);
                            if next >= ROW {
                                continue;
                            }
                            // The first entrance uses a real single beat.
                            // Keep a missed tie as an intermediate row of
                            // an uncut flight, not as a witness endpoint.
                            if self.levels[0].get(j) == Need::NEVER
                                || single && n == 0 && exact() > 2.
                            {
                                if !direct {
                                    later.push((next, turns, j, slot));
                                }
                            } else if hit.is_none() || !spare && !graph.vertices[j].below.is_empty()
                            {
                                let pos = slot + size + j - i;
                                prev[pos] = slot;
                                hit = Some(pos);
                            }
                        }
                    }
                }
                if let Some(pos) = hit {
                    if !witness {
                        self.first_flight = self.first_flight.max(t + 1);
                    }
                    let targets = search.possible.len();
                    let time = |index: usize| {
                        super::Time::from_ticks(g.now().ticks() + (index / lanes) as u64 * 5)
                    };
                    self.play_flight(search, &prev, pos, 0, time, None);
                    if !witness && search.possible.len() == targets {
                        first_hit = Some(t + 1);
                        continue 'pass;
                    }
                    return;
                }
                std::mem::swap(&mut seeds, &mut later);
                clock.advance(1);
            }
            if !witness {
                self.first_flight = self.first_flight.max(end + 1);
                if end as u64 == deadline {
                    search.possible.clear();
                }
            }
            return;
        }
    }

    // Try a route before building the timed cone. All earlier windows
    // have been settled; advancing within this one also requires proof
    // that the whole intervening prefix has no entrance.
    pub(in super::super) fn trial_entrance(
        &mut self,
        search: &mut Search<'_>,
        first: usize,
        end: usize,
    ) -> bool {
        let g = self.game;
        let root = super::Body::read(g, true);
        if !(2..=(ROW / TURN_STEP) as usize).contains(&first)
            || self.first_flight > end
            || root.turns < 30
            || self.peak >= 20.
            || self.levels[0].get(0) != Need::NEVER
        {
            return false;
        }
        let targets = search.possible.len();
        if root.total == 31
            && (root.resets == super::MAX_LOCK_RESETS
                && (!root.regular() && (search.deadline - g.now()).ticks() / 5 <= 10
                    || self.graph.vertices.iter().any(|v| v.pose.0.y < root.low))
                || root.resets + 1 == super::MAX_LOCK_RESETS)
        {
            self.coast_entry(search);
            if search.possible.len() != targets {
                return true;
            }
        }
        if !root.regular() {
            return false;
        }
        // The opening three cuts already have direct crossing tests.
        // Price only through this short window, never later arrivals.
        let last = end.min(self.segments.len());
        if (4..=last).contains(&first)
            && let Some((cut, first_turn)) = self.metered_price(first, last)
        {
            self.first_flight = self.first_flight.max(cut);
            if cut <= last {
                self.pair_flight(search, 0, cut, &Chamber::Metered { first_turn });
            }
            return search.possible.len() != targets;
        }
        if root.turns == 30 {
            return false;
        }
        let minimum = minimum_probe(g.gravity, 0);
        if self.graph.vertices[0].may_recharge {
            if first <= 3
                && minimum >= 1.
                && let Some(price) = self.reentry_price()
            {
                let cut = price.max(first);
                if cut <= end {
                    self.pair_flight(search, cut - 2, 2, &Chamber::Record);
                }
            }
        } else if minimum < 1.5 && root.total == 31 && root.resets == super::MAX_LOCK_RESETS {
            // Full speed can accumulate the extra row away from the
            // entrance, then change shafts on the last beat.
            let speed = minimum_probe(g.gravity, 63);
            let rows = speed as u32;
            let low = (speed * f64::from(ROW) + 0.4999) as u32 - rows * ROW;
            let high = ((self.peak + 16.5) * 100_000. + 0.5001) as u32 - rows * ROW;
            let phase = root.phase() * f64::from(ROW);
            if high > 0 {
                let remaining = ROW.saturating_sub((phase + 0.5001) as u32);
                let cut = first.max(remaining.div_ceil(high) as usize);
                if cut > 2
                    && cut <= end.min((ROW / TURN_STEP) as usize)
                    && (phase + 0.4999) as u32 + low * (cut as u32 - 1) < ROW
                    && (cut == first || self.early_entry(cut - 1) == Some(false))
                {
                    self.pair_flight(search, 0, cut, &Chamber::Charged(rows as usize));
                }
            }
        }
        search.possible.len() != targets
    }

    pub(in super::super) fn crossing(&self, search: &Search<'_>, cut: usize) -> Crossing {
        let g = self.game;
        let graph = self.graph;
        let minimum = minimum_probe(g.gravity, 0);
        let loss = ((2. - minimum) * f64::from(ROW)).ceil() as u32 + 1;
        if loss * 2 >= ROW || !graph.lowered.is_empty() || self.shaft_floor().is_none() {
            return Crossing::Open;
        }
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        if terminal(0) {
            return Crossing::Open;
        }
        let Some(exits) = graph.mouths(|i| !terminal(i), terminal) else {
            return Crossing::Open;
        };
        if self.start_misses(
            super::Body::read(g, true),
            loss,
            (search.deadline - g.now).ticks() / 5,
        ) {
            return Crossing::Closed;
        }
        let Some(chamber) = graph.chamber(&exits, g.lowest_y, |i| !terminal(i)) else {
            return Crossing::Open;
        };
        let outside = |i: usize| !terminal(i) && !chamber[i];
        if !outside(0) {
            return Crossing::Open;
        }
        let Some(entries) = graph.mouths(outside, |i| chamber[i]) else {
            return Crossing::Open;
        };
        if g.total_rotations <= 30 {
            let fits = entries.iter().any(|m| {
                let p = graph.vertices[m.from].pose.0;
                let row = super::super::height_origin(p.piece) - f64::from(p.y);
                crate::realtime::free_fall_y(row - 1. + 0.1, minimum) <= row + 1.
            });
            if fits {
                if graph.young(&entries, g.total_rotations, |i| i == 0) {
                    return Crossing::Open;
                }
            } else {
                // If the last kick could have reset phase to .1 it would
                // skip this entrance. Check for any kick-free alternative.
                let mut feeders = vec![false; graph.len()];
                let mut stack = Vec::new();
                for m in &entries {
                    feeders[m.from] = true;
                    stack.push(m.from);
                }
                while let Some(i) = stack.pop() {
                    if i == 0 {
                        return Crossing::Open;
                    }
                    for &(j, edge) in graph.incoming(&graph.vertices[i]) {
                        let j = usize::from(j);
                        if !matches!(edge, Edge::Kick) && outside(j) && !feeders[j] {
                            feeders[j] = true;
                            stack.push(j);
                        }
                    }
                }
                if graph
                    .vertices
                    .iter()
                    .enumerate()
                    .any(|(i, v)| outside(i) && graph.below(v).iter().any(|&j| feeders[j]))
                {
                    return Crossing::Open;
                }
            }
        }

        // At entry, every hard drop in the tap closure can already be
        // made. Its settled time bounds how early that entrance opened.
        let mut first = vec![1; graph.len()];
        let mut stack = Vec::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            if chamber[i]
                && let Some(known) = search.locks.get(&v.target)
            {
                let at = ((known.at - g.now).ticks() / 5) as usize;
                if at > 1 && at <= cut {
                    first[i] = at;
                    stack.push(i);
                }
            }
        }
        while let Some(i) = stack.pop() {
            for &(j, _) in graph.incoming(&graph.vertices[i]) {
                let j = usize::from(j);
                if chamber[j] && first[j] < first[i] {
                    first[j] = first[i];
                    stack.push(j);
                }
            }
        }
        let Some(start) = entries.iter().map(|m| first[m.to]).min() else {
            return Crossing::Closed;
        };
        let duration = (ROW / loss) as usize;
        let mut earliest = start + duration;
        if g.rotation_resets > 30 {
            // Without a new low the boost lasts through both entrances.
            // Otherwise the last record may force a third short fall
            // just to get back into the approach to the first one.
            let slow = loss.saturating_sub(u32::from(g.rotation_resets - 30) * TURN_STEP);
            let steady = ROW
                .checked_div(slow)
                .map_or(usize::MAX, |n| start + n as usize);
            if steady > earliest
                && let Some(approach) = graph.chamber(&entries, g.lowest_y, outside)
                && let Some(extra) = graph.mouths(|i| outside(i) && !approach[i], |i| approach[i])
                && !graph.young(&extra, g.total_rotations, |i| {
                    graph.vertices[i].pose.0.y < g.lowest_y
                })
            {
                let mut fresh = usize::MAX;
                if !extra.is_empty() {
                    // A same-cut record is always an instant drop onto
                    // support. An airborne record costs at least one beat.
                    let mut seen = vec![false; graph.len()];
                    for m in &extra {
                        seen[m.from] = true;
                        stack.push(m.from);
                    }
                    fresh = 2 + (2 * ROW / loss) as usize;
                    while let Some(i) = stack.pop() {
                        let v = &graph.vertices[i];
                        if v.pose.0.y < g.lowest_y && v.below.is_empty() {
                            fresh -= 1;
                            break;
                        }
                        for &(j, _) in graph.incoming(v) {
                            let j = usize::from(j);
                            if !seen[j] {
                                seen[j] = true;
                                stack.push(j);
                            }
                        }
                    }
                }
                earliest = earliest.max(steady.min(fresh));
            }
        }
        if earliest as u64 > (search.deadline - g.now).ticks() / 5
            || duration >= 10 && !graph.enough_descent(&chamber, &entries, &exits, loss)
        {
            return Crossing::Closed;
        }
        if cut < earliest {
            Crossing::Later(earliest)
        } else if cut == earliest && start > 1 && cut - start <= 10 {
            Crossing::Tight {
                start,
                chamber: Chamber::Airborne(chamber),
            }
        } else {
            Crossing::Open
        }
    }
}
