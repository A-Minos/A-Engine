//! Single-row airborne entrances into successive tap closures. Between
//! two entrances with no new record or kick reset, charge only increases.
//! Every short crossing must spend some of the same fractional row.

use super::super::Search;
use super::{Edge, Graph, Need, ROW, Slice, TURN_STEP, minimum_probe};

pub(in super::super) enum Crossing {
    Open,
    Closed,
    Later(usize),
    Tight { start: usize, chamber: Vec<bool> },
}

struct Mouth {
    from: usize,
    to: usize,
}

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
            Crossing::Tight { start, chamber }
        } else {
            Crossing::Open
        }
    }
}
