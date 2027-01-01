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
    Record { hold_first: bool },
    Metered { first_turn: usize },
}

struct Mouth {
    from: usize,
    to: usize,
}

// Only Price and Complete bound the time of every possible entrance.
// Trial keeps a single route per charge to realize the lower bound.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CoastPass {
    Price,
    Trial,
    Complete,
}

// Signed microcells relative to a two-row beat. Moving past the
// upper edge of a row gives a negative starting offset.
#[derive(Clone, Copy)]
struct Drift {
    lo: i32,
    hi: i32,
}

impl Drift {
    const NONE: Self = Self {
        lo: i32::MAX,
        hi: i32::MIN,
    };

    fn include(&mut self, other: Self) {
        self.lo = self.lo.min(other.lo);
        self.hi = self.hi.max(other.hi);
    }

    // Each missing turn can shed .05 rows per beat. Check both the
    // residue modulo .05 and the distance to the last whole row.
    fn limit(self, lo: u32, hi: u32, beats: usize) -> u8 {
        if self.lo > self.hi {
            return 0;
        }
        let gap = (hi as i32 - self.lo).rem_euclid(ROW as i32) as u32;
        let spread = (self.hi - self.lo) as u32 + (hi - lo);
        if gap <= spread {
            63
        } else if beats == 0 || gap % TURN_STEP > spread {
            0
        } else {
            63 - (gap - spread).div_ceil(beats as u32 * TURN_STEP) as u8
        }
    }
}

// Even the first microcell would round up into the second row,
// followed by the integer nudge. Ties at 1.5 cells stay open.
const SKIP_ONE: f64 = 2. - 1.49999 / ROW as f64;

#[derive(Clone, Copy)]
enum GridDrift {
    Stable,
    Carry { earliest: usize, latest: usize },
    Tied(usize),
    Either,
}

// One six-bit field per .05 phase: a presence bit (zero for
// unreachable), four bits of spare resets, and a high guard bit
// for parallel subtraction. Saturated paths merge by OR.
#[derive(Clone, Copy, Default)]
struct Credits(u128);
impl Credits {
    const WIDTH: u32 = 6;
    const CELLS: u32 = ROW / TURN_STEP;
    const BITS: u32 = Self::CELLS * Self::WIDTH;
    const MASK: u128 = (1 << Self::BITS) - 1;
    const ONE: u128 = Self::MASK / ((1 << Self::WIDTH) - 1);
    const TOP: u128 = Self::ONE << 5;
    const KICK: u32 = Self::CELLS / 10;

    // A tap spends one reset without deactivating a capped lane.
    // A support overrun, in contrast, needs a spare but spends none.
    fn inputs(self) -> (Self, u128) {
        let spare = ((self.0 | Self::TOP) - 3 * Self::ONE) & Self::TOP;
        (Self(self.0 - (spare >> 4)), self.0 & (spare - (spare >> 5)))
    }

    fn at(self, cell: u32) -> u8 {
        ((self.0 >> (Self::WIDTH * cell)) & 31) as u8
    }

    fn after_kick(self) -> u128 {
        let best = (0..Self::CELLS).map(|i| self.at(i)).max().unwrap();
        u128::from(best) << (Self::WIDTH * Self::KICK)
    }

    fn merge(&mut self, value: u128) -> bool {
        if value & !self.0 == 0 {
            return false;
        }
        if value & !Self::ONE == 0 {
            self.0 |= value;
            return true;
        }
        let improved = ((value | Self::TOP) - self.0 - Self::ONE) & Self::TOP;
        if improved != 0 {
            let mask = improved - (improved >> 5);
            self.0 ^= (value ^ self.0) & mask;
        }
        improved != 0
    }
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

    // A descent reduces the remaining time; an inverse turn reduces
    // the charge. Only horizontal predecessors can cycle within a
    // layer. Trace just the chosen phase, after the first hit.
    fn trace_grid(
        &self,
        search: &mut Search<'_>,
        (gate, mut t, mut turns, mut phase): (usize, usize, u8, u32),
        distance: impl Fn(usize, u8, usize, u32) -> Option<(u32, bool)>,
        late: bool,
        get: impl Fn(usize, u8, usize) -> Credits,
    ) {
        use super::super::{Action, InputKey, Link, Time, rotation_key};
        let graph = self.graph;
        let g = self.game;
        let mut trail = vec![(gate, 0usize, t + 1, Action::Wait { soft: false })];
        let mut cursor = 0;
        let mut seen = vec![0u16; graph.len()];
        let mut above = Vec::new();
        'path: loop {
            let Some(&(i, _, _, _)) = trail.get(cursor) else {
                return;
            };
            if i == 0 && t == 0 && turns == g.rotation_resets {
                break;
            }
            let v = &graph.vertices[i];
            let need = get(t, turns, i).at(phase);
            let layer = ((t as u16) << 8) | u16::from(turns);
            seen[i] = layer;
            for &(j, e) in graph.incoming(v) {
                let j = usize::from(j);
                let turn = matches!(e, Edge::Turn | Edge::Kick);
                if !turn && seen[j] == layer {
                    continue;
                }
                let q = turns - u8::from(turn);
                let src = get(t, q, j);
                if src.0 == 0 {
                    continue;
                }
                let tapped = src.inputs().0;
                if matches!(e, Edge::Kick)
                    && g.total_rotations.min(31) as u8 + (q - g.rotation_resets) <= 30
                {
                    if phase != Credits::KICK {
                        continue;
                    }
                    let Some(earlier) = (0..Credits::CELLS).find(|&k| tapped.at(k) >= need) else {
                        continue;
                    };
                    phase = earlier;
                }
                if tapped.at(phase) < need {
                    continue;
                }
                let p = graph.vertices[j].pose.0;
                let dst = v.pose.0;
                if turn {
                    trail.push((j, cursor, t, Action::Tap(rotation_key(p.rot, dst.rot))));
                    turns = q;
                    cursor = trail.len() - 1;
                    continue 'path;
                }
                seen[j] = layer;
                let key = if p.x < dst.x {
                    InputKey::MoveRight
                } else {
                    InputKey::MoveLeft
                };
                let action = if p.y == dst.y {
                    Action::Tap(key)
                } else {
                    Action::Slam(key)
                };
                trail.push((j, cursor, t, action));
            }
            if t != 0 {
                let span = t.min(1 + ((g.now.ticks() % 50 / 5) as usize + t - 1) % 10);
                above.clear();
                above.push(i);
                while let Some(j) = above.pop() {
                    let w = &graph.vertices[j];
                    if v.below.is_empty() && get(t - 1, turns, j).at(phase) >= need.max(3) {
                        trail.push((j, cursor, t, Action::Wait { soft: true }));
                        t -= 1;
                        cursor = trail.len() - 1;
                        continue 'path;
                    }
                    let height = (w.pose.0.y - v.pose.0.y) as u32 * Credits::CELLS + phase;
                    let room = u32::from(w.controls.clearance) * Credits::CELLS;
                    for dt in 1..=span {
                        let Some((advance, borrow)) = distance(t - dt, turns, dt, room) else {
                            break;
                        };
                        if advance > height + u32::from(borrow) {
                            break;
                        }
                        let nominal =
                            ((2. * g.gravity).round() as u32 + u32::from(turns - 30)) * dt as u32;
                        for option in 0..=u32::from(borrow) {
                            // Try the nominal step before an uncertain
                            // carry or borrow when recovering inputs.
                            let debt = if borrow && advance > nominal {
                                1 - option
                            } else {
                                option
                            };
                            let Some(earlier) = (height + debt).checked_sub(advance) else {
                                continue;
                            };
                            // The integer nudge leaves at least one
                            // microcell, except for an untouched raw
                            // start. Do not trace a borrow that even
                            // this lowest incoming fraction would miss.
                            if debt != 0 && earlier == 0 {
                                let raw = super::Body::read(g, true).phase() * f64::from(ROW);
                                let step = super::flight(
                                    g.now().ticks() + 5 * (t - dt) as u64,
                                    g.gravity,
                                    dt as u64,
                                )(turns);
                                if raw.min(1.) + step * f64::from(ROW) + 0.4999
                                    >= f64::from(advance * TURN_STEP)
                                {
                                    continue;
                                }
                            }
                            if earlier < Credits::CELLS && get(t - dt, turns, j).at(earlier) >= need
                            {
                                trail.push((j, cursor, t, Action::Wait { soft: false }));
                                phase = earlier;
                                t -= dt;
                                cursor = trail.len() - 1;
                                continue 'path;
                            }
                        }
                    }
                    above.extend(w.above());
                }
            }
            cursor += 1;
        }
        let path = std::iter::successors(Some(cursor), |&i| (i != 0).then_some(trail[i].1))
            .collect::<Vec<_>>();
        let mark = search.links.len();
        let mut waiting = false;
        for i in path.into_iter().rev() {
            let (_, _, at, action) = trail[i];
            // Recover a late carry by letting adjacent free waits
            // round once per frame. Replay still checks each probe.
            let natural = matches!(action, Action::Wait { soft: false });
            if late && natural && waiting {
                continue;
            }
            waiting = natural;
            let time = Time::from_ticks(g.now.ticks() + 5 * at as u64);
            search
                .links
                .push(Link::new(search.links.len() + 1, time, action));
        }
        self.finish_entrance(search, mark);
        search.links.truncate(mark);
    }

    // A raw half tie is resolved by the first nonzero fall. If
    // every opening tap stays on the same airborne row, the first
    // probe still sees the exact restored bits for every charge.
    fn opening_band(
        &self,
        root: super::Body,
        natural: u32,
        end: usize,
        after: Option<(f64, u32)>,
    ) -> Option<u32> {
        let graph = self.graph;
        let g = self.game;
        let mut seen = vec![false; graph.len()];
        seen[0] = true;
        let mut stack = vec![0];
        let mut cap = root.turns;
        while let Some(i) = stack.pop() {
            let v = &graph.vertices[i];
            cap = cap.max(self.limit(i, end).unwrap_or(0));
            if v.pose.0.y != root.pose.y || v.below.is_empty() {
                return None;
            }
            for &(j, _) in graph.exits(v) {
                let j = usize::from(j);
                if !std::mem::replace(&mut seen[j], true) {
                    stack.push(j);
                }
            }
        }
        // A whole probe fixes the fraction for the rest of that
        // segment, including an overrun. Check the fractional first
        // probes separately, preserving the actual clock arithmetic.
        let band = |step| {
            let y = crate::realtime::free_fall_y(g.falling_y, step);
            let cell = ((y - g.falling_y.floor()) * f64::from(ROW)).round() as u32;
            let index = cell / TURN_STEP;
            if let Some((least, most)) = after {
                // Before the next paid descent only whole probes can
                // occur. Prepay a certain carry if it preserves this row.
                let residue = cell % TURN_STEP;
                if residue.max(1) + most >= TURN_STEP {
                    if f64::from(TURN_STEP - residue) > least + 0.4999
                        || index % Credits::CELLS == Credits::CELLS - 1
                    {
                        return None;
                    }
                    return Some(index + 1);
                }
            }
            Some(index)
        };
        let base = band(1.)? - Credits::CELLS;
        let ticks = g.now().ticks();
        for dt in 1..=(end as u64).min(10 - ticks % 50 / 5) {
            let travel = super::flight(ticks, g.gravity, dt);
            for turns in root.turns..=cap {
                let step = travel(turns);
                if step >= 1. && after.is_none() {
                    break;
                }
                if band(step)? != base + (natural + u32::from(turns - 30)) * dt as u32 {
                    return None;
                }
            }
        }
        Some(base)
    }

    // Project the restored phase. If every beat is paid we can
    // bound the first carry over all partitions. Otherwise keep
    // the adjacent advances until a physical replay resolves them.
    fn grid_opening(
        &self,
        root: super::Body,
        natural: u32,
        rates: &[f64],
    ) -> Option<(Credits, GridDrift)> {
        let end = rates.len();
        let initial = root.phase() * f64::from(ROW);
        let low = (initial + 0.4999) as u32;
        let high = (initial + 0.5001) as u32;
        if high >= ROW {
            return None;
        }
        let budget = u128::from(2 * (super::MAX_LOCK_RESETS - root.resets) + 1);
        let lane = |p: u32| budget << (p * Credits::WIDTH);
        let phase = low / TURN_STEP;
        // At a half-microcell tie retain both possible opening bands.
        let opening = Credits(lane(phase) | lane(high / TURN_STEP));
        let remainder = |gravity: f64| (gravity - f64::from(natural) * 0.5) * f64::from(ROW) / 10.;
        // An uncut leg at the restored rate ends at the next frame
        // boundary at the latest. A rise can leave less than a whole
        // frame at that rate. If even this longest leg rounds away
        // the drift, every split preserves the same opening band.
        let first_rise = rates
            .iter()
            .position(|&r| r > self.game.gravity)
            .unwrap_or(end);
        let bias = remainder(self.game.gravity);
        let drift = bias.abs() * first_rise.min(10) as f64;
        let aligned = drift < 0.4999
            && (phase != high / TURN_STEP || drift + (initial - f64::from(low)).abs() < 0.4999);
        let short = if aligned { 0. } else { -bias };
        let rise = if aligned && self.peak == self.game.gravity {
            0.
        } else {
            remainder(self.peak)
        };
        if short > 0. && rise <= 0. {
            // Overruns and whole slams preserve the residue. Until
            // the first paid descent no tap can inspect it after
            // kick immunity. Prepay one borrow only if even the
            // shortest paid step strictly crosses the boundary,
            // before and after rounding the restored height. Equality
            // can instead nudge an exact integer to microcell one.
            let debt = end as u32 * (short + 0.0001).ceil() as u32;
            if root.total < 31 || phase != high / TURN_STEP || debt >= TURN_STEP {
                return None;
            }
            if low % TURN_STEP >= debt {
                return Some((opening, GridDrift::Stable));
            }
            let residue = (initial - f64::from(phase * TURN_STEP)).max(f64::from(high % TURN_STEP));

            if phase == 0 || -remainder(self.peak) <= residue + 0.5001 {
                // At a tie the crossing depends on the split and
                // contact history. Grant a borrow on any paid step.
                return Some((opening, GridDrift::Either));
            }
            return Some((Credits(lane(phase - 1)), GridDrift::Stable));
        }
        if rise == 0. {
            if phase != high / TURN_STEP
                && root.total == 31
                && let Some(band) = self.opening_band(root, natural, end, None)
            {
                return Some((Credits(lane(band)), GridDrift::Stable));
            }
            return Some((opening, GridDrift::Stable));
        }
        let span = end as u32 * (rise.max(short) + 0.0001).ceil() as u32;
        if span + 1 >= TURN_STEP {
            return None;
        }
        // A single beat to the seam fixes the exact rounded height,
        // whether it falls freely or overruns. The rates thereafter
        // never decrease. Accept one common projected starting band
        // only if it matches every opening and its row displacement.
        if root.total == 31
            && self.game.now().ticks() % 50 == 45
            && remainder(rates[1]) > 0.
            && let Some(p) =
                self.opening_band(root, natural, end, Some((remainder(rates[1]), span)))
        {
            return Some((Credits(lane(p)), GridDrift::Stable));
        }
        if phase != high / TURN_STEP {
            // Until the first rise, regular steps preserve the band
            // chosen by the first probe. The upper side of a tie is
            // then too far from the next wrap to carry again.
            if short == 0.
                && root.total == 31
                && let Some(band) = self.opening_band(root, natural, end, None)
                && band == high / TURN_STEP
            {
                return Some((Credits(lane(band)), GridDrift::Stable));
            }
            // The lower side of a rounded tie is one microcell
            // below the boundary until the first rise. With no
            // overrun or kick reset it carries then, exactly once.
            if short == 0.
                && root.total == 31
                && root.resets == super::MAX_LOCK_RESETS
                && first_rise < end
                && remainder(rates[first_rise]) > 0.5001
            {
                return Some((opening, GridDrift::Tied(first_rise + 1)));
            }
            return (root.total == 31).then_some((opening, GridDrift::Either));
        }
        // Even with spare resets, the negative prefix cannot borrow
        // if its total worst loss fits the residue, or if no split
        // can spend half a microcell before the first rise.
        let down = rates
            .iter()
            .copied()
            .take_while(|&g| remainder(g) < 0.)
            .count() as u32;
        let stable_start = short <= 0.
            || root.total == 31
                && (low % TURN_STEP >= down * (short + 0.0001).ceil() as u32
                    || short * f64::from(down) + (initial - f64::from(low)).abs() < 0.4999);
        if stable_start && (high % TURN_STEP).max(1) + span < TURN_STEP {
            return Some((opening, GridDrift::Stable));
        }
        // An immune, capped approach pays for every live beat. Bound
        // the signed residue over every partition of each frame. A
        // negative start must already borrow on the first beat.
        if root.total < 31 {
            return None;
        }
        if root.resets < super::MAX_LOCK_RESETS || short > 0. && phase == 0 {
            return (short > 0.).then_some((opening, GridDrift::Either));
        }
        let (shifted, threshold) = if short > 0. {
            (Credits(lane(phase - 1)), 0.)
        } else {
            (opening, f64::from(TURN_STEP))
        };
        let raw = initial - f64::from(phase * TURN_STEP);
        let mut bounds = [(0., 0.); Credits::CELLS as usize + 1];
        bounds[0] = (
            raw.min(f64::from(low % TURN_STEP)),
            raw.max(f64::from((high % TURN_STEP).max(u32::from(phase == 0)))),
        );
        let start = (self.game.now.ticks() % 50 / 5) as usize;
        let mut earliest = end + 1;
        let mut latest = end + 1;
        for cut in 1..=end {
            let extra = remainder(rates[cut - 1]);
            let mut lo = f64::INFINITY;
            let mut hi = f64::NEG_INFINITY;
            for dt in 1..=cut.min(1 + (start + cut - 1) % 10) {
                // At the horizon the wait itself has to enter row
                // one. A longer fall cannot serve as the final leg.
                if cut == end
                    && dt > 1
                    && minimum_probe(rates[cut - 1], root.turns) * dt as f64 >= 2.
                {
                    break;
                }
                let (a, b) = bounds[cut - dt];
                let drift = dt as f64 * extra;
                lo = lo.min((a + drift + 0.4999).floor());
                hi = hi.max((b + drift + 0.5001).floor());
            }
            if hi >= threshold {
                if short > 0. && cut == 1 {
                    return Some((opening, GridDrift::Either));
                }
                earliest = earliest.min(cut);
            }
            if lo >= threshold {
                latest = cut;
                break;
            }
            // An integer nudge only widens a zero residue to one.
            bounds[cut] = (lo, if hi == 0. { 1. } else { hi });
        }
        Some((shifted, GridDrift::Carry { earliest, latest }))
    }

    // If the ordinary cone admits saturation, it charges no turns on
    // the way back from a saturated exit. Here the gate is narrower:
    // even the lowest phase must not reach the second row. Subtract
    // one per required turn, leaving every uncut descent free.
    fn gate_caps(&self, gates: &[usize], ceiling: u8) -> Vec<u8> {
        let graph = self.graph;
        let mut caps = vec![0; graph.len()];
        let mut queue = super::VecDeque::new();
        for &i in gates {
            caps[i] = ceiling;
            queue.push_back(i);
        }
        while let Some(i) = queue.pop_front() {
            let cap = caps[i];
            let v = &graph.vertices[i];
            let mut offer = |j: usize, turn: bool| {
                let bound = cap - u8::from(turn);
                if bound >= self.game.rotation_resets && caps[j] < bound {
                    caps[j] = bound;
                    if turn {
                        queue.push_back(j);
                    } else {
                        queue.push_front(j);
                    }
                }
            };
            for &(j, e) in graph.incoming(v) {
                offer(usize::from(j), matches!(e, Edge::Turn | Edge::Kick));
            }
            for j in v.above() {
                offer(j, false);
            }
        }
        caps
    }

    // No record on an approach, and the gate has to be crossed
    // before charge saturates. Keep whole .05 steps of the speed;
    // bound the remainder, frame rises, rounding and integer nudges
    // over the whole window. A fresh kick restarts on the same grid.
    fn grid_entrance(
        &self,
        search: &mut Search<'_>,
        gates: &[usize],
        first: usize,
        end: usize,
    ) -> Option<usize> {
        let graph = self.graph;
        let g = self.game;
        let b = super::Body::read(g, true);
        let natural = (g.gravity * 2.).round() as u32;
        let mut rates = [g.gravity; Credits::CELLS as usize];
        let mut clock = g.clock();
        for rate in &mut rates[..end] {
            *rate = clock.gravity;
            clock.advance(1);
        }
        let (opening, drift) = self.grid_opening(b, natural, &rates[..end])?;
        let ambiguous = match drift {
            GridDrift::Stable => false,
            GridDrift::Carry { earliest, latest } => earliest != latest,
            GridDrift::Either | GridDrift::Tied(_) => true,
        };
        let dual = (opening.0 & Credits::ONE).count_ones() > 1;
        let uncertain = ambiguous || dual;
        // The rounded height and the unrounded excess probe need
        // not agree at support, even on an integral grid step.
        let distance = |mode: usize, t: usize, q: u8, dt: usize, room: u32| {
            let nominal = (natural + u32::from(q - 30)) * dt as u32;
            let delta = rates[t] * 2. - f64::from(natural);
            let (advance, possible) = match drift {
                GridDrift::Stable => (nominal, false),
                GridDrift::Tied(at) => (
                    nominal + u32::from(mode == 0 && t < at && t + dt >= at),
                    false,
                ),
                GridDrift::Carry { earliest, latest } => {
                    let (earliest, latest) = if latest == earliest + 1 {
                        (earliest + mode, earliest + mode)
                    } else {
                        (earliest, latest)
                    };
                    let must = t < earliest && t + dt >= latest;
                    let may = t < latest && t + dt >= earliest && nominal < room;
                    (nominal + u32::from(must || may), may && !must)
                }
                // A raw tie already seeds both sides of the boundary.
                // With no kick reset, an initial segment shorter than
                // one band of drift cannot create a third outcome.
                GridDrift::Either if t == 0 && dual => (nominal, false),
                GridDrift::Either => (
                    nominal + u32::from(delta > 0. && nominal < room),
                    delta != 0.,
                ),
            };
            if advance > room
                || (nominal == room
                    && super::flight(g.now().ticks() + 5 * t as u64, rates[t], dt as u64)(q)
                        > f64::from(room / Credits::CELLS))
            {
                return None;
            }
            Some((advance, possible))
        };
        // At the nominal two-row rate a negative drift can still
        // hit row one. The first whole step leaves at least one
        // microcell. Probe that exact minimum on each entrance row,
        // preserving frame-end subtraction and absolute rounding.
        let stop = 30 + 2 * Credits::CELLS as u8 - natural as u8;
        if matches!(drift, GridDrift::Either) && minimum_probe(rates[first - 1], stop) < SKIP_ONE {
            for &gate in gates {
                let p = graph.vertices[gate].pose.0;
                let row = super::super::height_origin(p.piece) - f64::from(p.y);
                let low = (row * f64::from(ROW) + 1.) / f64::from(ROW);
                for (t, &rate) in rates[..end].iter().enumerate().skip(first - 1) {
                    let travel = super::flight(g.now().ticks() + 5 * t as u64, rate, 1)(stop);
                    if crate::realtime::free_fall_y(low, travel - 1.) <= row + 1. {
                        return None;
                    }
                }
            }
        }
        if b.turns >= stop {
            return Some(end + 1);
        }
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;

        // Only allocate the attainable charge interval of each pose.
        let caps = (self.limit(0, end) >= Some(stop)).then(|| self.gate_caps(gates, stop - 1));
        let mut ranges = vec![(1, 0, 0); graph.len()];
        let mut stride = 0usize;
        for &i in &self.active {
            if terminal(i) {
                continue;
            }
            let lo = graph.vertices[i].min_charge.max(b.turns);
            let hi = self
                .limit(i, end)
                .unwrap_or(0)
                .min(caps.as_ref().map_or(stop - 1, |caps| caps[i]));
            if lo <= hi {
                ranges[i] = (lo, hi, stride);
                stride += usize::from(hi - lo + 1);
            }
        }
        let slot = |t: usize, q: u8, i: usize| {
            let (lo, hi, offset) = ranges[i];
            (lo..=hi)
                .contains(&q)
                .then(|| t * stride + offset + usize::from(q - lo))
        };
        let first_slot = slot(0, b.turns, 0)?;
        // Two adjacent possible crossing times must not synthesize
        // two carries (or none). Keep the two complete schedules
        // separate and visit them in chronological order.
        let split = usize::from(
            matches!(drift,GridDrift::Carry{earliest,latest} if latest==earliest+1)
                || matches!(drift, GridDrift::Tied(_)),
        );
        let size = stride * end;
        let mut cells = vec![Credits::default(); size << split];
        let mut queued = vec![u16::MAX; cells.len()];
        let wave = |t: usize, q: u8| t * usize::from(stop - b.turns) + usize::from(q - b.turns);
        // One pending stack per beat and charge, sharing the slots of
        // the phase table. The graph's own length ends each stack.
        let empty = graph.len() as u16;
        let waves = wave(end, b.turns);
        let mut work = vec![empty; waves << split];
        for mode in 0..=split {
            work[mode * waves] = 0;
            queued[mode * size + first_slot] = empty;
            let mut seed = opening;
            if matches!(drift, GridDrift::Tied(_)) {
                let lower = opening.0 & opening.0.wrapping_neg();
                seed.0 = if mode == 0 { lower } else { opening.0 ^ lower };
            }
            cells[mode * size + first_slot] = seed;
        }
        let mut hit = false;
        for layer in 0..end << split {
            let mode = layer & split;
            let t = layer >> split;
            let cells = &mut cells[mode * size..];
            let queued = &mut queued[mode * size..];
            let work = &mut work[mode * waves..];
            let distance = |t, q, dt, room| distance(mode, t, q, dt, room);
            let span = (end - t).min(10 - ((g.now.ticks() % 50 / 5) as usize + t) % 10);
            for q in b.turns..stop {
                let speed = natural + u32::from(q - 30);
                let fresh = b.total + (q - b.turns) <= 30;
                let here = wave(t, q);
                while work[here] != empty {
                    let i = usize::from(work[here]);
                    let v = &graph.vertices[i];
                    let idx = slot(t, q, i).unwrap();
                    work[here] = std::mem::replace(&mut queued[idx], u16::MAX);
                    if self.limit(i, end - t) < Some(q) {
                        continue;
                    }
                    let src = cells[idx];
                    let (tap, soft) = src.inputs();
                    let mut offer =
                        |cells: &mut [Credits], at: usize, n: u8, j: usize, value: u128| {
                            if value == 0 || at >= end {
                                return false;
                            }
                            let Some(dst) = slot(at, n, j) else {
                                return false;
                            };
                            if cells[dst].merge(value) && queued[dst] == u16::MAX {
                                queued[dst] = std::mem::replace(&mut work[wave(at, n)], j as u16);
                            }
                            true
                        };
                    for &(j, e) in graph.exits(v) {
                        let turn = matches!(e, Edge::Turn | Edge::Kick);
                        let value = if fresh && matches!(e, Edge::Kick) {
                            tap.after_kick()
                        } else {
                            tap.0
                        };
                        offer(cells, t, q + u8::from(turn), usize::from(j), value);
                    }
                    let ray = graph.below(v);
                    // An overrun can use soft drop for the first beat
                    // and keep waiting on support with the same charge.
                    if soft != 0 {
                        offer(cells, t + 1, q, ray.last().copied().unwrap_or(i), soft);
                    }
                    let room = ray.len() as u32 * Credits::CELLS;
                    // An airborne split preserves the final row and phase
                    // band. If a split would end at a terminal, inactive or
                    // overcharged vertex, also try longer waits directly.
                    for dt in 1..=span {
                        let Some((advance, borrow)) = distance(t, q, dt, room) else {
                            break;
                        };
                        let more = dt < span && (dt as u32 + 1) * speed <= room;
                        let mut covered = more && !ambiguous;
                        for debt in 0..=u32::from(borrow) {
                            let rows = ((advance - debt) / Credits::CELLS) as usize;
                            let shift = (advance - debt) % Credits::CELLS;
                            let bits = shift * Credits::WIDTH;
                            let plain = (src.0 << bits) & Credits::MASK;
                            let carry = src.0 >> (Credits::BITS - bits);
                            for (step, value) in [(rows, plain), (rows + 1, carry)] {
                                if value == 0 {
                                    continue;
                                }
                                let j = if step == 0 { i } else { ray[step - 1] };
                                if terminal(j) {
                                    // Only row one can be an entrance. Until
                                    // it is first crossed, each partial beat
                                    // stays at this same pose and charge and
                                    // still admits that final one-beat drop.
                                    if dt > 1 || t + 1 < first {
                                        covered = false;
                                        continue;
                                    }
                                    // A rounded tie can make the first
                                    // projected route fail in replay.
                                    // Try the other bands at this same
                                    // cut; never settle a later cut.
                                    hit = true;
                                    let before = search.possible.len();
                                    let mut phases = value & Credits::ONE;
                                    while phases != 0 {
                                        let band = (phases.trailing_zeros() / Credits::WIDTH
                                            + Credits::CELLS
                                            - shift)
                                            % Credits::CELLS;
                                        self.trace_grid(
                                            search,
                                            (i, t, q, band),
                                            distance,
                                            mode == 1 && matches!(drift, GridDrift::Carry { .. }),
                                            |time, charge, pose| {
                                                slot(time, charge, pose)
                                                    .filter(|_| {
                                                        self.limit(pose, end - time) >= Some(charge)
                                                    })
                                                    .map_or(Credits::default(), |k| cells[k])
                                            },
                                        );
                                        if !uncertain || search.possible.len() != before {
                                            return Some(t + 1);
                                        }
                                        phases &= phases - 1;
                                    }
                                    continue;
                                }
                                covered = offer(cells, t + dt, q, j, value)
                                    && covered
                                    && self.limit(j, end - t - dt) >= Some(q);
                            }
                        }
                        if !more {
                            break;
                        }
                        if covered {
                            // A split can touch support early and lock
                            // on the next probe, even at sub-row speed.
                            // Keep every remaining uncut length whose
                            // deficit the incoming phase can pay.
                            let mut last = span.min((room / speed) as usize);
                            while last > dt {
                                let Some((total, _)) = distance(t, q, last, room) else {
                                    last -= 1;
                                    continue;
                                };
                                let deficit = room - total;
                                if deficit >= Credits::CELLS {
                                    break;
                                }
                                offer(
                                    cells,
                                    t + last,
                                    q,
                                    ray[ray.len() - 1],
                                    src.0 >> (deficit * Credits::WIDTH),
                                );
                                last -= 1;
                            }
                            break;
                        }
                    }
                }
            }
            if hit && mode == split {
                return Some(t + 1);
            }
        }
        Some(end + 1)
    }

    // Find a mandatory one-row exit. A supported arrival can also
    // be priced when it must use the actual distance without excess.
    fn metered_entrance(&self, search: &mut Search<'_>, first: usize, end: usize) -> Option<usize> {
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
                    {
                        return None;
                    }
                    if minimum_probe(g.gravity, charge) > 1. {
                        continue;
                    }
                }
                least = least.min(charge);
                gates.push(i);
            }
        }
        if gates.is_empty() {
            return None;
        }
        let stopped = minimum_probe(g.gravity, 63) >= SKIP_ONE;
        // Charge limits and the peak cover the complete slice. Only
        // the grid can cross a frame boundary without indexing a
        // longer segment: each uncut leg ends at or before the seam.
        let short = end.min(self.segments.len());
        // In .05 units, saturation supplies 33 of the 40 steps
        // needed for two rows. Check borderline rates in the grid
        // before falling back to the wider continuous bound.
        if (end > short || !stopped)
            && (g.gravity * 2.).round() >= 7.
            && let Some(cut) = self.grid_entrance(search, &gates, first, end)
        {
            return Some(cut);
        }
        if first > short {
            return None;
        }
        let end = short;
        if stopped {
            // On support an untouched wait cannot buy phase. Try
            // the cheaper climb first; use the pressure grid when
            // that price is unattainable or the root is airborne.
            let count = search.possible.len();
            let supported = graph.vertices[0].below.is_empty();
            let mut price = None;
            if supported {
                let cut = self.climb_price(&gates, first, end);
                if cut > end {
                    return Some(cut);
                }
                self.pair_flight(search, 0, cut, &Chamber::Metered { first_turn: 0 });
                if search.possible.len() != count {
                    return Some(cut);
                }
                price = Some(cut);
            }
            let cut = self
                .grid_entrance(search, &gates, price.unwrap_or(first), end)
                .or(price)
                .unwrap_or_else(|| self.climb_price(&gates, first, end));
            if cut <= end && price != Some(cut) && search.possible.len() == count {
                self.pair_flight(search, 0, cut, &Chamber::Metered { first_turn: 0 });
            }
            return Some(cut);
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
                self.pair_flight(
                    search,
                    0,
                    cut,
                    &Chamber::Metered {
                        first_turn: turn as usize,
                    },
                );
                return Some(cut);
            }
        }
        Some(end + 1)
    }

    // A high-stack search has already used Hold, has infinite soft
    // drop, and can hard-drop now. Without a new low or a kick reset,
    // price the smallest fraction at each pose and charge.
    pub(in super::super) fn coast_entry(&mut self, search: &mut Search<'_>, last_batch: bool) {
        let g = self.game;
        let graph = self.graph;
        let spare = g.lock_resets < super::MAX_LOCK_RESETS;
        let start = super::Body::read(g, true).phase();
        let full = minimum_probe(g.gravity, 63);
        let short = (2. - full) * f64::from(ROW);
        if graph.boundary && (spare || !self.boundary_filter || start < 0.5)
            || g.gravity >= 3.5
            || spare && self.peak >= 4.
            || self.levels[0].get(0) != Need::NEVER
            || minimum_probe(g.gravity, g.rotation_resets) < 1.
        {
            return;
        }
        // Only full charge could carry a raw double into a third row.
        // It cannot finish through a single airborne entrance if even
        // cell one skips that exit. Test every launch at its own height
        // since the absolute half-cell tie can go either way.
        let raw_third = graph.boundary && short <= 1.5001;
        if raw_third {
            let terminal = |i| self.levels[0].get(i) != Need::NEVER;
            let Some(mouths) = graph.mouths(|i| !terminal(i), terminal) else {
                return;
            };
            let origin = super::super::height_origin(g.game.active().piece) - 1.;
            if mouths.iter().any(|m| {
                let base = origin - f64::from(graph.vertices[m.from].pose.0.y);
                crate::realtime::free_fall_y(base + 0.000001, full) <= base + 2.
            }) {
                return;
            }
        }
        // The turn limits cover this window only. An unrestricted
        // projection needs the entire geometric basin of the goals.
        let shaft = spare
            .then(|| self.shaft_floor())
            .flatten()
            .filter(|&y| y >= g.lowest_y);
        let low = shaft.unwrap_or(g.lowest_y);
        let paths = std::cell::OnceCell::new();
        let useful =
            |i: usize| paths.get_or_init(|| graph.productive(g, &self.goal, None))[i] != usize::MAX;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let mut airborne = !graph.boundary;
        let mut odd = !graph.boundary;
        let mut unrestricted = true;
        let mut saturated = true;
        let mut exits = Vec::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            let ray = graph.below(v);
            if unrestricted
                && (v.pose.0.y < g.lowest_y && useful(i)
                    || !terminal(i)
                        && ray.last().is_some_and(|&j| {
                            self.goal[j] || spare && v.keeps_excess && terminal(j)
                        }))
            {
                if shaft.is_none() {
                    return;
                }
                unrestricted = false;
            }
            if terminal(i) || !airborne && !odd {
                continue;
            }
            let turns = v.min_charge.max(g.rotation_resets);
            let room = ray.len() as f64;
            for (n, &j) in ray.iter().enumerate() {
                if !terminal(j) {
                    continue;
                }
                if n != 0 || ray.len() == 1 {
                    airborne = false;
                }
                if odd && minimum_probe(g.gravity, turns) <= room {
                    odd = n % 2 == 0;
                    saturated &= turns == 63;
                    exits.push(((n as u32 + 1) * ROW, room, i));
                }
            }
        }
        let width = graph.len();
        let lanes = usize::from(64 - g.rotation_resets);
        let size = width * lanes;
        let deadline = (search.deadline - g.now()).ticks() / 5;
        let single = airborne || shaft.is_some();
        if unrestricted && airborne && saturated {
            // From cell one, even the slowest probe will eventually
            // cross both rows. Count only waits before that frame.
            let mut rate = g.gravity;
            let mut beat = 0;
            let mut frame = g.clock().stable_ticks() / 5;
            let mut loss = 0.;
            while beat < deadline && minimum_probe(rate, 63) < SKIP_ONE && loss < f64::from(ROW) {
                let n = frame.min(deadline - beat);
                loss += n as f64 * ((2. - minimum_probe(rate, 63)) * f64::from(ROW) + 0.5001);
                rate += crate::rules::GRAVITY_STEP;
                frame = 10;
                beat += n;
            }
            if loss < f64::from(ROW) {
                if super::pair::skips_air(g, start, short, beat) {
                    search.possible.clear();
                    return;
                }
                // From the last entrance into the chamber to its exit
                // two short rows must spend more than a row of phase.
                // Before full charge each turn buys at most two rows
                // of climb, and each paid beat uses at least one row.
                if let Some(exits) = graph.mouths(|i| !terminal(i), terminal)
                    && let Some(room) = graph.chamber(&exits, g.lowest_y, |i| !terminal(i))
                    && !room[0]
                    && let Some(entries) = graph.mouths(|i| !room[i] && !terminal(i), |i| room[i])
                    && let Some(floor) = graph
                        .vertices
                        .iter()
                        .zip(&room)
                        .filter_map(|(v, &inside)| inside.then_some(v.pose.0.y))
                        .min()
                    && entries.iter().all(|m| {
                        let v = &graph.vertices[m.from];
                        let q = v.min_charge.max(g.rotation_resets);
                        let height = v.pose.0.y - floor;
                        let paid = f64::from(height) + 2. * f64::from(62u8.saturating_sub(q));
                        loss + paid * f64::from(63 - q) * f64::from(TURN_STEP) < f64::from(ROW)
                    })
                {
                    search.possible.clear();
                    return;
                }
            }
        }
        let window = if shaft.is_some() {
            self.horizon as u64
        } else {
            deadline
        };
        // A rise can turn an unreachable short fall into a three-row
        // contact in the next window. Four rises still keep the speed
        // within the same row bounds (SwingEntry.forty_peak).
        let mut end = window.min(u64::from(ROW / TURN_STEP)) as usize;
        if unrestricted && odd && saturated && !airborne && !spare && window > end as u64 {
            end = window.min(2 * end as u64) as usize;
        }
        // With no new low, full charge lasts through the gate.
        let skip =
            u64::from(raw_third || single && super::pair::skips_air(g, start, short, end as u64))
                << 63;
        let (lo, hi) = graph.opening_cells(start, useful);
        let phase = lo.min(ROW - 1);
        let high_cell = hi.min(ROW - 1);
        if unrestricted && odd && exits.is_empty() {
            search.possible.clear();
            return;
        }
        if unrestricted
            && odd
            && saturated
            && last_batch
            && deadline > 20
            && phase == high_cell
            && graph.decline(search, &exits, phase, short, deadline, terminal)
        {
            return;
        }
        let raw = size * (end + 1);
        let mut prev = vec![0usize; raw + usize::from(graph.boundary) * width];
        let mut seen = vec![0u64; width];
        let mut seeds = Vec::new();
        let slams = graph.double_slams(g.rotation_resets, raw, &mut prev);
        if graph.boundary
            && search.possible.len() == 1
            && end as u64 == deadline
            && !self.charge_entry(end, phase, &slams, !raw_third)
        {
            search.possible.clear();
            return;
        }
        // If there is no budget for a second short row, every earlier
        // free fall spent two rows per beat. The very first one already
        // needed enough charge to do so from the opening fraction.
        // If that speed cannot shed the fraction by the gate, only
        // whole slams and blocked waits can precede the entrance.
        let direct = shaft.is_some() && {
            let loss = |turns| {
                end as f64 * ((2. - minimum_probe(g.gravity, turns)) * f64::from(ROW) + 0.5001)
            };
            let reach = (self.peak * 100_000. + 1.5001) as u32;
            let charge = 30 + (2 * ROW - high_cell - reach).div_ceil(TURN_STEP) as u8;
            loss(g.rotation_resets) <= f64::from(ROW + phase)
                && (charge > 63 || loss(charge) <= f64::from(phase))
        };
        let mut later = Vec::new();
        let mut queue = super::VecDeque::new();
        let mut quoted = end;
        let mut rise = false;
        let mut earliest = 1;
        // Before the first possible borrow, all intermediate openings
        // are still exact on the .05 grid, even below the two-row rate.
        if !saturated
            && airborne
            && shaft.is_some()
            && self.peak <= 3.5
            && phase / TURN_STEP == high_cell / TURN_STEP
        {
            let last = end.min(((phase % TURN_STEP) / (short + 0.0001).ceil() as u32) as usize);
            if last >= 2 {
                let gates: Vec<_> = exits.iter().map(|m| m.2).collect();
                let count = search.possible.len();
                if let Some(cut) = self.grid_entrance(search, &gates, 1, last) {
                    self.first_flight = self.first_flight.max(cut);
                    if search.possible.len() != count {
                        return;
                    }
                    earliest = cut;
                }
            }
        }
        let mut extra = 0;
        // due[t][k] is the signed launch interval at t needed to
        // enter at k. Keep k separate: a cheap approach to one cut
        // cannot pay the terminal step at a different cut.
        const BEATS: usize = (2 * ROW / TURN_STEP) as usize + 1;
        let mut due = [[Drift::NONE; BEATS]; BEATS];
        let mut feasible = [!saturated; BEATS];
        if odd {
            // If every entry takes an odd number of rows, a wait
            // must eventually cross the edge of a two-row stride.
            let mut last = g.clock();
            last.advance((end - 1) as u16);
            if last.gravity > 3.5 {
                extra = ((last.gravity * 100_000. + 0.0001).ceil() as u32 + super::MAX_BOOST + 1)
                    .saturating_sub(2 * ROW);
            }
            if saturated {
                earliest = end + 1;
            }
            // On support every idle beat precedes the first tap.
            // An airborne root can instead overrun later in the fall.
            let can_idle = spare && graph.vertices[0].below.is_empty();
            for t in (0..end).rev() {
                let mut c = g.clock();
                c.advance(t as u16);
                let span = (end - t).min(10 - (c.now.ticks() % 50 / 5) as usize);
                if spare && !can_idle {
                    due[t] = due[t + 1];
                }
                for dt in 1..=span {
                    let d = super::flight(c.now.ticks(), c.gravity, dt as u64)(63);
                    let raw = d * f64::from(ROW);
                    let lo = (raw + 0.4999) as i32;
                    let hi = (raw + 0.5001) as i32;
                    let nominal = dt as i32 * 2 * ROW as i32;
                    for &(n, room, _) in &exits {
                        if d > room {
                            continue;
                        }
                        let first = (n as i32 - hi).max(1);
                        let last = (n as i32 + ROW as i32 - 1 - lo).min(ROW as i32 - 1);
                        if first <= last {
                            let offset = if n as i32 > nominal { ROW as i32 } else { 0 };
                            due[t][t + dt].include(Drift {
                                lo: first - offset,
                                hi: last - offset,
                            });
                        }
                    }
                    let (before, after) = due.split_at_mut(t + dt);
                    let later = t + dt + 1..end + 1;
                    for (at, next) in before[t][later.clone()].iter_mut().zip(&after[0][later]) {
                        if next.lo > next.hi {
                            continue;
                        }
                        // The integer nudge supplies cell one. Its
                        // predecessor may sit on the grid line itself.
                        let nudge = i32::from(next.lo.rem_euclid(TURN_STEP as i32) == 1);
                        at.include(Drift {
                            lo: next.lo + nominal - hi - nudge,
                            hi: next.hi + nominal - lo,
                        });
                    }
                }
                if saturated && (can_idle || t == 0) {
                    for k in t + 1..=end {
                        let band = due[t][k];
                        if band.limit(phase, high_cell, k - t - 1) >= g.rotation_resets {
                            feasible[k] = true;
                            if k <= earliest {
                                earliest = k;
                                rise = band.lo < 0 || due[k - 1][k].lo < 0;
                            }
                        }
                    }
                }
            }
        }
        if earliest > end {
            self.first_flight = self.first_flight.max(earliest);
            if end as u64 == deadline {
                search.possible.clear();
            }
            return;
        }
        // A low phase can price a two-row jump without reaching its
        // second row. On a miss try the preferred phase at each speed,
        // then keep every distinct cell and every uncut duration.
        'pass: for pass in [CoastPass::Price, CoastPass::Trial, CoastPass::Complete] {
            if (earliest > 20 || !saturated && earliest > 1) && pass == CoastPass::Price {
                quoted = earliest;
                self.first_flight = self.first_flight.max(earliest);
                continue;
            }
            let complete = pass == CoastPass::Complete;
            let witness = pass != CoastPass::Price;
            if complete && graph.boundary {
                return;
            }
            let swing = witness && odd;
            let upper = rise && pass == CoastPass::Trial;
            let bound = if pass == CoastPass::Trial {
                quoted.max(earliest)
            } else {
                end
            };
            let mut clock = g.clock();
            let mut prefix = [0u32; BEATS];
            let mut residue = phase % TURN_STEP;
            // A first natural wait starts at the equivalent of ROW-1
            // or ROW+1. The same two residues cover an earlier slam,
            // which can spend the extra row immediately. With no reset
            // left, a blocked first wait cannot feed another entrance.
            let mut spread = if graph.boundary { 2 } else { high_cell - phase };
            let mut chain = Vec::new();
            let mut arrivals = Vec::new();
            later.clear();
            seeds.clear();
            seeds.extend_from_slice(&slams);
            seeds.push((
                if upper { high_cell } else { phase },
                g.rotation_resets,
                0usize,
                0usize,
            ));
            if witness {
                paths.get_or_init(|| graph.productive(g, &self.goal, None));
                arrivals.resize_with(end + 1, Vec::new);
                if complete && spread != 0 {
                    seeds.push((phase + spread, g.rotation_resets, 0, 0));
                }
            }
            for t in 0..bound {
                let base = size * t;
                let travel = clock.gravity * 100_000.;
                // A third row after a gravity rise needs a near-integer
                // launch. An airborne one-row gate excludes that speed.
                let high = (travel + 0.0001).ceil() as u32 + 1;
                let third = !single
                    && clock.gravity >= 3.5
                    && (spare || residue + spread + high + super::MAX_BOOST >= 2 * ROW + TURN_STEP);
                let rows = 2 + usize::from(third);
                // A wait rounds once. Price the cheapest partition of
                // each prefix; its difference over any legal interval
                // is bounded by the cost of that interval alone.
                let steady = (travel + 0.4999 / end.min(10) as f64) as u32;
                let natural = if !spare && !graph.boundary && !witness {
                    let length = (t + 1).min(1 + (clock.now.ticks() % 50 / 5) as usize);
                    prefix[t + 1] = (1..=length)
                        .map(|n| prefix[t + 1 - n] + (travel * n as f64 + 0.4999) as u32)
                        .min()
                        .unwrap();
                    prefix[t + 1] - prefix[t]
                } else {
                    steady
                };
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
                seeds.sort_unstable_by_key(|&(cell, turns, ..)| {
                    (if upper { ROW - cell } else { cell }) * 64 + u32::from(turns)
                });
                seen.fill(skip);
                let step = super::flight(clock.now.ticks(), clock.gravity, 1);
                let mut prior = None;
                let mut cap = 63;
                let span = (bound - t).min(10 - (clock.now.ticks() % 50 / 5) as usize);
                let span = if complete || upper {
                    span
                } else if !saturated
                    && earliest > 1
                    && witness
                    && (travel + 0.4999) as u32 != (travel + 0.5001) as u32
                {
                    // The pair resolves a half-cell tie with one rounding.
                    span.min(2)
                } else {
                    1
                };
                for (cell, turns, from, parent) in seeds.drain(..) {
                    if prior != Some(cell) {
                        if swing {
                            cap = 0;
                            for k in t + 1..=bound {
                                if feasible[k] {
                                    cap = cap.max(due[t][k].limit(cell, cell, k - t - 1));
                                    if cap == 63 {
                                        break;
                                    }
                                }
                            }
                        }
                        if complete {
                            let limit = if saturated { cap } else { cap.max(62) };
                            let limit = if spare {
                                limit.max(g.rotation_resets)
                            } else {
                                limit
                            };
                            seen.fill(skip | ((u64::MAX << limit) << 1));
                        }
                        prior = Some(cell);
                    }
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
                        let boost = u32::from(turns - 30) * TURN_STEP;
                        let stride = steady + boost;
                        // The next entrance must spend the entire cell as
                        // shortfall from two rows. Neither the charge nor
                        // gravity can fall on the approach.
                        let left = (end - t) as u32;
                        let free = spare && turns == g.rotation_resets && v.keeps_excess;
                        if turns > cap && !free && (saturated || turns == 63) {
                            continue;
                        }
                        if v.pose.0.y < low
                            || paths.get().is_some_and(|p| p[i] == usize::MAX)
                            || (single || swing && ROW - cell > left * extra)
                                && cell >= left * (2 * ROW).saturating_sub(stride)
                        {
                            continue;
                        }
                        // Only the complete pass has distinct arrivals
                        // in one time/charge/pose slot. Keep those parents
                        // separate until an entrance chooses the chain.
                        let pos = base + usize::from(turns - g.rotation_resets) * width + i;
                        let slot = if complete {
                            chain.push((pos, parent));
                            chain.len() - 1
                        } else {
                            prev[pos] = parent;
                            pos
                        };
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
                        if free {
                            let bottom = graph.below(v).last().copied().unwrap_or(i);
                            let next = if witness {
                                &mut arrivals[t + 1]
                            } else {
                                &mut later
                            };
                            next.push((cell, turns, bottom, slot));
                        }
                        if witness {
                            let base = super::super::height_origin(v.pose.0.piece)
                                - 1.
                                - f64::from(v.pose.0.y);
                            let y = base + f64::from(cell) / f64::from(ROW);
                            for dt in 1..=span {
                                let d = super::flight(clock.now.ticks(), clock.gravity, dt as u64)(
                                    turns,
                                );
                                if d > f64::from(v.controls.clearance) {
                                    break;
                                }
                                let raw = crate::realtime::free_fall_y(y, d);
                                let moved = ((raw - base) * f64::from(ROW)).round() as u32;
                                let j = graph.below(v)[(moved / ROW) as usize - 1];
                                arrivals[t + dt].push((moved % ROW, turns, j, slot));
                            }
                            continue;
                        }
                        // Interpolate the actual microcell displacement
                        // over an uncut wait. A virtual cut can have zero
                        // phase even though real cuts nudge off integers.
                        let exact = || {
                            let base = super::super::height_origin(v.pose.0.piece)
                                - 1.
                                - f64::from(v.pose.0.y);
                            crate::realtime::free_fall_y(
                                base + f64::from(cell) / f64::from(ROW),
                                step(turns),
                            ) - base
                        };
                        let mut sum = cell + natural + boost;
                        if opening_tie && !v.below.is_empty() {
                            // The opening beat starts a real wait. If more
                            // than a quarter cell per beat was rounded away,
                            // every longer wait also gains at least one cell.
                            sum += u32::from(exact() * f64::from(ROW) > f64::from(sum) + 0.5);
                        }
                        for (n, &j) in graph.below(v).iter().take(rows).enumerate() {
                            let delta = (n as u32 + 1) * ROW;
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
                if witness {
                    let next = &mut arrivals[t + 1];
                    if let Some(&(_, turns, j, mut p)) =
                        next.iter().find(|v| self.levels[0].get(v.2) != Need::NEVER)
                    {
                        let mut idx =
                            base + size + usize::from(turns - g.rotation_resets) * width + j;
                        hit = Some(idx);
                        if complete {
                            while idx != 0 {
                                let (slot, parent) = chain[p];
                                prev[idx] = slot;
                                p = parent;
                                idx = slot;
                            }
                        } else {
                            prev[idx] = p;
                        }
                    }
                    std::mem::swap(&mut later, next);
                }
                if let Some(pos) = hit {
                    if !witness || complete || earliest == t + 1 {
                        self.first_flight = self.first_flight.max(t + 1);
                    }
                    let targets = search.possible.len();
                    let time = |index: usize| {
                        // Raw parents occupy one last layer, at beat zero.
                        let beat = index / lanes;
                        let beat = if beat > end { 0 } else { beat };
                        super::Time::from_ticks(g.now().ticks() + beat as u64 * 5)
                    };
                    self.play_flight(search, &prev, pos, 0, time, None);
                    if !complete && search.possible.len() == targets {
                        quoted = t + 1;
                        continue 'pass;
                    }
                    return;
                }
                std::mem::swap(&mut seeds, &mut later);
                clock.advance(1);
            }
            if witness && !complete {
                continue;
            }
            self.first_flight = self.first_flight.max(end + 1);
            if end as u64 == deadline {
                search.possible.clear();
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
        last_batch: bool,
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
            self.coast_entry(search, last_batch);
            if search.possible.len() != targets {
                return true;
            }
        }
        if !root.regular() {
            return false;
        }
        // The third cut can open an entire chamber. Price only this
        // short window, never later arrivals.
        let last = end.min((ROW / TURN_STEP) as usize);
        if (3..=last).contains(&first)
            && let Some(cut) = self.metered_entrance(search, first, last)
        {
            self.first_flight = self.first_flight.max(cut);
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
                    self.pair_flight(search, cut - 2, 2, &Chamber::Record { hold_first: false });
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
