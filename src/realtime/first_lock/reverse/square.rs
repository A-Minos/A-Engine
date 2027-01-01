//! An O cannot climb or kick. Keep both ends of the height range at a
//! horizontal aperture: a faster approach can pass right through it.
use super::super::{Action, InputKey, Link, Node, Pending, Rows, Search, height_origin, immediate};
use super::{Body, Edge, Graph, MAX_LOCK_RESETS, RealtimeGame, Time, VecDeque};
use crate::realtime::free_fall_y;

// Two independent distinctions: before/after a free wait, and
// unrestricted/able to survive an overshoot on the original low.
const UNCAPPED: usize = 1;
const MOVED: usize = 2;

// Absolute falling heights increase downwards. Each extremum is
// independent: the minimum boost need not attain the minimum height.
#[derive(Clone, Copy)]
struct Band {
    lo: f64,
    hi: f64,
    boost: u8,
    shifts: u8,
    // A tap needed to cool a landing may have been a turn or a shift.
    taps: u8,
}

impl Band {
    const EMPTY: Self = Self {
        lo: f64::INFINITY,
        hi: f64::NEG_INFINITY,
        boost: u8::MAX,
        shifts: u8::MAX,
        taps: u8::MAX,
    };

    fn merge(&mut self, other: Self) -> bool {
        if other.lo >= self.lo
            && other.hi <= self.hi
            && other.boost >= self.boost
            && other.shifts >= self.shifts
            && other.taps >= self.taps
        {
            return false;
        }
        self.lo = self.lo.min(other.lo);
        self.hi = self.hi.max(other.hi);
        self.boost = self.boost.min(other.boost);
        self.shifts = self.shifts.min(other.shifts);
        self.taps = self.taps.min(other.taps);
        true
    }

    fn fall(self, lo: f64, hi: f64) -> Self {
        Self {
            lo: free_fall_y(self.lo, lo),
            hi: free_fall_y(self.hi, hi),
            ..self
        }
    }

    // Bounds on the number of whole probes to support, and on the
    // resulting height. Only the raw first probe can skip a row. If
    // the endpoints disagree, allow every regular phase on support.
    fn landing(self, row: f64, room: f64) -> (f64, f64, Self) {
        if room == 0. {
            return (0., 0., self);
        }
        let skip = |y: f64| y > row - 0.000001 && free_fall_y(y, 1.).ceil() > row + 1.;
        let min = room - f64::from(skip(self.hi));
        let max = room - f64::from(skip(self.lo));
        let bottom = if min == max && min != 0. {
            self.fall(min, max)
        } else {
            Self {
                lo: row + room - 1. + 0.000001,
                hi: row + room - 0.000001,
                ..self
            }
        };
        (min, max, bottom)
    }
}

impl Graph {
    pub(in super::super) fn price_square(
        &self,
        s: &mut Search<'_>,
        root: Node,
        pending: &mut Pending,
    ) {
        // An immobile restored O can spin. Every other reachable O
        // has the side or row it entered from free.
        if self.vertices[0].controls.turns[0].is_some_and(|r| r.spin != super::Spin::None) {
            return;
        }
        let b = root.body;
        let g = s.initial;
        let deadline = (s.deadline - g.now).ticks() / 5;
        // At a row per beat or faster, cover two full frames even
        // when the first wait ends at the next frame boundary.
        let window = if g.gravity >= 10. { 20 } else { 10 };
        let end = deadline.min(window) as usize;
        let mut prices = pending
            .values()
            .flatten()
            .filter(|k| k.0 == b.held)
            .map(|&key| (key, 0u16))
            .collect::<Rows<_, _>>();
        let goals = self
            .vertices
            .iter()
            .map(|v| prices.contains_key(&v.target))
            .collect::<Vec<_>>();
        let slam = g.clock().first_slam(end as u16, g.handling);
        let limits = self.turn_limits(g, &goals, slam.is_some(), end, None, None);
        // With free horizontal taps, any airborne O can fall in an
        // adjacent shaft at least as deep and shift back on arrival.
        // Break ties to the left; every chain ends at a local maximum.
        let mut clock = g.clock();
        clock.advance(end as u16);
        let shared = self
            .vertices
            .iter()
            .map(|v| {
                let [left, right] = v.controls.sides;
                let bottom = v.pose.0.y - v.controls.clearance as i8;
                clock.gravity < 20.
                    && v.controls.clearance >= 2
                    && (left.is_some_and(|y| y <= bottom) || right.is_some_and(|y| y < bottom))
            })
            .collect::<Vec<_>>();
        let (first, live) = self.square_bounds(g, b, end, &limits, &goals, &shared);
        // A slam opening only after the last live departure cannot
        // relax the speed limit on an earlier approach.
        let instant = slam.is_some_and(|at| (at - g.now).ticks() <= 5 * live as u64);
        for (i, v) in self.vertices.iter().enumerate() {
            if goals[i] && v.below.is_empty() {
                let mut at = first[i];
                // A nearby landing may take the full burst, while the
                // next aperture needs a slower approach on the same ray.
                if prices.len() > 1 && at <= end {
                    let only = self
                        .vertices
                        .iter()
                        .map(|u| u.target == v.target)
                        .collect::<Vec<_>>();
                    let narrow = self.turn_limits(g, &only, instant, end, None, None);
                    if narrow.last().unwrap()[0] < limits.last().unwrap()[0] {
                        at = self.square_bounds(g, b, end, &narrow, &only, &shared).0[i];
                    }
                }
                prices.insert(v.target, at as u16);
            }
        }

        // A held O starts cold and sets a record on every descent.
        // Before hard drop opens it must reach support and then wait
        // again to lock. Grant a fresh Hold at every cut in that window.
        if b.safe > 1
            && g.gravity < 20.
            && let Some(pose) = s.swap.filter(|p| p.piece == crate::Piece::O)
            && pending
                .range(..u16::from(b.safe))
                .any(|(_, keys)| keys.iter().any(|k| k.0))
        {
            b.load(&mut s.scratch, g.now, false);
            s.scratch.gravity = g.gravity;
            s.scratch.game.active = pose;
            s.scratch.reset_piece_timing();
            let held = Body::read(&s.scratch, true);
            let before = end.min(usize::from(b.safe - 1));
            let replacement = self.vertices.iter().map(|v| v.pose.2).collect::<Vec<_>>();
            let all = [vec![Some(63); self.len()]];
            let (first, _) =
                self.square_bounds(&s.scratch, held, before, &all, &replacement, &shared);
            for (i, v) in self.vertices.iter().enumerate() {
                if v.pose.2 && v.below.is_empty() && v.pose.1 == super::Spin::None {
                    prices.insert(v.target, first[i] as u16);
                }
            }
        }
        // Blocked raw locks above support retain their original
        // prices. Keep exits beyond the finite window unless a
        // permanent travel or slam constraint rules them out.
        let raw = std::mem::take(&mut s.possible);
        let mut last = 0;
        let earlier = |s: &Search<'_>, key: &super::Target, at: u16| {
            s.locks
                .get(key)
                .is_none_or(|l| (l.at - g.now).ticks() > u64::from(at) * 5)
        };
        for (due, keys) in std::mem::take(pending) {
            for key in keys {
                let price = prices.get(&key).copied().unwrap_or(0);
                let at = due.max(price);
                if price != u16::MAX && u64::from(at) <= deadline && earlier(s, &key, at) {
                    pending.entry(at).or_default().push(key);
                    if key.0 == b.held && price > 0 && usize::from(at) <= end {
                        s.possible.insert(key);
                        last = last.max(usize::from(at));
                    }
                }
            }
        }
        if last != 0 {
            self.witness(s, root, last, &limits, &shared);
            s.links.truncate(1);
            s.scratch.gravity = g.gravity;
            pending.retain(|&at, keys| {
                keys.retain(|key| earlier(s, key, at));
                !keys.is_empty()
            });
        }
        s.possible = raw;
    }

    // Minimum number of full strides that must already have been paid
    // on arrival at each pose. Only airborne arrivals have a minimum
    // fall: support can absorb excess. At natural 20G a shift must
    // slam unless the first probe stalls.
    fn square_debt(
        &self,
        goals: &[bool],
        low: i8,
        minimum: f64,
        full: usize,
        mandatory: bool,
    ) -> Vec<usize> {
        let stride = minimum.ceil() as usize;
        let mut debt = vec![usize::MAX; self.len()];
        let mut queue = goals
            .iter()
            .enumerate()
            .filter_map(|(i, &goal)| goal.then_some(i))
            .collect::<Vec<_>>();
        for &i in &queue {
            debt[i] = 0;
        }
        while let Some(i) = queue.pop() {
            let v = &self.vertices[i];
            let need = debt[i];
            let mut offer = |j: usize, before| {
                if before < debt[j] {
                    debt[j] = before;
                    queue.push(j);
                }
            };
            for &(j, edge) in self.incoming(v) {
                if !mandatory || matches!(edge, Edge::Slam) || v.controls.clearance == 1 {
                    offer(usize::from(j), need);
                }
            }
            // O has one predecessor per row. Start each fall at the
            // open lower endpoint to include every possible phase.
            let origin = height_origin(v.pose.0.piece);
            let row = origin - f64::from(v.pose.0.y);
            let mut from = v;
            while let Some(j) = from.above().next() {
                from = &self.vertices[j];
                let lo = origin - f64::from(from.pose.0.y) - 1.;
                if from.pose.0.y < low {
                    offer(j, 0);
                    continue;
                }
                if !v.below.is_empty() && free_fall_y(lo, minimum) > row {
                    continue;
                }
                if full == 0 {
                    offer(j, 0);
                    continue;
                }
                // The first `full` phase-consuming beats cost at least
                // `stride` rows each, even inside a longer wait. To
                // enter a shorter gap in the air we must already have
                // paid all of them. Slams and blocked probes spend none.
                let gap = from.pose.0.y.abs_diff(v.pose.0.y) as usize;
                let before = if gap < stride && !v.below.is_empty() {
                    full
                } else {
                    need.saturating_sub(gap / stride)
                };
                offer(j, before);
            }
        }
        debt
    }

    fn square_bounds(
        &self,
        g: &RealtimeGame,
        b: Body,
        end: usize,
        limits: &[Vec<Option<u8>>],
        goals: &[bool],
        shared: &[bool],
    ) -> (Vec<usize>, usize) {
        let mut live = end;
        let targets = self
            .vertices
            .iter()
            .enumerate()
            .filter_map(|(i, v)| (goals[i] && v.below.is_empty()).then_some(i))
            .collect::<Vec<_>>();
        // A probe just short of a whole row may still round across it.
        // Until a new low, the O cannot shed this speed. Exclude the
        // top charge where even the lowest phase misses every aperture.
        let entry = self.index_of(b).unwrap();
        let ceiling = limits.last().unwrap()[entry].unwrap_or(0);
        let probe = super::minimum_probe(g.gravity, ceiling);
        let fast = (ceiling > 30 && probe.ceil() - probe < 0.000001)
            .then(|| self.square_debt(goals, b.low, probe, 0, false));
        let start = (g.now.ticks() % 50 / 5) as usize;
        let initial = Band {
            lo: g.falling_y,
            hi: g.falling_y,
            boost: b.turns.saturating_sub(30),
            shifts: 0,
            taps: 0,
        };
        // Slams and soft drops that exhaust the entire column preserve
        // phase after the first whole probe. Until a record is set,
        // natural speed cannot decrease.
        // To cross fewer than `stride` rows per beat, this and every
        // earlier natural flight must be below that rate. Their total
        // shortfall, including rounding, must consume the initial phase.
        let minimum = super::minimum_probe(g.gravity, b.turns);
        let stride = minimum.ceil();
        let full_soft = g.fall_rates(g.gravity, 0.1)[1] - 0.000004 > 40. - initial.lo;
        // The first whole probe puts every later step on the microcell
        // grid. Round each legal duration before dividing by its length:
        // 2.85 rows per beat spends exactly 150000 cells, even at a tie.
        let loss = |rate: f64| {
            let per_beat = (1..=10)
                .map(|n| (rate * f64::from(n * super::ROW) + 0.4999) as u32 / n)
                .min()
                .unwrap();
            (stride as u32 * super::ROW).saturating_sub(per_beat)
        };
        let full = |phase: f64, loss: u32| {
            let cells = (phase * f64::from(super::ROW)).round() as u32;
            // With no loss the bound lasts for the entire board.
            cells.checked_div(loss).unwrap_or(40) as usize
        };
        let full_until = if minimum >= 1. && full_soft {
            full(free_fall_y(initial.lo, 1.).fract(), loss(minimum))
        } else {
            0
        };
        let debt =
            (full_until > 0).then(|| self.square_debt(goals, b.low, minimum, full_until, false));
        if debt.as_ref().is_some_and(|d| d[entry] != 0) {
            return (vec![usize::from(u16::MAX); self.len()], 0);
        }
        let origin = height_origin(b.pose.piece);
        let start_row = origin - f64::from(b.pose.y);
        let mut gravity = g.gravity;
        let mut clock = g.clock();
        clock.advance(end as u16);
        let peak = clock.gravity;
        // An airborne arrival after a moving wait has spent between
        // one and t natural beats. Charge adds only multiples of .05.
        // Even a fresh record preserves this residue on an O.
        let mut air = [1.; 21];
        if full_soft {
            let mut upper = 0.0f64;
            for (t, cap) in air.iter_mut().enumerate().take(end + 1).skip(1) {
                let lo = initial.lo + t as f64 * (g.gravity * 0.1 - 0.000004);
                let hi = initial.hi + t as f64 * (peak * 0.1 + 0.000004);
                if (lo * 20.).floor() != (hi * 20.).floor() {
                    break;
                }
                upper = upper.max(0.95 + (hi * 20.).fract() * 0.05);
                *cap = upper;
            }
        }
        let coast = g.fall_rates(peak, 0.1)[1] + f64::from(initial.boost) * 0.05 + 0.000004;
        let clearance = f64::from(self.vertices[entry].controls.clearance);
        let support = self
            .below(&self.vertices[entry])
            .last()
            .copied()
            .unwrap_or(entry);
        // At 14 resets a tap can carry delay from an unsteered
        // contact. Only a stalled first probe can accrue it above
        // the original support, and only with one row of room.
        let on_path = clearance == 1. || limits.last().unwrap()[support].is_some();
        let mut delay = [g.locking; 21];
        if b.resets + 1 == MAX_LOCK_RESETS && on_path {
            for t in 0..end {
                let sub = (start + t) % 10;
                for dt in 1..=(end - t).min(10 - sub) {
                    let span = (sub + dt) as f64 / 10. - sub as f64 / 10.;
                    delay[t + dt] = delay[t + dt].max(delay[t] + span);
                }
            }
        }
        // The first tap after setting a record clears the inherited
        // timer. A hot descent must stay in the same shaft from there.
        let mut straight = vec![false; self.len()];
        for (i, v) in self.vertices.iter().enumerate() {
            if v.pose.0.y >= b.low.min(b.pose.y) {
                straight[self.below(v).last().copied().unwrap_or(i)] = true;
            }
        }
        // Do not fill the gap between the original fraction (even
        // after a slam or blocked wait) and the first moving waits.
        let mut levels = vec![vec![[Band::EMPTY; 4]; self.len()]; end + 1];
        let imminent = super::expiring(b.resets, g.locking);
        // If the original support cannot feed a goal, an uncapped
        // overshoot needs at least one shift before contact. Reserve
        // that reset even for a boost acquired earlier in the shaft.
        let reserve = u8::from(!on_path);
        let mut first = vec![end + 1; self.len()];
        let mut queue = VecDeque::with_capacity(self.len());
        for t in 0..=end {
            let sub = (start + t) % 10;
            if t != 0 && sub == 0 {
                let frame = g.now.logic_frame_floor() + (start + t) as u64 / 10;
                crate::rules::finish_gravity_frame(&mut gravity, frame);
            }
            let instant = g.handling.instant(gravity, true);
            let caps = &limits[(end - t).min(limits.len() - 1)];
            let (current, rest) = levels[t..].split_first_mut().unwrap();
            // Only the replacement branch can enter on a later cut.
            if t == 0 || entry != 0 {
                current[entry][0].merge(initial);
                if b.resets + reserve < MAX_LOCK_RESETS && !imminent && b.low <= b.pose.y {
                    current[entry][UNCAPPED].merge(initial);
                }
                if entry != 0 && instant {
                    current[support][0].merge(initial.fall(clearance, clearance));
                }
            }
            queue.extend(current.iter().enumerate().filter_map(|(i, r)| {
                (r[0].lo <= r[0].hi || r[MOVED].lo <= r[MOVED].hi).then_some(i)
            }));
            // No wait straddles a frame boundary. If every earlier
            // departure used the fixed point of the speed limits, these
            // arrivals cover even routes finishing beyond the window.
            if sub == 0 && instant && limits.len() <= end - t + 1 {
                // After a raise, a later flight can consume less phase.
                // Reuse the same shafts, crediting only strides already
                // paid by the lowest possible phase at this cut.
                let ended = queue.is_empty()
                    || gravity >= 20. && {
                        let debt = self.square_debt(goals, b.low, 0., 0, true);
                        queue.iter().all(|&i| debt[i] != 0)
                    }
                    || t != 0
                        && debt.as_ref().is_some_and(|d| {
                            let loss = loss(super::minimum_probe(gravity, b.turns));
                            queue.iter().all(|&i| {
                                let y = self.vertices[i].pose.0.y;
                                if y == b.pose.y || y < b.low {
                                    return false;
                                }
                                let lo = current[i][0].lo.min(current[i][MOVED].lo);
                                let left = full(lo - (origin - f64::from(y) - 1.), loss);
                                d[i] > full_until.saturating_sub(left)
                            })
                        });
                if ended {
                    live = t.saturating_sub(1);
                    for &i in &targets {
                        if first[i] > t {
                            first[i] = usize::from(u16::MAX);
                        }
                    }
                    break;
                }
            }
            while let Some(i) = queue.pop_front() {
                let v = &self.vertices[i];
                for &(j, edge) in self.exits(v) {
                    let j = usize::from(j);
                    let d = match edge {
                        Edge::Shift
                            if gravity < 20.
                                || self.boundary
                                    && v.pose.0.y == b.pose.y
                                    && self.vertices[j].controls.clearance == 1 =>
                        {
                            0.
                        }
                        Edge::Slam if instant => f64::from(v.pose.0.y - self.vertices[j].pose.0.y),
                        _ => continue,
                    };
                    let mut changed = false;
                    for (lane, mut band) in current[i].into_iter().enumerate() {
                        if band.lo > band.hi {
                            continue;
                        }
                        if lane & UNCAPPED != 0 {
                            if self.vertices[j].pose.0.y < b.low {
                                continue;
                            }
                            band.shifts += 1;
                            band.taps += 1;
                            if b.resets + band.taps >= MAX_LOCK_RESETS {
                                continue;
                            }
                        }
                        if d > 0. {
                            let (_, steps, landed) =
                                band.landing(origin - f64::from(v.pose.0.y), d);
                            if steps == 0. {
                                continue;
                            }
                            band = landed;
                        }
                        changed |= current[j][lane].merge(band);
                    }
                    if changed {
                        queue.push_back(j);
                    }
                }
            }
            for (i, lanes) in current.iter().enumerate() {
                if lanes[0].lo > lanes[0].hi && lanes[MOVED].lo > lanes[MOVED].hi {
                    continue;
                }
                let Some(cap) = caps[i] else {
                    continue;
                };
                let cap = if fast.as_ref().is_some_and(|debt| debt[i] != 0) {
                    cap.min(ceiling - 1)
                } else {
                    cap
                };
                let v = &self.vertices[i];
                let ray = self.below(v);
                let bottom = ray.last().copied().unwrap_or(i);
                let p = v.pose.0;
                let row = origin - f64::from(p.y);
                let room = ray.len() as f64;
                // A departure below the original support needs a
                // moving wait after that contact, unless a slam opens.
                let descent = f64::from(b.pose.y - p.y) - clearance;
                let travel = if instant || descent <= 0. {
                    0
                } else if clearance > 1. && descent + 1.000003 < g.fall_rates(g.gravity, 0.1)[1] {
                    // Soft drop would overshoot and lock on the old
                    // record. After a new record the next tap cools it.
                    (descent / (peak * 0.1 + 1.65).ceil()).ceil() as usize
                } else {
                    1
                };
                let prior = t.saturating_sub(travel);
                let age = if (descent >= 0. || clearance == 1.)
                    && coast * prior as f64 + 1. >= clearance
                {
                    delay[prior]
                } else {
                    g.locking
                };
                for (lane, &band) in lanes.iter().enumerate() {
                    if band.lo > band.hi {
                        continue;
                    }
                    let (min, max, landed) = band.landing(row, room);
                    let blocked = room != 0. && max == 0.;
                    if !blocked && t >= usize::from(b.safe) {
                        first[bottom] = first[bottom].min(t);
                    }
                    // Until the first record every successful shift and
                    // turn spends a reset; only turns can add speed.
                    let uncapped = lane & UNCAPPED != 0;
                    let turns = if !uncapped {
                        cap
                    } else {
                        (b.turns + MAX_LOCK_RESETS - 1 - b.resets - band.shifts.max(reserve))
                            .min(cap)
                    };
                    let fresh = self.vertices[bottom].pose.0.y < b.low;
                    let retained = if p.y >= b.low { band.boost } else { 0 };
                    let upper = turns.saturating_sub(30);
                    // The uncapped lane pays for every shift. Keep it
                    // local, as well as overshoots that reset on landing.
                    let free = shared[i] && !uncapped && min == max;
                    if retained > upper || free && !fresh && (!goals[i] || first[bottom] <= t) {
                        continue;
                    }
                    for (k, next) in rest.iter_mut().take(10 - sub).enumerate() {
                        let at = t + k + 1;
                        let span = (sub + k + 1) as f64 / 10. - sub as f64 / 10.;
                        let [base, soft] = g.fall_rates(gravity, span);
                        let boost = 0.5 * span * f64::from(upper);
                        let retained = 0.5 * span * f64::from(retained);
                        let hot = straight[bottom]
                            && age + span > crate::realtime::LOCK_DELAY_FRAMES
                            && (b.resets + 1 >= MAX_LOCK_RESETS
                                || bottom == support && coast * at as f64 + 1. >= clearance);
                        // Below both the starting row and the old record,
                        // O must already have reset its charge. Any tap to
                        // build it again would clear the inherited delay.
                        let reach = if p.y < b.low.min(b.pose.y) {
                            soft
                        } else {
                            soft + boost
                        };
                        if room == 0. || !blocked && reach > min && (!fresh || hot) {
                            first[bottom] = first[bottom].min(at);
                        }
                        // An opening two-row probe can fail with one
                        // clear row. A smaller partial step can still land.
                        if room == 1. && min == 0. {
                            next[i][lane].merge(band);
                        }
                        for d in [base, soft] {
                            if blocked && free_fall_y(band.lo, d + retained).ceil() > row + 1. {
                                break;
                            }
                            if !blocked && d + retained > max {
                                // Surviving excess on the old low needs
                                // a prior cooling tap if this span alone
                                // would exhaust the inherited timer.
                                let mut landed = landed;
                                if !fresh && g.locking + span > crate::realtime::LOCK_DELAY_FRAMES {
                                    landed.taps = landed.taps.max(1);
                                    if b.resets + landed.taps >= MAX_LOCK_RESETS {
                                        break;
                                    }
                                }
                                // An expiring timer survives the very
                                // descent that resets the two counters.
                                let reset = p.y < b.low && (p.y < b.pose.y || lane & MOVED != 0);
                                if fresh && (!imminent || reset) || uncapped {
                                    next[bottom][lane & MOVED].merge(landed);
                                    if !fresh && uncapped {
                                        next[bottom][lane].merge(landed);
                                    }
                                }
                                break;
                            }
                            if free {
                                continue;
                            }
                            let fall = band.fall(
                                (d + retained).min(min),
                                (d + boost).min(if blocked { 1. } else { max }),
                            );
                            let mut from = (fall.lo.ceil() - row) as usize;
                            if at <= full_until && p.y >= b.low {
                                from = from.max(((k + 1) * stride as usize).min(ray.len()));
                            }
                            let to = (fall.hi.ceil() - row) as usize;
                            for depth in from..=to.min(ray.len()) {
                                let j = if depth == 0 { i } else { ray[depth - 1] };
                                let y = row + depth as f64;
                                let raw = y == start_row;
                                // Charges are discrete. Even the smallest
                                // boost that can enter this row from the
                                // leading edge may skip its first cells.
                                let charge =
                                    ((y - 1. - band.hi - d - 0.000004) / (0.5 * span)).ceil() as u8;
                                let travel = (d + f64::from(charge) * (0.5 * span)).min(min);
                                let lower = fall.lo.max(band.lo + travel - 0.000004);
                                let upper = if depth < ray.len() {
                                    fall.hi.min(y - 1. + air[at])
                                } else {
                                    fall.hi
                                };
                                // Successful steps are on the microcell
                                // grid. Only the first and final steps
                                // can round or nudge (under 4 microcells).
                                let part = Band {
                                    lo: lower.max(if raw {
                                        initial.lo.min(y - 1. + 0.000001)
                                    } else {
                                        y - 1. + 0.000001
                                    }),
                                    hi: upper.min(if raw {
                                        initial.hi.max(y - 0.000001)
                                    } else {
                                        y - 0.000001
                                    }),
                                    boost: band.boost.max(charge),
                                    shifts: band.shifts,
                                    taps: band.taps,
                                };
                                if part.lo > part.hi {
                                    continue;
                                }
                                next[j][MOVED].merge(part);
                                if uncapped && self.vertices[j].pose.0.y >= b.low {
                                    next[j][MOVED | UNCAPPED].merge(part);
                                }
                            }
                        }
                    }
                }
            }
            if targets.iter().all(|&i| first[i] <= t + 1) {
                break;
            }
        }
        (first, live)
    }

    // Probe the edges of the reachable height bands with real inputs.
    // The slowest and furthest representatives are witnesses only;
    // every missed or late exit keeps its exact fallback.
    fn witness(
        &self,
        s: &mut Search<'_>,
        root: Node,
        end: usize,
        limits: &[Vec<Option<u8>>],
        shared: &[bool],
    ) {
        // With a compulsory whole step and retained boost, the next
        // aperture can require a slower entry in the second half-row.
        let split = root.body.pose.y > root.body.low
            && super::minimum_probe(s.initial.gravity, root.body.turns) >= 1.;
        let mut levels = (0..=end)
            .map(|t| Beam::new(self.len(), split, end - t))
            .collect::<Vec<_>>();
        levels[0].queue.push(root);
        let mut now = s.initial.now;
        for t in 0..=end {
            let (front, later) = levels[t..].split_first_mut().unwrap();
            if t > 0 && now.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut s.scratch.gravity, now.logic_frame_floor());
            }
            let mut head = 0;
            while head < front.queue.len() {
                let node = front.queue[head];
                head += 1;
                if s.possible.is_empty() {
                    return;
                }
                let b = node.body;
                let i = self.index_of(b).unwrap();
                if limits[(end - t).min(limits.len() - 1)][i].is_none_or(|cap| b.turns > cap) {
                    continue;
                }
                let (min, coast, hi) = front.seen[i];
                if t > 0 && b.turns > min[front.lane(b)] && Beam::coast(b) > coast && b.y < hi {
                    continue;
                }
                let controls = self.controls(b);
                // Opening drops have already been emitted, possibly
                // directly into the caller's table.
                if t != 0 && b.safe == 0 {
                    s.drop(now, node, controls.map(|c| c.clearance));
                }
                immediate(&mut s.scratch, now, b, None, controls, |body, action| {
                    if body.pose.x != b.pose.x {
                        front.offer(self, &mut s.links, body, Link::new(node.link, now, action));
                    }
                });
                let sub = (now.ticks() % 50 / 5) as usize;
                let full = (63 - b.turns).max(MAX_LOCK_RESETS - b.resets);
                for (k, next) in later.iter_mut().take(10 - sub).enumerate() {
                    if k > 0
                        && (end >= usize::from(root.body.safe) || t + k + 1 >= end || b.turns >= 63)
                    {
                        break;
                    }
                    let span = (sub + k + 1) as f64 / 10. - sub as f64 / 10.;
                    let at = Time::from_ticks(now.ticks() + (k as u64 + 1) * 5);
                    for (soft, base) in [false, true]
                        .into_iter()
                        .zip(s.initial.fall_rates(s.scratch.gravity, span))
                    {
                        if shared[i]
                            && base + 16.5 * span
                                <= f64::from(self.vertices[i].controls.clearance - 1)
                        {
                            continue;
                        }
                        // A whole first probe may nudge a restored
                        // height across the boundary before the charge.
                        let raw = f64::from_bits(b.y);
                        let phase = if base >= 1. && !b.regular() {
                            free_fall_y(raw, 1.).fract()
                        } else {
                            raw.fract()
                        } + base;
                        let mut charges = smallvec::SmallVec::<[u8; 12]>::new();
                        let cool = b.resets + 1 < MAX_LOCK_RESETS
                            && f64::from_bits(b.locking) + span
                                > crate::realtime::LOCK_DELAY_FRAMES;
                        if k == 0 {
                            // Spend the largest charge just short of each
                            // whole row, as well as both extreme speeds.
                            let limit = 30 + ((1. - phase.fract() - 0.000002) * 20.) as u8;
                            charges.push(0);
                            // A single tap after a record can release
                            // the old delay before the next overshoot.
                            if cool {
                                charges.push(1);
                            }
                            if b.pose.y > b.low && base <= 40. - raw {
                                // A fast approach may need to lose one charge
                                // step of phase per beat. Set up that fraction
                                // now, then coast just below a whole-row speed.
                                if split && !soft && s.scratch.gravity < 20. {
                                    let whole = (base + 1.65).floor();
                                    let boost = ((whole - base) * 20.).round() as u8 - 1;
                                    let coast = base + 0.05 * f64::from(boost);
                                    let finish = phase + coast * (end - t - 1) as f64;
                                    let mut setup = 30 + ((1. - finish.fract()) * 20.) as u8;
                                    if setup <= b.turns {
                                        setup += 20;
                                    }
                                    // The last cut can also require a
                                    // full-speed approach just short of
                                    // a crossing.
                                    let fast = phase + (base + 1.65) * (end - t - 1) as f64;
                                    let mut sprint =
                                        30 + ((1. - fast.fract() - 0.000002) * 20.) as u8;
                                    if sprint <= b.turns {
                                        sprint += 20;
                                    }
                                    for speed in [sprint, setup, 30 + boost] {
                                        if speed > b.turns && speed < 63 {
                                            charges.push(speed - b.turns);
                                        }
                                    }
                                }
                                // Or split the gap across two waits,
                                // optionally carrying one more row per beat.
                                let half = 30 + ((1. - phase.fract()) * 10.).ceil() as u8;
                                if split && half > b.turns {
                                    charges.push(half - b.turns);
                                }
                                if !soft && base < 1. && half + 20 > b.turns {
                                    charges.push(half + 20 - b.turns);
                                }
                            }
                            // With unused resets and retained boost, the
                            // first speed across the row can still survive
                            // contact and feed a subsequent aperture.
                            let cross = !soft
                                && b.turns > 30
                                && b.pose.y > b.low
                                && b.resets < MAX_LOCK_RESETS;
                            for extra in 0..=u8::from(cross) {
                                for speed in [limit + extra, limit + 20 + extra] {
                                    if speed > b.turns && speed < 63 {
                                        charges.push(speed - b.turns);
                                    }
                                }
                            }
                            if full > 0 {
                                charges.push(full);
                            }
                        } else {
                            // Before unlock an uncut approach can enter an
                            // aperture at a lower speed. Try the first charge
                            // crossing each row; advance_motion checks the tie.
                            if base > f64::from(self.vertices[i].controls.clearance) {
                                continue;
                            }
                            for y in phase.floor() as u8 + 1..=(phase + 16.5 * span).floor() as u8 {
                                let speed = 30
                                    + ((f64::from(y) - phase) / (span * 0.5) - 0.000001).ceil()
                                        as u8;
                                if speed > b.turns && speed <= 63 {
                                    charges.push(speed - b.turns);
                                }
                            }
                        }
                        for turns in charges {
                            let g = &mut s.scratch;
                            b.load(g, now, soft);
                            let mut parent = node.link;
                            if turns != 0 {
                                g.count_turns(turns);
                                if !turns.is_multiple_of(2) {
                                    g.game.active.rot = (g.game.active.rot + 1) % 4;
                                    s.links.push(Link::new(
                                        parent,
                                        now,
                                        Action::Tap(InputKey::RotateCw),
                                    ));
                                    parent = s.links.len() - 1;
                                }
                                if turns >= 2 {
                                    s.links.push(Link::new(
                                        parent,
                                        now,
                                        Action::Charge(
                                            [InputKey::RotateCw, InputKey::RotateCcw],
                                            turns & !1,
                                        ),
                                    ));
                                    parent = s.links.len() - 1;
                                }
                            }
                            let via = Link::new(parent, at, Action::Wait { soft });
                            if g.advance_motion(at, controls.map(|c| c.clearance)) {
                                let p = g.game.active();
                                let spin = g.spin;
                                s.links.push(via);
                                s.record(p, spin, b.held, s.links.len() - 1, false);
                                if turns == 0 && cool {
                                    continue;
                                }
                                break;
                            }
                            next.offer(self, &mut s.links, Body::read(g, b.held), via);
                        }
                    }
                }
            }
            now = Time::from_ticks(now.ticks().saturating_add(5));
        }
    }
}

struct Beam {
    seen: Vec<([u8; 3], f64, u64)>,
    queue: Vec<Node>,
    split: bool,
    edge: f64,
}

impl Beam {
    fn new(len: usize, split: bool, remaining: usize) -> Self {
        Self {
            seen: vec![([u8::MAX; 3], f64::INFINITY, 0); len],
            queue: vec![],
            split,
            edge: remaining as f64 * 0.05,
        }
    }

    // The highest launch can still overshoot on its next beat if
    // it carries more charge. Compare coasting arrivals instead.
    fn coast(b: Body) -> f64 {
        f64::from_bits(b.y) + 0.05 * f64::from(b.turns.saturating_sub(30))
    }

    fn lane(&self, b: Body) -> usize {
        if !self.split {
            return 0;
        }
        let phase = f64::from_bits(b.y).fract();
        // Keep the coasting approach until its last fractional step.
        if phase > self.edge - 0.05 && phase < self.edge + 0.000002 {
            2
        } else {
            usize::from(phase >= 0.5)
        }
    }

    fn offer(&mut self, graph: &Graph, links: &mut Vec<Link>, b: Body, via: Link) {
        let half = self.lane(b);
        let (min, coast, hi) = &mut self.seen[graph.index_of(b).unwrap()];
        let min = &mut min[half];
        if b.turns < *min || b.y > *hi || self.split && Self::coast(b) < *coast {
            *min = (*min).min(b.turns);
            *coast = (*coast).min(Self::coast(b));
            *hi = (*hi).max(b.y);
            self.queue.push(Node {
                body: b,
                link: links.len(),
            });
            links.push(via);
        }
    }
}
