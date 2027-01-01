//! Price first-lock exits in one forward pass. A positive segment
//! may be split in the relaxation only; witnesses use the real cut endpoints.
use super::super::{
    Action, Body, InputKey, Link, Node, Pending, Rows, Search, Spin, Target, Time, VisitSet,
    height_origin, immediate, rotation_key,
};
use super::{Edge, Graph, KICK_PHASE, MAX_LOCK_RESETS, ROW};

const LATE: u8 = u8::MAX;

// The timer tests the unrounded distance. Even if an intermediate
// speed would touch support exactly, the nearest boost may overrun it.
fn last_live(rows: usize, distance: impl Fn(u8) -> f64) -> Option<u8> {
    (30..=63)
        .rev()
        .find(|&turns| distance(turns) <= rows as f64)
}

#[derive(Clone, Copy)]
struct Arrival {
    // First arrival at this pose, anywhere on the ray above it, and
    // first possible overshoot from an airborne predecessor.
    entered: u8,
    ray: u8,
    over: u8,
    // A fall spending the inherited delay must enter this ray no
    // lower than the previous record (unless a kick can cross it).
    hot: u8,
}

impl Arrival {
    const NONE: Self = Self {
        entered: LATE,
        ray: LATE,
        over: LATE,
        hot: LATE,
    };
}

// Independent bounds at one pose. A shift onto a single clear row
// can slam only on approaches that have already lost the double probe.
#[derive(Clone, Copy)]
struct Approach {
    resets: u8,
    regular_resets: u8,
    turns: u8,
    // A cheap inherited route can be too fast to take the exit.
    // Keep the cost of climbing back after a recharge separately.
    inherited_turns: u8,
    recharged_resets: u8,
    // Maximum beats of fractional travel and minimum charge on
    // paths still below the .1 phase of a fresh kick.
    moving: u8,
    low_phase_turns: u8,
    // Minimum lifetime rotations, even after a new low. Once every
    // arrival has spent 31 turns, kicks preserve the phase bound.
    total: u8,
    // Lowest record on any approach, including slams but not kicks.
    low: i8,
    // Minimum microcell after a whole probe on this approach.
    phase: u32,
}

impl Approach {
    const NONE: Self = Self {
        resets: LATE,
        regular_resets: LATE,
        turns: LATE,
        inherited_turns: 63,
        recharged_resets: LATE,
        moving: 0,
        low_phase_turns: LATE,
        total: 31,
        low: i8::MAX,
        phase: ROW,
    };

    // Group the byte minima in one word. Only moving runs in reverse.
    fn pack(self) -> Packed {
        Packed {
            costs: [
                self.resets,
                self.regular_resets,
                self.turns,
                self.inherited_turns,
                self.recharged_resets,
                !self.moving,
                self.low_phase_turns,
                self.total,
            ],
            low: self.low,
            phase: self.phase,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Packed {
    costs: [u8; 8],
    low: i8,
    phase: u32,
}

impl Packed {
    fn unpack(self) -> Approach {
        Approach {
            resets: self.costs[0],
            regular_resets: self.costs[1],
            turns: self.costs[2],
            inherited_turns: self.costs[3],
            recharged_resets: self.costs[4],
            moving: !self.costs[5],
            low_phase_turns: self.costs[6],
            total: self.costs[7],
            low: self.low,
            phase: self.phase,
        }
    }

    // Increment each counter up to its own cap; LATE stays LATE.
    fn spend(self, caps: [u8; 8]) -> Self {
        Self {
            costs: std::array::from_fn(|i| self.costs[i] + u8::from(self.costs[i] < caps[i])),
            low: self.low,
            phase: self.phase,
        }
    }

    fn regular(self) -> bool {
        self.unpack().regular_resets != LATE
    }

    fn merge(&mut self, other: Self) -> bool {
        let old = *self;
        self.costs = std::array::from_fn(|i| self.costs[i].min(other.costs[i]));
        self.low = self.low.min(other.low);
        self.phase = self.phase.min(other.phase);
        *self != old
    }
}

struct Front {
    phase: Vec<u32>,
    changed: Vec<usize>,
}

impl Front {
    fn new(n: usize) -> Self {
        Self {
            phase: vec![0; n],
            changed: Vec::with_capacity(n),
        }
    }

    fn offer(&mut self, i: usize, phase: u32) {
        if phase > self.phase[i] {
            self.phase[i] = phase;
            self.changed.push(i);
        }
    }
}

impl Graph {
    // Only a live approach can add an exit beyond the tap closure.
    // Price each actual segment in the opening frame: e.g. 10G can
    // overshoot one row on .7→.8 but not on .8→.9.
    fn frame_arrivals(
        &self,
        g: &crate::realtime::RealtimeGame,
        end: usize,
        aligned: bool,
    ) -> Vec<u8> {
        let start = (g.now.ticks() % 50 / 5) as usize;
        let boundary = 10 - start;
        let mut after = g.gravity;
        let safety = g.safe_lock_steps != 0;
        if end > boundary || safety && end == boundary {
            crate::rules::finish_gravity_frame(&mut after, g.now.logic_frame_floor() + 1);
        }
        let root = Body::read(g, true);
        let opening_phase = root.phase();
        let double = self.boundary && opening_phase >= Body::DOUBLE_PROBE;
        // Round the gap down on the coarsest board lattice. Every
        // integral translation preserves this lower endpoint exactly.
        let lattice = (1u64 << 47) as f64;
        let offset = ((g.falling_y - g.falling_y.ceil()) * lattice).floor() / lattice;
        let phase_floor = self.phase_floor(g, after);
        let embargo = root.safe.saturating_sub(1);
        let cold = (1..=embargo)
            .rfind(|&n| root.timer_cold(n.into()))
            .unwrap_or(0);
        let mark = |low: i8, y: i8| if embargo > 0 { low.min(y) } else { low };
        // Every rotation also spends a lock reset. Only the restored
        // surplus can supply boost without paying the full pressure.
        let surplus = root.turns.saturating_sub(root.resets);
        let boosted = 31u8.saturating_sub(surplus).min(MAX_LOCK_RESETS);
        // A future frame may have put slams into the graph, but they
        // cannot open a new component before the first frame boundary.
        let slam_at = if g.is_20g(true) { 0 } else { boundary };
        // A kick can normalize a blocked double probe only if the
        // pose was reached before the 31st lifetime rotation.
        let total = root.total;
        // Once all remaining floors coincide, additional moving beats
        // cannot change any departure. Preserve zero for the opening
        // cap and for the last live contact before hard drop opens.
        let moving_cap = phase_floor
            .as_ref()
            .map_or(u8::from(!double || safety), |p| {
                p[..end]
                    .windows(2)
                    .rposition(|w| w[0] != w[1])
                    .map_or(1, |t| t as u8 + 1)
            });
        // The first record clears charge but not the old timer. A
        // second record can use a tap after the first to clear both.
        let expiring = super::expiring(g.lock_resets, g.locking);
        let live_low = i16::from(g.lowest_y) - i16::from(expiring);
        let mut released = if expiring { end + 1 } else { 0 };
        let immune = (g.rotation_resets + 31u64.saturating_sub(g.total_rotations) as u8).min(63);
        let mut past: Vec<Vec<Packed>> = Vec::with_capacity(end);
        let mut current = vec![Approach::NONE.pack(); self.len()];
        // Before any new low, a compulsory whole step rounds the
        // departure first. Later whole drops keep that microcell.
        let probe = super::minimum_probe(g.gravity, g.rotation_resets);
        let initial = if probe >= 1. {
            let rounded = if double {
                1
            } else {
                ((opening_phase * f64::from(ROW) + 0.5001) as u32).max(1)
            };
            if g.total_rotations <= 30 {
                rounded.max(ROW / 10)
            } else {
                rounded
            }
        } else {
            ROW
        };
        let mut upper = [initial; 11];
        let room = probe.ceil() as u8;
        let mut moving_charge = [63u8; 11];
        let resets = g.lock_resets.min(MAX_LOCK_RESETS);
        current[0] = Approach {
            resets,
            regular_resets: if double { LATE } else { resets },
            turns: g.rotation_resets,
            inherited_turns: g.rotation_resets,
            recharged_resets: LATE,
            total,
            low: g.lowest_y,
            moving: 0,
            low_phase_turns: if !self.boundary && opening_phase >= 0.1 {
                LATE
            } else {
                g.rotation_resets.min(32)
            },
            phase: if self.boundary && !aligned {
                1
            } else {
                ((opening_phase * f64::from(ROW) + 0.4999) as u32).max(1)
            },
        }
        .pack();
        for &i in &self.lowered {
            let resets = (g.lock_resets + 1).min(MAX_LOCK_RESETS);
            let turns = (g.rotation_resets + 1).min(63);
            let lowered = Approach {
                resets,
                regular_resets: resets,
                turns,
                inherited_turns: turns,
                total: (total + 1).min(31),
                low: g.lowest_y,
                phase: ROW / 10,
                ..Approach::NONE
            };
            current[i].merge(lowered.pack());
        }
        let mut first = vec![LATE; self.len()];
        let mut queued = vec![false; self.len()];
        let mut queue = std::collections::VecDeque::with_capacity(self.len());
        for t in 0..=end {
            if t != 0 {
                moving_charge[t] = moving_charge[t - 1];
            }
            // At the crossing an ordinary horizontal shift is no
            // longer available. A blocked raw shift already belonged
            // to the initial tap closure, before shifts became slams.
            let crossed = safety && g.gravity < 20. && t >= boundary && after >= 20.;
            // Only after all natural-lock prices are due can the last
            // tap closure ignore pressure and keep just regular arrivals.
            let last = t == end
                && t != 0
                && t != slam_at
                && t >= usize::from(embargo)
                && !(double && g.gravity >= 20.);
            for (from, prior) in past.iter().enumerate() {
                if from < boundary && t > boundary {
                    continue;
                }
                let cleared = from >= released;
                let at = (start + from) % 10;
                let span = (at + t - from) as f64 / 10. - at as f64 / 10.;
                let base = if from >= boundary { after } else { g.gravity } * span;
                // Compare low-phase paths with slower paths starting
                // at .1. Two boost steps already cover .1 in one beat.
                let raised = [0., (0.5 * span).min(0.1), 0.1]
                    .map(|bonus| ((base + bonus) * f64::from(ROW) + 0.4999) as u32 / ROW);
                let travel = base + 16.5 * span;
                // Finite soft drop can stop in midair. Charge can only
                // increase the whole rows paid by the unboosted flight.
                let soft = if safety && g.timing.sdf != 41 {
                    base * f64::from(g.handling.sdf)
                } else {
                    f64::INFINITY
                };
                // Each flight must pay the integral part of even
                // the slowest retained charge. Only the remainder
                // can accumulate at later entrances.
                let slow = base + 0.5 * span * f64::from(moving_charge[from].saturating_sub(30));
                let floor = phase_floor.as_ref().map_or(1, |p| p[from].max(1));
                let whole = ((slow * f64::from(ROW) + 0.4999) as u32 + floor) / ROW;
                let fast = (travel * f64::from(ROW) + 0.5001) as u32;
                let ceiling = upper[from];
                upper[t] = upper[t].max((ceiling + fast.saturating_sub(whole * ROW)).min(ROW));
                let inherited = ((ceiling + fast) / ROW) as usize;
                let max = if self.boundary {
                    // The first whole probe can round across two rows.
                    (travel + 0.000003) as usize + 1
                } else {
                    travel.ceil() as usize
                };
                // Before the first fractional descent, any kick can
                // supply .1 and whole drops only round the start height.
                let opening = if double {
                    max
                } else {
                    max.min((travel + opening_phase.max(0.1) + 0.000003) as usize)
                };
                for (i, &label) in prior.iter().enumerate() {
                    let arrival = label.unpack();
                    if arrival.resets == LATE {
                        continue;
                    }
                    let v = &self.vertices[i];
                    let ray = self.below(v);
                    let least = base + 0.5 * span * f64::from(arrival.turns.saturating_sub(30));
                    let whole = least >= 1.;
                    // Even a partial step can round across two rows.
                    let jump = arrival.regular_resets == LATE
                        && (whole || {
                            let row = height_origin(v.pose.0.piece) - f64::from(v.pose.0.y);
                            crate::realtime::fall_step_y(row + offset, least) > row + 1.
                        });
                    // To cross at a higher speed than the minimum,
                    // even the largest opening phase needs a whole
                    // number of boost steps. Price that speed from
                    // the smallest phase, allowing rounding both ways.
                    let residue = |base: f64, travel: u32, n: usize| {
                        let need = n as u32 * ROW;
                        if !safety
                            || !whole
                            || self.boundary
                            || arrival.moving != 0
                            || travel >= need
                        {
                            return travel.saturating_sub(need).max(1);
                        }
                        let need_speed = (f64::from(need - initial) - 0.5001) / f64::from(ROW);
                        let k = ((need_speed - base) / (0.5 * span)).ceil().clamp(0., 33.);
                        let speed = base + 0.5 * span * k;
                        ((speed * f64::from(ROW) + 0.4999) as u32 + arrival.phase)
                            .saturating_sub(need)
                            .max(1)
                    };
                    let descend = |y: i8, pressure| {
                        let fresh = y < g.lowest_y;
                        let resets = if fresh { 0 } else { pressure };
                        Approach {
                            resets,
                            low: mark(arrival.low, y),
                            regular_resets: resets,
                            turns: if fresh { 0 } else { arrival.turns },
                            inherited_turns: if fresh { 63 } else { arrival.inherited_turns },
                            recharged_resets: if fresh { 0 } else { arrival.recharged_resets },
                            moving: (arrival.moving + (t - from) as u8).min(moving_cap),
                            low_phase_turns: if fresh { 0 } else { arrival.turns.min(32) },
                            total: arrival.total,
                            phase: 1,
                        }
                    };
                    let Some((&bottom, air)) = ray.split_last() else {
                        // A restored fraction just above an integer can
                        // lose its auxiliary probe on translation. A
                        // partial step there may set a new low.
                        if self.boundary
                            && !whole
                            && arrival.resets < MAX_LOCK_RESETS
                            && v.pose.0.y < g.lowest_y
                        {
                            current[i].merge(descend(v.pose.0.y, 0).pack());
                        }
                        continue;
                    };
                    if jump && ray.len() == 1 {
                        continue;
                    }
                    let mut max = if arrival.moving == 0 { opening } else { max };
                    // New poses outside the initial tap closure have
                    // already lost the double probe. If every wait
                    // overran, only the rounded opening phase remains.
                    if safety && double && arrival.moving == 0 && past[0][i].unpack().resets == LATE
                    {
                        max = max.min(((fast + initial) / ROW) as usize);
                    }
                    let retained = ceiling < ROW && arrival.recharged_resets == LATE;
                    if retained && !double {
                        max = max.min(inherited);
                    }
                    // Allow an extra row for a double first probe. The
                    // unboosted rate plus the least charge supplies a
                    // lower bound on both whole rows and the remainder
                    // at each exit. A soft overrun keeps the old phase.
                    let mut soft_landing = None;
                    if soft <= ray.len() as f64 {
                        let least = soft + 0.5 * span * f64::from(arrival.turns.saturating_sub(30));
                        if least <= ray.len() as f64 {
                            upper[t] = ROW;
                            let farthest = (soft + 16.5 * span + 0.000003) as usize + 1;
                            let travel = (least * f64::from(ROW) + 0.4999) as u32 + arrival.phase;
                            // Even at the half-microcell tie below
                            // one row, the minimum SDF is five.
                            let skip = (travel / ROW) as usize - 1;
                            for (n, &j) in air.iter().enumerate().take(farthest).skip(skip) {
                                let mut next = descend(self.vertices[j].pose.0.y, arrival.resets);
                                next.phase = residue(soft, travel, n + 1);
                                current[j].merge(next.pack());
                            }
                            if farthest >= ray.len() {
                                soft_landing = Some(travel);
                            }
                        }
                    }
                    // A partial step can also normalize the departure row.
                    if last
                        && (whole || current[i].regular())
                        && current[bottom].regular()
                        && air.iter().take(max).all(|&j| current[j].regular())
                    {
                        continue;
                    }
                    let rounded = (least * f64::from(ROW) + 0.4999) as u32;
                    // A whole probe leaves at least one microcell. A kick
                    // can reduce a larger airborne remainder to .1.
                    let floor = if whole { arrival.phase } else { 0 };
                    let phase = floor.max(
                        phase_floor
                            .as_ref()
                            .map_or(0, |p| p[usize::from(arrival.moving)]),
                    );
                    let travel = rounded + phase;
                    let mut min = (travel / ROW) as usize;
                    // A whole step puts the height on the microcell grid.
                    // At a half-microcell tie the absolute row decides
                    // whether even this minimum phase crosses again.
                    if whole && travel % ROW == ROW - 1 && min < ray.len() {
                        let row =
                            height_origin(v.pose.0.piece) - f64::from(v.pose.0.y) + f64::from(jump);
                        let start = (row * f64::from(ROW) + f64::from(phase)) / f64::from(ROW);
                        let y = crate::realtime::free_fall_y(start, least - 1.);
                        min = min.max((y.ceil() - row) as usize);
                    }
                    // A double probe crosses two rows for one step.
                    let boost = arrival.low_phase_turns.saturating_sub(30).min(2);
                    let rows = if jump { min.max(1) + 1 } else { min };
                    let rows = rows.max(raised[usize::from(boost)] as usize);
                    if rows == 0 {
                        current[i].merge(descend(v.pose.0.y, arrival.resets).pack());
                    }
                    // A cheaper raw route may skip the first airborne
                    // exit. Price that row with the regular approaches.
                    let skipped = if double && whole {
                        ((rounded + 1) / ROW) as usize
                    } else {
                        0
                    };
                    for (n, &j) in air
                        .iter()
                        .enumerate()
                        .take(max)
                        .skip(rows.saturating_sub(1))
                    {
                        let mut pressure = if n < skipped {
                            arrival.regular_resets
                        } else {
                            arrival.resets
                        };
                        let fresh = self.vertices[j].pose.0.y < g.lowest_y;
                        if !fresh
                            && arrival.inherited_turns > 30
                            && arrival.recharged_resets > pressure
                        {
                            let fast = base + 0.5 * span * f64::from(arrival.inherited_turns - 30);
                            if (fast * f64::from(ROW) + 0.4999) as u32 + phase
                                >= (n + 2) as u32 * ROW
                            {
                                pressure = arrival.recharged_resets;
                                if pressure == LATE {
                                    continue;
                                }
                            }
                        }
                        let mut next = descend(self.vertices[j].pose.0.y, pressure);
                        // If even the largest opening phase needs boost,
                        // a later contact must account for the charge.
                        if safety
                            && !fresh
                            && whole
                            && (!self.boundary || aligned)
                            && arrival.moving == 0
                            && (base * f64::from(ROW) + 0.5001) as u32 + initial
                                < (n + 1) as u32 * ROW
                        {
                            next.turns = next.turns.max(31);
                            next.resets = next.resets.max(boosted);
                            next.regular_resets = next.resets;
                        }
                        if whole {
                            next.phase = residue(base, travel, n + 1);
                        }
                        if travel >= (n + 1) as u32 * ROW + ROW / 10 {
                            next.low_phase_turns = LATE;
                        }
                        current[j].merge(next.pack());
                    }
                    // Infinite soft drop always reaches support. A
                    // forced contact can clear an inherited airborne
                    // Spin even though no subsequent tap is possible.
                    if v.pose.1 != Spin::None {
                        first[bottom] = first[bottom].min(t as u8);
                    }
                    let y = self.vertices[bottom].pose.0.y;
                    let fresh = y < g.lowest_y;
                    // Beyond the fastest natural flight only soft
                    // drop can reach support.
                    // If only the intact double probe reaches this
                    // support, it spends one fewer whole step.
                    let only_double = double && retained && inherited < ray.len();
                    let probes = ray.len() - usize::from(jump || only_double);
                    let excess =
                        soft_landing.is_none() && (least > probes as f64 || max < ray.len());
                    let pressure = if ray.len() == 1 && whole {
                        arrival.regular_resets
                    } else {
                        arrival.resets
                    };
                    let survives =
                        cleared && (i16::from(y) < live_low || pressure < MAX_LOCK_RESETS);
                    // Before any moving beat, whole steps preserve the
                    // rounded opening phase (one microcell after a double
                    // probe). Try the fastest boost not probing past the
                    // support. A slower boost cannot reach any farther.
                    if safety
                        && whole
                        && arrival.moving == 0
                        && !excess
                        && !survives
                        && soft_landing.is_none()
                        && (!self.boundary || aligned || double)
                    {
                        let distance = |turns: u8| base + 0.5 * span * f64::from(turns - 30);
                        let lands = |n: usize| {
                            last_live(n, distance).is_some_and(|turns| {
                                (distance(turns) * f64::from(ROW) + 0.5001) as u32 + initial
                                    >= n as u32 * ROW
                            })
                        };
                        if !(lands(ray.len()) || double && ray.len() > 1 && lands(ray.len() - 1)) {
                            continue;
                        }
                    }
                    if !excess || survives {
                        // When both rates overshoot, all successful
                        // probes are whole; the phase has not moved.
                        let mut landed = descend(y, pressure);
                        if excess {
                            landed.phase = arrival.phase;
                            landed.moving = arrival.moving;
                            if !fresh || arrival.low_phase_turns == LATE {
                                landed.low_phase_turns = arrival.low_phase_turns;
                            }
                        } else {
                            // If only soft drop fits the landing, carry
                            // its residue rather than the natural one.
                            let residue = if max < ray.len() {
                                residue(soft, soft_landing.unwrap(), ray.len())
                            } else {
                                residue(base, travel, ray.len())
                            };
                            if whole {
                                landed.phase = arrival.phase.min(residue);
                            }
                            if arrival.low_phase_turns == LATE && residue >= ROW / 10 {
                                landed.low_phase_turns = LATE;
                            }
                        }
                        current[bottom].merge(landed.pack());
                    }
                }
            }
            if last {
                let prev = &past[t - 1];
                let seen = &mut queued;
                for (i, r) in current.iter().enumerate() {
                    seen[i] = r.regular();
                    if seen[i] && !prev[i].regular() {
                        queue.push_back(i);
                    }
                }
                while let Some(i) = queue.pop_front() {
                    first[i] = first[i].min(t as u8);
                    for &(j, edge) in self.exits(&self.vertices[i]) {
                        if crossed && matches!(edge, Edge::Shift) {
                            continue;
                        }
                        let j = usize::from(j);
                        if !seen[j] {
                            seen[j] = true;
                            queue.push_back(j);
                        }
                    }
                }
                break;
            }
            // Reopen every position when instant shifts become legal.
            // Otherwise only changes to a label can improve a successor.
            for (i, r) in current.iter().enumerate() {
                if r.unpack().resets != LATE
                    && (t == slam_at || past.last().is_none_or(|prev| prev[i] != *r))
                {
                    queued[i] = true;
                    queue.push_back(i);
                }
            }
            while let Some(i) = queue.pop_front() {
                queued[i] = false;
                let v = &self.vertices[i];
                let arrival = current[i].unpack();
                // A shorter shaft can only overrun. Its successful
                // probes are whole and cannot increase the phase.
                if v.controls.clearance >= room {
                    moving_charge[t] = moving_charge[t].min(arrival.inherited_turns);
                }
                // Before any record has been reached, the inherited
                // timer expires on the first blocked probe in every ray.
                if arrival.resets == 0 {
                    released = released.min(t);
                }
                let single = arrival.regular_resets != LATE;
                // Hard drop stalls above a one-row gap until a kick
                // or a successful fall has normalized the first probe.
                if single || v.controls.clearance != 1 {
                    // A new record on the final fall clears pressure.
                    // Only an inherited delay can lock there before
                    // unlock. Leaving the original ray requires a tap.
                    let mut at = t as u8;
                    if at < embargo
                        && v.controls.clearance > 0
                        && v.pose.0.y - (v.controls.clearance as i8) < arrival.low
                    {
                        at = if root.resets + 1 < MAX_LOCK_RESETS
                            && v.target != self.vertices[0].target
                        {
                            embargo
                        } else {
                            at.max(cold)
                        };
                    }
                    first[i] = first[i].min(at);
                }
                let cap = MAX_LOCK_RESETS;
                let tap = current[i].spend([cap, cap, 0, 0, cap, 0, 0, 0]);
                let turn = tap.spend([0, 0, 63, 63, 0, 0, 32, 31]);
                let mut shift = tap.unpack();
                if double && g.gravity >= 20. {
                    // A raw shift off its starting row already
                    // kicked after immunity.
                    let charged = if v.pose.0.y == g.game.active().y {
                        g.rotation_resets
                    } else {
                        (immune + 1).min(63)
                    };
                    shift.turns = shift.turns.max(charged);
                    shift.regular_resets = LATE;
                }
                let mut kick = turn.unpack();
                if double && (v.pose.0.y != g.game.active().y || g.falling_y.fract() == 0.) {
                    // Lowered kick tests were seeded separately.
                    if !single {
                        kick.turns = kick.turns.max((immune + 1).min(63));
                    }
                } else if arrival.total <= 30 {
                    kick.regular_resets = tap.unpack().resets;
                }
                if !v.may_recharge {
                    kick.low_phase_turns = kick.low_phase_turns.max((immune + 1).min(32));
                }
                if arrival.total <= 30 {
                    kick.phase = kick.phase.min(ROW / 10);
                }
                let (shift, kick) = (shift.pack(), kick.pack());
                let fresh = Approach {
                    resets: 0,
                    regular_resets: 0,
                    turns: 0,
                    inherited_turns: 63,
                    recharged_resets: 0,
                    moving: arrival.moving,
                    total: arrival.total,
                    low: arrival.low,
                    low_phase_turns: if arrival.low_phase_turns == LATE {
                        LATE
                    } else {
                        0
                    },
                    phase: arrival.phase,
                }
                .pack();
                for &(j, edge) in self.exits(v) {
                    let j = usize::from(j);
                    let next = match edge {
                        Edge::Turn => turn,
                        Edge::Shift if crossed => continue,
                        Edge::Shift => shift,
                        Edge::Kick => kick,
                        Edge::Hold | Edge::HoldSlam => fresh,
                        Edge::Slam if t < slam_at => continue,
                        Edge::Slam => {
                            let y = self.vertices[j].pose.0.y;
                            let one = y + 1 == v.pose.0.y;
                            if one && !single {
                                continue;
                            }
                            if edge.resets(v, y) {
                                Packed {
                                    low: mark(arrival.low, y),
                                    ..fresh
                                }
                            } else if double && y < v.pose.0.y {
                                let mut drop = tap.unpack();
                                if one {
                                    drop.resets = drop.regular_resets;
                                } else {
                                    drop.regular_resets = drop.resets;
                                }
                                drop.pack()
                            } else {
                                tap
                            }
                        }
                    };
                    if current[j].merge(next) && !queued[j] {
                        queued[j] = true;
                        queue.push_back(j);
                    }
                }
            }
            if t == end || t >= usize::from(embargo) && !first.contains(&LATE) {
                break;
            }
            past.push(current.clone());
        }
        // An inherited airborne Spin can stall above one free row.
        // Every successful probe here crosses a row and erases it.
        // The immediate projection handles the stalled lock.
        if g.spin != Spin::None
            && self.vertices[0].controls.clearance == 1
            && opening_phase >= Body::DOUBLE_PROBE
        {
            first[0] = LATE;
        }
        first
    }

    pub(in super::super) fn frame_prices(
        &self,
        g: &crate::realtime::RealtimeGame,
        deadline: u64,
    ) -> (Rows<Target, u16>, Vec<u8>) {
        let end = deadline.min(10) as usize;
        let first = self.frame_arrivals(g, end, false);
        let mut prices = Rows::default();
        let mut openings = Vec::with_capacity(self.len());
        for (v, &t) in self.vertices.iter().zip(&first) {
            let p = prices.entry(v.target).or_insert(end as u16 + 1);
            *p = (*p).min(u16::from(t));
            let launch = if usize::from(t) < end {
                self.below(v)
                    .iter()
                    .position(|&j| first[j] == t + 1)
                    .map_or(0, |n| n as u8 + 1)
            } else {
                0
            };
            openings.push(launch);
        }
        (prices, openings)
    }

    // A lock before unlock needs a wait *after* entering its ray.
    // Once hard drop is enabled the last tap can be at the deadline.
    fn safety_prices(&self, search: &Search<'_>, length: u64) -> Rows<Target, u8> {
        let g = search.initial;
        let last = length - u64::from(length < u64::from(g.safe_lock_steps));
        // At a restored rounding tie check the real whole probes
        // from all raw taps before retaining the ordinary phase floor.
        let aligned = self.boundary
            && Body::read(g, true).phase() < Body::DOUBLE_PROBE
            && search
                .boundary
                .values()
                .all(|(p, _)| p.steps.unwrap_or(0) == p.controls.clearance);
        let first = self.frame_arrivals(g, last.min(10) as usize, aligned);
        let mut goals = Rows::default();
        for (v, at) in self.vertices.iter().zip(first) {
            // Entries beyond the first ten beats are still pending.
            let beat = at.min(11) + u8::from(at < g.safe_lock_steps);
            if u64::from(beat) <= length {
                let cost = goals.entry(v.target).or_insert(beat);
                *cost = (*cost).min(beat);
            }
        }
        goals
    }

    fn opening(
        &self,
        search: &mut Search<'_>,
        b: Body,
        end: u8,
        slam_at: u8,
        entries: &VisitSet<super::Entrance>,
    ) -> (Rows<Target, u8>, Trial) {
        let g = search.initial;
        let sdf = f64::from(g.handling.sdf);
        let mut clock = g.clock();
        clock.advance((end - 1).into());
        let peak = clock.gravity;
        let distance = |gravity: f64, span: f64, turns: u8| {
            g.fall_rates(gravity, span)[1] + 0.5 * span * f64::from(turns.saturating_sub(30))
        };
        let step = distance(peak, 0.1, 63).min(40.);
        let speed = ((step * f64::from(ROW)).ceil() as u32) + 4;
        let natural = ((peak * 0.1 + 1.65) * f64::from(ROW)).ceil() as u32 + 4;
        // Gravity never decreases. Over n beats a soft segment crosses
        // at least n * floor(rate) rows unless support stops it. Endpoint
        // subtraction can miss an integer by ulps, but the rounded step
        // nudges that integer across the row. Ignore the per-cut SDF floor.
        let (rate, minimum) = if g.timing.sdf == 41 {
            (40., 40.)
        } else {
            (
                g.gravity * 0.1 * sdf,
                super::minimum_probe(g.gravity, 0) * sdf,
            )
        };
        let gap = (rate.min(40.) as usize).saturating_sub(1);
        let overrun = minimum.ceil() as usize;
        let expiring = super::expiring(b.resets, f64::from_bits(b.locking));
        let mut deferred = Vec::new();
        // An integer first probe can reach the next row as well. For natural
        // locks, require a *positive* remainder after the last clear step.
        let mut overshoot = [[LATE; 41]; 8];
        let first = (g.now.ticks() % 50 / 5) as usize;
        let last = usize::from(end.min(b.safe));
        let spans = |from: usize| {
            let sub = (first + from) % 10;
            (1..=(last - from).min(10 - sub))
                .map(move |dt| (from + dt, (sub + dt) as f64 / 10. - sub as f64 / 10.))
        };
        for from in (0..last).rev() {
            overshoot[from] = overshoot[from + 1];
            let gravity = if first + from < 10 { g.gravity } else { peak };
            let mut row = 0;
            for (to, span) in spans(from) {
                let travel = distance(gravity, span, 63);
                while row < 41 && (row as f64) < travel {
                    overshoot[from][row] = overshoot[from][row].min(to as u8);
                    row += 1;
                }
            }
        }
        let mut current = Front::new(self.len());
        let mut next = Front::new(self.len());
        let mut closed = vec![0; self.len()];
        let mut arrival = vec![Arrival::NONE; self.len()];
        let mut lowest = [[i8::MAX; 2]; 8];
        let mut records = lowest;
        let y = f64::from_bits(b.y);
        let phase = y - (height_origin(b.pose.piece) - f64::from(b.pose.y) - 1.);
        let start_phase = (phase * f64::from(ROW)).ceil() as u32 + 2;
        let lowered = y.fract() == 0. && b.total <= 30;
        let start = b.low.min(b.pose.y - i8::from(lowered));
        let root_support = b.pose.y - self.vertices[0].controls.clearance as i8;
        // The first open slam can skip a row. Later whole steps
        // preserve its rounded fraction; a kick can restart it at .1.
        let slam_phase = if search.boundary.is_empty() {
            let first = crate::realtime::free_fall_y(y, 1.);
            ((first.fract() * f64::from(ROW)).ceil() as u32 + 2).max(KICK_PHASE)
        } else {
            ROW
        };
        // Without kick resets, boost adds multiples of .05. When even
        // the last grid point misses the row, landing needs excess.
        let drift = (g.gravity * 2.).fract() * 0.05;
        let overshoots =
            b.total > 30 && b.regular() && drift > 0.0000001 && drift + phase + 0.000002 < 0.05;
        // In open air only the upper boundary can cross an extra row.
        // On a high stack a raw kick may first translate the height.
        let skip = !b.regular() && (phase > 0.5 || !search.boundary.is_empty());
        // Start at the actual pose: a restored Spin need not be
        // reproducible by any of the turns available on this board.
        current.offer(0, start_phase);
        if let Some(p) = search.swap {
            let i = self.index[1][super::phase_index(p, Spin::None)];
            current.offer(usize::from(i), super::HOLD_PHASE);
        }
        // An open integer start already grants the entire lowered
        // row, including the extra row from a raw first probe.
        let open_lowered = lowered && search.boundary.is_empty();
        if open_lowered {
            for (i, v) in self.vertices.iter().enumerate() {
                let (p, spin, held) = v.pose;
                if held == b.held && p.y == b.pose.y - 1 && spin == Spin::None {
                    current.offer(i, KICK_PHASE);
                }
            }
        }
        // A lowered kick can leave the ordinary tap component. Seed its
        // actual Spin and .1 phase. Only a fall resets the real counters.
        let mut kick_floor = i8::MAX;
        for entry in entries.iter().filter(|e| e.via == super::EntryStep::Turn) {
            let i = self.index[b.held as usize][super::phase_index(entry.pose, entry.spin)];
            current.offer(usize::from(i), KICK_PHASE);
            kick_floor = kick_floor.min(entry.pose.y);
        }
        let mut goals = Rows::default();
        // Only the untouched snapshot can carry Spin in the air. A
        // short segment may clear it while a longer one is blocked.
        if b.spin != Spin::None
            && !self.vertices[0].below.is_empty()
            && b.carries_spin(&mut search.scratch, g.now, search.deadline)
        {
            let key = (b.held, super::output_key(&b.pose, b.spin));
            let blocked = search.possible.contains(&key);
            if blocked {
                goals.insert(key, 1);
            }
            if u64::from(b.safe) <= (search.deadline - g.now).ticks() / 5 {
                // A blocked whole probe needs a positive partial step
                // to reopen the ray. At zero gravity even the first rate
                // increase is a lower bound on such a step.
                let mut last = g.clock();
                last.advance(u16::from(b.safe - 1));
                let rate = if blocked && last.gravity == 0. {
                    crate::rules::GRAVITY_STEP
                } else {
                    last.gravity
                };
                // A half-microcell tie can round down before the last
                // wait. Every later successful step starts on that grid.
                let least = y.min(crate::realtime::fall_step_y(y, 0.));
                let step = rate * (0.1 - f64::EPSILON);
                if !blocked && step == 0.
                    || crate::realtime::fall_step_y(least, step).ceil() == y.ceil()
                {
                    goals.insert(self.vertices[0].target, b.safe);
                }
            }
        }
        let mut queue = Vec::with_capacity(self.len());
        // To keep a .1 kick available, the first waits may use at
        // most the restored surplus. Once the piece has left the open
        // rows we grant every kick again, including downward detours.
        let fresh_speed = distance(peak, 0.1, (b.turns + 30).saturating_sub(b.total).min(63));
        let free = self.free_rows[b.held as usize];
        let first_gate = 64 - (!free).leading_zeros() as i32 - 4;
        // Above the last vertical kick, shifts and turns preserve the
        // raw height after turn 30. Two clear rows suffice even if the
        // first whole step crosses both of them.
        let open_probe = b.total > 30 && first_gate + 1 < i32::from(b.pose.y);
        // First kick crossing from at or below a row to strictly above it.
        let mut lifted = [[LATE; 64]; 2];
        for t in 0..=end {
            let safe_t = usize::from(t).min(last);
            let mut reset_floor = if b.total > 30 { i8::MAX } else { i8::MIN };
            if b.total <= 30 && t < slam_at && search.boundary.is_empty() {
                let reach = phase.max(0.1)
                    + f64::from(t) * (fresh_speed + 0.100005)
                    + if lowered { 0.100005 } else { 0.000005 };
                let row = i32::from(b.pose.y) - reach as i32;
                if row > first_gate {
                    reset_floor = row as i8;
                }
            }
            if t != 0 && usize::from(t) <= last {
                lowest[safe_t] = lowest[safe_t - 1];
            }
            let low = &mut lowest[safe_t];
            // A kick may drop below the record, but cannot reset it.
            // Grant every earlier pose and all arrivals before this
            // cut's taps, including a partial fall on the same row.
            let arrivals = current.changed.len();
            if usize::from(t) <= last {
                records[safe_t] = *low;
            }
            // A new instant shift may make even a previously closed
            // column useful. Only its newly enabled edges need work.
            if t != 0 && t == slam_at {
                for (i, &phase) in closed.iter().enumerate() {
                    if phase != 0 {
                        for &(j, edge) in self.exits(&self.vertices[i]) {
                            if matches!(edge, Edge::Slam | Edge::HoldSlam) {
                                current.offer(usize::from(j), ROW);
                            }
                        }
                    }
                }
            }
            queue.clear();
            let mut head = 0;
            while head < current.changed.len() {
                let i = current.changed[head];
                head += 1;
                let phase = current.phase[i];
                if phase <= closed[i] {
                    continue;
                }
                if closed[i] == 0 {
                    arrival[i].entered = t;
                    let v = &self.vertices[i];
                    let (p, spin, held) = v.pose;
                    low[held as usize] = low[held as usize].min(p.y);
                    if head <= arrivals {
                        let record = &mut records[safe_t][held as usize];
                        *record = (*record).min(p.y);
                    }
                    let ray = self.below(v);
                    if let Some(&bottom) = ray.last() {
                        let a = &mut arrival[bottom];
                        a.ray = a.ray.min(t);
                        if p.y >= start {
                            a.hot = a.hot.min(t + 1);
                        }
                        // A two-row first probe with one row of room
                        // can lock here instead of on the support.
                        let raw =
                            t == 0 && held == b.held && skip && (!open_lowered || p.y == b.pose.y);
                        let over = overshoot[safe_t][ray.len() - usize::from(raw)];
                        a.over = a.over.min(over);
                        if raw && ray.len() == 1 && spin == Spin::None {
                            let key = (held, super::output_key(&p, spin));
                            if search.possible.contains(&key) {
                                goals.insert(key, 1);
                            }
                        }
                    } else {
                        arrival[i].ray = arrival[i].ray.min(t);
                    }
                }
                closed[i] = phase;
                queue.push(i);
                for &(j, edge) in self.exits(&self.vertices[i]) {
                    let next_phase = match edge {
                        Edge::Shift | Edge::Turn => phase,
                        Edge::Kick => {
                            let (p, _, held) = self.vertices[i].pose;
                            for y in p.y..self.vertices[j as usize].pose.0.y {
                                let first = &mut lifted[held as usize][(y + 3) as usize];
                                *first = (*first).min(t);
                            }
                            if held == b.held && p.y < reset_floor {
                                phase
                            } else {
                                phase.max(KICK_PHASE)
                            }
                        }
                        Edge::Slam
                            if t == 0 && slam_at == 0 && self.vertices[i].pose.2 == b.held =>
                        {
                            slam_phase
                        }
                        Edge::Slam | Edge::HoldSlam if t >= slam_at => ROW,
                        _ => continue,
                    };
                    current.offer(j as usize, next_phase);
                }
            }
            if t == end || t >= b.safe && queue.is_empty() && !(t < slam_at && slam_at <= end) {
                break;
            }
            // Earlier labels dominate later visits except that a new low
            // can release the opening pressure. Reopen all deferred contacts
            // as soon as any such descent is possible on this branch.
            let reset = low[b.held as usize] < b.low;
            if reset {
                for j in deferred.drain(..) {
                    next.offer(j, ROW);
                }
            }
            // After the first whole probe a regular phase is at most
            // .999999. At an integral rate the pad and endpoint ulps
            // cannot buy another row, even over an uncut interval.
            let rows = step.ceil() as usize + usize::from(t == 0 && skip);
            let double = t == 0 && t < slam_at && open_probe && phase >= Body::DOUBLE_PROBE;
            for &i in &queue {
                if closed[i] < ROW {
                    next.offer(i, ROW);
                }
                let v = &self.vertices[i];
                let ray = self.below(v);
                // A final clear whole row counts as an overshoot only
                // if the shortest unrounded wait still probes beyond it.
                let extra = usize::from(double && v.pose.2 == b.held);
                let split = if ray.len() < overrun + extra {
                    ray.len()
                } else {
                    gap.min(ray.len())
                };
                let (mut near, far) = ray.split_at(split);
                if far.is_empty()
                    && let Some((&j, air)) = near.split_last()
                    && closed[j] < ROW
                {
                    // Soft drop must overshoot here. The lock itself was
                    // priced above; only a survivor may take more taps.
                    let (p, _, held) = v.pose;
                    // Only an I kick can move two columns in one tap.
                    let mut taps = p.x.abs_diff(b.pose.x);
                    if p.piece == crate::Piece::I {
                        taps = taps.div_ceil(2);
                    }
                    if p.piece != crate::Piece::O && p.rot != b.pose.rot {
                        taps = taps.max(1);
                    }
                    // A different ray at the same column and angle
                    // requires leaving and returning at least once.
                    if taps == 0 && self.vertices[j].pose.0.y != root_support {
                        taps = 2;
                    }
                    let full = b.resets + taps >= MAX_LOCK_RESETS;
                    if held == b.held
                        && !reset
                        && (expiring || full && self.vertices[j].pose.0.y >= b.low)
                    {
                        deferred.push(j);
                        if t == 0 && overshoots {
                            near = air;
                        }
                    } else {
                        // The last probe was blocked, so all successful
                        // steps were whole, exactly as for an instant slam.
                        let phase = if t != 0 {
                            ROW
                        } else if held == b.held {
                            slam_phase
                        } else {
                            super::HOLD_PHASE
                        };
                        next.offer(j, phase);
                    }
                }
                // Only natural gravity can stop in the air before the
                // first soft row. The two rates share the same tap closure.
                let mut offer = |rows: &[usize], mut phase: u32| {
                    for &j in rows {
                        if phase < ROW {
                            break;
                        }
                        phase -= ROW;
                        if closed[j] < ROW {
                            next.offer(j, phase.clamp(1, ROW));
                        }
                    }
                };
                offer(near, closed[i] + natural);
                if !far.is_empty() {
                    let count = (rows - near.len()).min(far.len());
                    offer(&far[..count], closed[i] + speed - near.len() as u32 * ROW);
                }
            }
            for i in current.changed.drain(..) {
                current.phase[i] = 0;
            }
            std::mem::swap(&mut current, &mut next);
        }
        // A tap after the first new record clears the inherited timer.
        // Bound its range only if neither the initial lowered test nor
        // an ordinary kick can get below the old record without falling.
        // Only a 14-reset start can leave an earlier contact with its
        // timer intact. An extra tap clears it; any capped contact
        // either locks or sets a record. A blocked raw probe can spend
        // delay without reaching the geometric support.
        let prior = b.resets + 1 == MAX_LOCK_RESETS
            && (root_support >= b.low || self.vertices[0].controls.clearance <= u8::from(skip));
        let finite = g.timing.sdf != 41 && usize::from(slam_at) >= last;
        let mut hot_floor = [i8::MAX; 8];
        let mut hot_contact = [i8::MAX; 8];
        if !b.timer_cold(last) {
            let crosses = self.vertices.iter().any(|v| {
                let (p, _, held) = v.pose;
                held == b.held
                    && p.y >= start
                    && p.y <= start + 1
                    && v.controls.turns.iter().flatten().any(|r| r.state.y < start)
            });
            // A kick crossing the record can only affect the next wait.
            // Until its destination can actually be entered, the timer
            // bound still applies, even if such a kick exists lower down.
            let crossing = if kick_floor < start || crosses && !finite {
                0
            } else if crosses {
                lowest[..last]
                    .iter()
                    .position(|low| low[b.held as usize] < start)
                    .unwrap_or(last)
            } else {
                last
            };
            if crossing < last {
                hot_floor[crossing + 1..].fill(i8::MIN);
                hot_contact[crossing..].fill(i8::MIN);
            }
            if crossing != 0 {
                let turns = if b.resets + 1 >= MAX_LOCK_RESETS {
                    63
                } else {
                    b.turns
                };
                let mut after = g.gravity;
                crate::rules::finish_gravity_frame(&mut after, g.now.logic_frame_floor() + 1);
                // Lower bound on y minus phase after a first record. Its
                // ceiling is the row; subsequent waits have no boost.
                let initial = f64::from(b.pose.y) - if lowered { 1.1 } else { phase.max(0.1) };
                // If even the slowest first wait sets a record, later
                // cuts can only coast on the inherited timer.
                let first_record = open_probe
                    && b.low == b.pose.y
                    && phase + super::minimum_probe(g.gravity, b.turns) > 1.000004;
                let mut coast = [f64::INFINITY; 8];
                for (k, lows) in lowest.iter().enumerate().take(crossing) {
                    hot_contact[k] = coast[k].ceil() as i8;
                    // In clear air a kick can replace the initial fraction
                    // by .1 but cannot change rows. If even the slowest
                    // soft beat must set a record, the only first cut
                    // still carrying boost is bounded by natural gravity.
                    let mut from = start.max(lows[b.held as usize]);
                    if k == 1
                        && k < usize::from(slam_at)
                        && !lowered
                        && first_gate + 1 < i32::from(start)
                        && phase.min(0.1) + distance(g.gravity, 0.1, b.turns)
                            > f64::from(b.pose.y) - f64::from(start) + 1.000004
                    {
                        let fall = phase.max(0.1) + g.gravity / 10. + 1.650004;
                        from = from.max(b.pose.y - fall as i8);
                    }
                    let early = skip && (from == b.pose.y || !search.boundary.is_empty());
                    let row = if first_record && k != 0 {
                        f64::INFINITY
                    } else {
                        f64::from(from)
                    };
                    let departure = if k == 0 && from == b.pose.y {
                        initial.min(row - f64::from(early))
                    } else if (b.total > 30 || finite && (open_lowered || b.regular()) && k <= 1)
                        && first_gate < i32::from(start)
                        && k < usize::from(slam_at)
                    {
                        // An integral launch already includes the lowered
                        // kick. After one wait another kick on a free row
                        // can restore .1, not a full row of phase.
                        let reach = initial - k as f64 * (step + 0.000004);
                        (row - 1.).max(if b.total > 30 {
                            reach
                        } else {
                            reach.min(row - 0.100004)
                        })
                    } else {
                        row - 1.
                    };
                    let gravity = if first + k < 10 { g.gravity } else { after };
                    for (m, span) in spans(k) {
                        let charged = distance(gravity, span, turns);
                        let idle = distance(gravity, span, 0);
                        if prior || g.locking + span > crate::realtime::LOCK_DELAY_FRAMES {
                            // The final wait must probe past the clear rows,
                            // whether it sets the first record or a later one.
                            let direct = row - f64::from(early) - charged.ceil();
                            let drift = coast[k].ceil() - idle.ceil();
                            hot_floor[m] = hot_floor[m].min((direct.min(drift) + 1.) as i8);
                        }
                        // Allow rounding and integer nudges at both ends.
                        let h = (departure - charged).min(coast[k] - idle);
                        coast[m] = coast[m].min(h - 0.000004);
                    }
                }
            }
        }
        // A kick with a worse record can still cross one more row on
        // the next soft beat. Keep both phases when charge survives to
        // the first gate or a tuck extends two soft beats below it.
        let split = slam_at > 1 && speed <= natural + 2 * ROW && first_gate < i32::from(b.pose.y);
        // Separating charge bands needs two live waits and a contact
        // before unlock. A whole probe cannot reset charge in midair
        // if no vertical edge ends below the inherited record.
        let braking = (finite
            && last >= 4
            && b.total > 30
            && b.resets == MAX_LOCK_RESETS
            && b.turns > 30
            && super::minimum_probe(g.gravity, b.turns) >= 1. - 0.0000001
            && (b.regular() || self.open_start && phase >= Body::DOUBLE_PROBE)
            && self
                .vertices
                .iter()
                .all(|v| v.pose.2 != b.held || v.pose.0.y >= b.low || v.above().next().is_none()))
        .then(|| self.capped_rays(g, b, usize::from((end + 1).min(b.safe))));
        // Before the third beat a buried tap entrance may need an
        // airborne row between the two rates. A mixed pair cannot
        // reach this far; two soft beats must pass straight through.
        let gap = if finite && last >= 3 && rate > 1. {
            let mixed = (speed + natural + ROW + KICK_PHASE) / ROW;
            let twice = (2. * rate + 0.09999).min(2. * (rate + 0.09999).floor()) as u32;
            (mixed + 1 < twice).then_some((mixed as i32, twice as i32))
        } else {
            None
        };
        let lows = if finite { &records } else { &lowest };
        let mut trial = Trial::Single;
        for (i, (v, a)) in self.vertices.iter().zip(&arrival).enumerate() {
            let (p, _, held) = v.pose;
            if !v.below.is_empty() {
                continue;
            }
            let mut at = a.ray.max(b.safe);
            let earliest = a.over.min(a.entered.saturating_add(1));
            if earliest < at && earliest <= end {
                let swapped = held != b.held;
                let old = if swapped {
                    search.swap.unwrap().y
                } else {
                    b.low
                };
                let hot = !swapped
                    && (b.resets + 1 >= MAX_LOCK_RESETS
                        || (p.x == b.pose.x
                            && (p.piece == crate::Piece::O || p.rot == b.pose.rot)));
                // A fall (including a slam) setting a new record erases
                // the resets. To arrive capped below it we must tap into
                // support, or kick back up and repeat the descent. Include
                // the raw opening kicks before requiring a graph edge.
                let floor = if swapped { old } else { start.min(kick_floor) };
                let mut lift = if p.y < floor {
                    lifted[held as usize][(p.y + 3) as usize]
                } else {
                    0
                };
                // A blind shaft has no tap back onto support. After
                // the first lift, a step of at most two rows can lock
                // only from the row immediately above it. An exact
                // two-row landing spends no delay and needs another cut.
                let k = usize::from(lift);
                if p.y < floor && k < last {
                    let sub = (first + k) % 10;
                    let span = (sub + 1) as f64 / 10. - sub as f64 / 10.;
                    let reach = distance(peak, span, 63);
                    let blind = !skip && v.incoming.is_empty() && reach <= 2.;
                    // A record first affordable at the lift needs both
                    // a vertical arrival and taps back onto this ray.
                    let fresh = finite
                        && k > 0
                        && a.entered > lift
                        && lowest[k - 1][held as usize] > p.y
                        && records[k][held as usize] <= p.y;
                    if blind || fresh {
                        queue.clear();
                        queue.extend(v.above());
                        let mut head = 0;
                        while head < queue.len() {
                            let u = &self.vertices[queue[head]];
                            head += 1;
                            if f64::from(u.pose.0.y - p.y + 1) < reach {
                                queue.extend(u.above());
                            }
                        }
                        if !self.has_tap_origin(&mut queue, |j| {
                            let u = &self.vertices[j];
                            u.pose.0.y <= p.y
                                && (!fresh
                                    || arrival[j].entered <= lift && u.above().next().is_some())
                        }) {
                            lift += 1;
                        }
                    }
                }
                let mut tap_or_lift = lift;
                if lift > a.entered && a.entered < last as u8 {
                    for &(j, edge) in self.incoming(v) {
                        if matches!(edge, Edge::Shift | Edge::Turn | Edge::Kick) {
                            tap_or_lift = tap_or_lift.min(arrival[j as usize].entered);
                        }
                    }
                }
                for t in earliest..at.min(last as u8 + 1) {
                    let prev = usize::from(t - 1);
                    // Outside the final ray, earlier waits cannot have
                    // spent any part of the surviving delay.
                    let spent = if prior { t } else { t - a.ray };
                    let expires = hot && !b.timer_cold(usize::from(spent));
                    // An inherited timer can also expire while waiting
                    // on support without any intervening tap.
                    let contact =
                        a.entered < t && (tap_or_lift < t || expires && hot_contact[prev] <= p.y);
                    let over = a.over <= t
                        && (old <= p.y
                            || lift < t && lows[prev][held as usize] <= p.y
                            || expires
                                && (hot_floor[usize::from(t)] == i8::MIN
                                    || a.hot <= t && hot_floor[usize::from(t)] <= p.y));
                    if t == 3
                        && contact
                        && !over
                        && a.entered == 2
                        && let Some((mixed, twice)) = gap
                        && v.above().next().is_none()
                        && (swapped || !lowered && phase >= 0.1)
                    {
                        let branch = usize::from(held);
                        let gate = 64 - (!self.free_rows[branch]).leading_zeros() as i32 - 4;
                        if i32::from(lowest[1][branch]) > gate {
                            let y = i32::from(if swapped { old } else { b.pose.y });
                            queue.clear();
                            queue.push(i);
                            if !self.has_tap_origin(&mut queue, |j| {
                                let u = &self.vertices[j];
                                let drop = y - i32::from(u.pose.0.y);
                                arrival[j].entered < 2
                                    || u.above().next().is_some()
                                        && (u.below.is_empty() || drop <= mixed || drop >= twice)
                            }) {
                                continue;
                            }
                        }
                    }
                    if contact || over {
                        at = t;
                        break;
                    }
                }
            }
            if held == b.held
                && let Some(prices) = &braking
            {
                at = at.max(prices[i]);
            }
            if at <= end || (search.deadline - g.now).ticks() / 5 > u64::from(end) {
                let cost = goals.entry(v.target).or_insert(LATE);
                *cost = (*cost).min(at.min(end + 1));
                if split
                    && a.ray > 1
                    && at <= end
                    && (i32::from(b.low) <= first_gate
                        || f64::from(first_gate - i32::from(p.y)) > 2. * step)
                {
                    trial = Trial::Moving(f64::from(ROW - speed % ROW) / f64::from(ROW));
                }
            }
        }
        (goals, trial)
    }

    fn has_tap_origin(&self, queue: &mut Vec<usize>, origin: impl Fn(usize) -> bool) -> bool {
        let mut seen = VisitSet::default();
        while let Some(i) = queue.pop() {
            if origin(i) {
                return true;
            }
            if seen.insert(i) {
                queue.extend(
                    self.incoming(&self.vertices[i])
                        .iter()
                        .map(|&(j, _)| usize::from(j)),
                );
            }
        }
        false
    }

    // With full pressure and no new low, all live segments must fit
    // their whole clearance. The charge that can brake on the deepest
    // one-beat natural landing may accelerate later, but not vice versa.
    // Grant a lock one beat after reaching any point on its ray.
    fn capped_rays(&self, g: &super::RealtimeGame, b: Body, last: usize) -> Vec<u8> {
        let step = |turns| super::minimum_probe(g.gravity, turns);
        let split = last_live(step(63) as usize, step).unwrap();
        let mut first = vec![last as u8; self.len()];
        let mut waves: Vec<_> = (1..last)
            .map(|_| [Front::new(self.len()), Front::new(self.len())])
            .collect();
        let bands = [(b.turns, split), (b.turns.max(split + 1), 63)];
        let phase = (b.phase() * f64::from(ROW)).ceil() as u32 + 2;
        waves[0][usize::from(b.turns > split)].offer(0, phase);
        let mut clock = g.clock();
        for t in 0..waves.len() {
            let (now, later) = waves[t..].split_first_mut().unwrap();
            let double = t == 0 && !b.regular();
            let sub = (clock.now.ticks() % 50 / 5) as usize;
            if split < 63 {
                let [slow, fast] = now;
                for &j in &slow.changed {
                    fast.offer(j, slow.phase[j]);
                }
            }
            for (i, front) in now.iter_mut().enumerate() {
                let (lo, hi) = bands[i];
                let mut head = 0;
                while head < front.changed.len() {
                    let j = front.changed[head];
                    head += 1;
                    let v = &self.vertices[j];
                    let bottom = self.below(v).last().copied().unwrap_or(j);
                    first[bottom] = first[bottom].min(t as u8 + 1);
                    for &(k, edge) in self.exits(v) {
                        if matches!(edge, Edge::Turn | Edge::Kick | Edge::Shift) {
                            front.offer(usize::from(k), front.phase[j]);
                        }
                    }
                }
                // A long cut uses one rate, not a sequence of rounded
                // steps. Keep the exact endpoints for the overrun test.
                for (dt, next) in later.iter_mut().take(10 - sub).enumerate() {
                    let span = (sub + dt + 1) as f64 / 10. - sub as f64 / 10.;
                    for base in g.fall_rates(clock.gravity, span) {
                        let distance = |n| base + 0.5 * span * f64::from(n - 30);
                        let least = distance(lo);
                        // Even just short of an integer the last step
                        // rounds up and nudges across it. Only a whole
                        // opening probe is guaranteed the extra row.
                        let extra = usize::from(double && least >= 1.);
                        let rows = (least + 0.0000001) as usize + extra;
                        let upper = (distance(hi) * f64::from(ROW)).ceil() as u32 + 4;
                        for &j in &front.changed {
                            let ray = self.below(&self.vertices[j]);
                            if least > ray.len().saturating_sub(extra) as f64 {
                                continue;
                            }
                            let reach = front.phase[j] + upper;
                            for (n, &k) in ray.iter().enumerate().skip(rows - 1) {
                                if reach < (n as u32 + 1) * ROW {
                                    break;
                                }
                                let phase = reach - (n as u32 + 1) * ROW;
                                next[i].offer(k, phase.clamp(1, ROW));
                            }
                        }
                    }
                }
            }
            clock.advance(1);
        }
        first
    }

    // At nearly two rows per beat, some entrances require a one-row
    // airborne fall. A blocked probe can stop on support, but cannot
    // stop mid-ray. The first whole step leaves at least one microcell.
    fn shaft_exits(&self, step: f64, low: i8) -> VisitSet<Target> {
        // Grant unlimited resets before the short crossing. Afterwards
        // allow a full new budget there and below the restored record.
        const OPEN: u8 = u8::MAX;
        let mut reached = VisitSet::default();
        let mut budget = vec![None; self.len()];
        let mut queue = std::collections::VecDeque::from([0]);
        budget[0] = Some(OPEN);
        while let Some(i) = queue.pop_front() {
            let v = &self.vertices[i];
            reached.insert(v.target);
            let left = budget[i].unwrap();
            let mut offer = |j: usize, next| {
                if budget[j] < Some(next) {
                    budget[j] = Some(next);
                    if next == OPEN {
                        queue.push_front(j);
                    } else {
                        queue.push_back(j);
                    }
                }
            };
            for &(j, edge) in self.exits(v) {
                let j = usize::from(j);
                let next = if left == OPEN {
                    OPEN
                } else if matches!(edge, Edge::Slam) && self.vertices[j].pose.0.y < low {
                    MAX_LOCK_RESETS
                } else {
                    left.saturating_sub(1)
                };
                offer(j, next);
            }
            let ray = self.below(v);
            let p = v.pose.0;
            for (n, &j) in ray.iter().enumerate() {
                if n == 0 && ray.len() > 1 {
                    let row = height_origin(p.piece) - f64::from(p.y);
                    if left == OPEN
                        && crate::realtime::free_fall_y(row + 0.000001, step - 1.) <= row + 1.
                    {
                        offer(j, MAX_LOCK_RESETS);
                    }
                } else if left != OPEN && self.vertices[j].pose.0.y < low {
                    offer(j, MAX_LOCK_RESETS);
                } else if n == 0 && left == 0 {
                    // Both rates overrun the only clear row. This lock
                    // itself is possible, but no tap can follow it.
                    reached.insert(self.vertices[j].target);
                } else {
                    offer(j, left);
                }
            }
        }
        reached
    }
}

// Keep one extra witness on a fast approach. Before natural 20G a
// slower turn can still leave the shaft after one row. With compulsory
// slams it can take a prior airborne wait to build enough phase instead.
#[derive(Clone, Copy)]
enum Trial {
    Single,
    Uncharged,
    Moving(f64),
    Coast(f64),
}

struct Wave {
    nodes: Vec<Node>,
    seen: Vec<i16>,
    landings: Vec<usize>,
    raw_offset: usize,
    trial: Trial,
    trial_offset: usize,
}

impl Wave {
    fn new(n: usize, separate_raw: bool, trial: Trial) -> Self {
        let raw_offset = if separate_raw { n } else { 0 };
        let trial_offset = n + raw_offset;
        let slots = trial_offset + n * usize::from(!matches!(trial, Trial::Single));
        Self {
            nodes: Vec::with_capacity(n),
            seen: vec![i16::MAX; slots],
            landings: vec![0; slots],
            raw_offset,
            trial,
            trial_offset,
        }
    }

    // Keep the shallow phase through kicks. A fall to a new record
    // clears the boost without spending the earned kick immunity.
    fn coasting(&self, b: Body) -> bool {
        matches!(self.trial, Trial::Coast(limit) if b.total == 31 && b.phase() < limit)
    }

    // On a narrow approach every turn matters before the last kick.
    // Try an unboosted climb while retaining the ordinary capped
    // route for early locks. These preferences never reject a goal.
    #[inline(always)]
    fn class(&self, b: Body) -> (usize, i16) {
        // A same-cut slam can bring a better record back to this pose,
        // but only the raw approach can still lock above a one-row gap.
        let raw = self.raw_offset != 0 && !b.regular() && b.phase() > 0.5;
        let coast = self.coasting(b);
        let separate = match self.trial {
            Trial::Single => false,
            Trial::Uncharged => b.turns <= 30 || b.resets < MAX_LOCK_RESETS,
            Trial::Moving(opening) => b.phase() > opening + 0.000002,
            Trial::Coast(_) => coast || b.safe > 2 && b.turns <= 30,
        };
        let offset = if raw {
            self.raw_offset
        } else if separate {
            self.trial_offset
        } else {
            0
        };
        let rank = if matches!(self.trial, Trial::Coast(_)) {
            // On the last safety step either lock suffices. Before it
            // try a capped contact; after it prefer room for more taps.
            let cost = if coast {
                b.turns
            } else {
                64 + match b.safe {
                    0 => b.resets,
                    1 => 0,
                    _ => {
                        // A fresh kick loses the double probe. At equal
                        // pressure let the immune route carry it through
                        // to a blocked lock above a one-row gap.
                        u8::from(b.resets < MAX_LOCK_RESETS) + u8::from(b.total < 31 && raw)
                    }
                }
            };
            i16::MIN + 128 * i16::from(b.safe) + i16::from(cost)
        } else if b.safe > 1 {
            i16::from(b.low) * 2 - i16::from(b.turns == 63 && b.resets == MAX_LOCK_RESETS)
        } else if b.safe == 1 && matches!(self.trial, Trial::Uncharged) {
            // On a raw approach prioritize the double probe, then
            // immunity to preserve it. After a slam a slower climb
            // can still land alive where a faster one overruns.
            let extra = if raw {
                2 * u8::from(b.phase() < Body::DOUBLE_PROBE) + u8::from(b.total < 31)
            } else {
                b.turns.saturating_sub(30)
            };
            i16::MIN + 1 + i16::from(extra)
        } else {
            i16::MIN + i16::from(b.safe)
        };
        (offset, rank)
    }

    fn offer(&mut self, graph: &Graph, node: Node, wait: bool) -> bool {
        let b = node.body;
        let Some(i) = graph.index_of(b) else {
            return false;
        };
        let (offset, rank) = self.class(b);
        let i = i + offset;
        let best = self.seen[i];
        if rank < best {
            self.seen[i] = rank;
            self.landings[i] = self.nodes.len();
            self.nodes.push(node);
        } else if rank == best && wait {
            // Waits seed the next wave before its taps run. Prefer the
            // farther landing at equal pressure, even after unlock.
            let prev = &mut self.nodes[self.landings[i]];
            if b.resets != prev.body.resets || f64::from_bits(b.y) <= f64::from_bits(prev.body.y) {
                return false;
            }
            *prev = node;
        } else {
            return false;
        }
        true
    }

    // Indexed taps in drive run after the last wait into this wave:
    // only an improvement of the rank can append a new witness.
    #[inline(always)]
    fn append(
        &mut self,
        vertex: usize,
        (offset, rank): (usize, i16),
        links: &mut Vec<Link>,
        via: Link,
        body: impl FnOnce() -> Body,
    ) {
        let best = &mut self.seen[vertex + offset];
        if rank < *best {
            *best = rank;
            self.nodes.push(Node {
                body: body(),
                link: links.len(),
            });
            links.push(via);
        }
    }

    // Graph::new appends successful turns after shifts, in angle order.
    // Consume those indices from the back but keep immediate's input order.
    // In-place turns share a rank and slot offset. Only materialize
    // a losing turn if a kick could change the phase used for ranking.
    #[inline(always)]
    fn taps(
        &mut self,
        graph: &Graph,
        v: &super::Vertex,
        search: &mut Search<'_>,
        tap: Node,
        now: Time,
        tap_class: (usize, i16),
    ) {
        use InputKey::*;
        let links = &mut search.links;
        let g = &mut search.scratch;
        let b = tap.body;
        let c = &v.controls;
        let mut edges = graph.exits(v).iter().rev();
        let mut target = |delta: u8| {
            c.turns[usize::from(delta - 1)]?;
            let &(to, edge) = edges.next().unwrap();
            Some((usize::from(to), edge, delta))
        };
        let square = b.pose.piece == crate::Piece::O;
        let ccw = if square { None } else { target(3) };
        let half = if square { None } else { target(2) };
        let cw = target(1);
        // A charged launch usually has all three counters capped.
        // Its taps can change the pose and Spin, but not the timer.
        let capped = b.turns == 63 && b.total == 31 && b.resets == MAX_LOCK_RESETS;
        let turned = if capped {
            b
        } else {
            b.load(g, now, false);
            g.count_turns(1);
            Body::read(g, b.held)
        };
        let class = if capped {
            tap_class
        } else {
            self.class(turned)
        };
        let phase_independent = matches!(self.trial, Trial::Single | Trial::Uncharged);
        for (target, key) in [(cw, RotateCw), (ccw, RotateCcw), (half, Rotate180)] {
            let Some((vertex, edge, delta)) = target else {
                continue;
            };
            let via = Link::new(tap.link, now, Action::Tap(key));
            let turn = || {
                let r = c.turn(b.pose, delta).unwrap();
                let y =
                    crate::realtime::turn_height(b.pose, f64::from_bits(b.y), b.total.into(), r);
                Body {
                    pose: r.state,
                    spin: r.spin,
                    y: y.to_bits(),
                    ..turned
                }
            };
            if matches!(edge, Edge::Turn) || phase_independent {
                self.append(vertex, class, links, via, turn);
            } else {
                let dest = turn();
                self.append(vertex, self.class(dest), links, via, || dest);
            }
        }

        let sides = [(-1, MoveLeft), (1, MoveRight)];
        let forced = g.is_20g(false);
        if !forced {
            let shifted = Body {
                turns: b.turns,
                total: b.total,
                spin: Spin::None,
                ..turned
            };
            let class = if capped { class } else { self.class(shifted) };
            for &(to, edge) in edges.clone().rev() {
                let vertex = usize::from(to);
                if !matches!(edge, Edge::Shift) {
                    continue;
                }
                let right = graph.vertices[vertex].pose.0.x > b.pose.x;
                let (dx, key) = sides[usize::from(right)];
                let via = Link::new(tap.link, now, Action::Tap(key));
                self.append(vertex, class, links, via, || Body {
                    pose: b.pose.offset(dx, 0),
                    ..shifted
                });
            }
        }
        if !g.is_20g(true) {
            return;
        }
        for &(to, edge) in edges.rev() {
            if !matches!(edge, Edge::Slam) {
                continue;
            }
            let vertex = usize::from(to);
            let rest = graph.vertices[vertex].pose.0;
            if !forced && rest.y == b.pose.y {
                continue;
            }
            let (dx, key) = sides[usize::from(rest.x > b.pose.x)];
            b.load(g, now, !forced);
            g.shift_motion(b.pose.offset(dx, 0), Some(rest.y));
            let dest = Body::read(g, b.held);
            let action = if forced {
                Action::Tap(key)
            } else {
                Action::Slam(key)
            };
            let via = Link::new(tap.link, now, action);
            self.append(vertex, self.class(dest), links, via, || dest);
        }
    }

    #[inline(always)]
    fn push(&mut self, graph: &Graph, links: &mut Vec<Link>, body: Body, via: Link) {
        let node = Node {
            body,
            link: links.len(),
        };
        if self.offer(graph, node, matches!(via.action, Action::Wait { .. })) {
            links.push(via);
        }
    }
}

impl Search<'_> {
    fn stack_top(&self) -> i8 {
        let board = self.initial.game.board();
        let rows = board
            .cols
            .iter()
            .fold(board.unknown_garbage_rows, |a, b| a | b);
        64 - rows.leading_zeros() as i8
    }

    fn high_safety(b: Body, top: i8) -> bool {
        b.safe != 0 && b.spin == Spin::None && b.pose.piece != crate::Piece::O && top > b.pose.y
    }

    // A rounded first step can reach a row just below 10G. Keep
    // integral starts on the raw tap path until a full probe fits.
    fn fast_safety(&self, b: Body, top: i8) -> bool {
        b.held
            && Self::high_safety(b, top)
            && (self.initial.gravity >= 10.
                || f64::from_bits(b.y).fract() != 0.
                    && super::minimum_probe(self.initial.gravity, 0)
                        >= 1. - 0.5001 / f64::from(ROW))
            && self.initial.gravity <= 400.
    }

    fn partial_trial(&self, b: Body, top: i8) -> bool {
        // On the first positive cut both branches can settle a
        // witnessed lock immediately, even with Hold still available.
        (b.held || b.safe == 1)
            && Self::high_safety(b, top)
            && self.initial.is_20g(true)
            && self.initial.gravity < 10.
            // In the raw upper band a slam can spend the opening
            // charge on a new low. Try the actual taps at unlock
            // even when a pair from .1 falls short.
            && (super::kick_crosses(self.initial.gravity) || super::charged_rim(b))
    }

    // At the first positive cut either a natural lock or hard drop
    // settles its key. Leave later prices and every miss untouched.
    pub(in super::super) fn unlock_trial(&mut self, root: Node, graph: &Graph) {
        let top = self.stack_top();
        if !self.partial_trial(root.body, top) {
            return;
        }
        let goals = self.possible.iter().map(|&key| (key, 1)).collect();
        let mark = self.links.len();
        self.drive(root, graph, &goals, 1, 0, Trial::Single);
        self.links.truncate(mark);
        self.scratch.gravity = self.initial.gravity;
    }

    // Two matching quarters and a half turn restore the orientation.
    // Only keep actual kicks ending on the requested row and phase.
    fn turn_triple(&mut self, node: Node, now: Time, lift: u8) -> Option<Node> {
        let b = node.body;
        let r = b.pose.rot;
        let g = &mut self.scratch;
        for [first, second] in [[1, 3], [3, 1], [2, 3], [2, 1], [1, 2], [3, 2]] {
            let a = (r + first) % 4;
            let c = (r + second) % 4;
            b.load(g, now, false);
            if g.rotate_to(a, None)
                && g.rotate_to(c, None)
                && g.rotate_to(r, None)
                && g.game.active() == b.pose.offset(0, lift as i8)
                && g.falling_y == f64::from_bits(b.y) - f64::from(lift)
            {
                let mut link = node.link;
                for (from, to) in [(r, a), (a, c), (c, r)] {
                    let tap = Action::Tap(rotation_key(from, to));
                    self.links.push(Link::new(link, now, tap));
                    link = self.links.len() - 1;
                }
                return Some(Node {
                    body: Body::read(g, b.held),
                    link,
                });
            }
        }
        None
    }

    // A whole slam can round the same microcell to a larger raw
    // fraction on a different row. Try climbing back only if that
    // changes the following partial step.
    fn realign(&mut self, node: Node, now: Time, c: &super::Controls, step: f64) -> Option<Node> {
        use crate::realtime::free_fall_y;
        let b = node.body;
        let y = f64::from_bits(b.y);
        let room = f64::from(c.clearance);
        let aligned = free_fall_y(y, room) - room;
        if free_fall_y(aligned, step) <= free_fall_y(y, step) {
            return None;
        }
        let i = c.sides.iter().position(Option::is_some)?;
        let keys = [InputKey::MoveLeft, InputKey::MoveRight];
        let g = &mut self.scratch;
        b.load(g, now, false);
        g.shift_motion(b.pose.offset([-1, 1][i], 0), None);
        g.soft_drop_held = true;
        g.shift_motion(b.pose, Some(b.pose.y - c.clearance as i8));
        let body = Body::read(g, b.held);
        let mut link = node.link;
        for action in [Action::Tap(keys[i]), Action::Slam(keys[1 - i])] {
            self.links.push(Link::new(link, now, action));
            link = self.links.len() - 1;
        }
        self.turn_triple(Node { body, link }, now, c.clearance)
    }

    fn drive(
        &mut self,
        root: Node,
        graph: &Graph,
        goals: &Rows<Target, u8>,
        end: u8,
        slam_at: u8,
        opening: Trial,
    ) {
        let top = self.stack_top();
        let forced = self.initial.gravity >= 20.;
        self.possible.extend(goals.keys().copied());
        let Some(last) = goals.values().copied().filter(|&b| b <= end).max() else {
            return;
        };
        // When optional slams price all exits at one beat, there
        // is no later opening left to prepare a flight for.
        let end = if !forced && slam_at == 0 && last == 1 {
            last
        } else {
            last.max(root.body.safe.min(end))
        };
        // Use the effective window for a two-beat unlock. Earlier in
        // the gravity curve a .1 kick needs another boost pair to cross
        // a row: retain the slower approach there even on longer trials.
        let whole = self.fast_safety(root.body, top);
        let high = whole
            || self.partial_trial(root.body, top)
                && (root.body.safe == 1
                    || root.body.safe == 2 && end == 2
                    || self.initial.gravity < 9.);
        let fast = high && (forced || root.body.safe <= 2 && end >= root.body.safe);
        let single = high && !whole && root.body.safe == 1;
        let trial = if forced {
            Trial::Moving(crate::realtime::free_fall_y(f64::from_bits(root.body.y), 1.).fract())
        } else if high && end >= 2 && (root.body.safe > 2 || !self.initial.is_20g(true) || end >= 3)
        {
            // The slow cut needs a one-row opening in midair.
            Trial::Coast(2. - self.initial.gravity / 10. - 0.0000001)
        } else if fast {
            Trial::Uncharged
        } else {
            opening
        };
        let precursor = single
            && !root.body.regular()
            && (0.5..Body::DOUBLE_PROBE).contains(&root.body.phase());
        let split = slam_at == 0
            && (precursor
                || (root.body.safe > 1 || fast) && root.body.phase() >= Body::DOUBLE_PROBE);
        let mut wave = Wave::new(graph.len(), split, trial);
        let mut after = Wave::new(graph.len(), split, trial);
        let mut prior = vec![i16::MAX; wave.seen.len()];
        let mut heights = vec![0.; wave.seen.len()];
        self.links.reserve(graph.len());
        let mut gravity = self.initial.gravity;
        let start = self.initial.now;
        let time = |t: u8| Time::from_ticks(start.ticks() + u64::from(t) * 5);
        wave.offer(graph, root, false);
        let mut idle = Some(root);
        let mut remaining = [0usize; 2];
        for (&(held, _), &beat) in goals {
            if beat <= end {
                remaining[held as usize] += 1;
            }
        }
        // All plain poses on a ray share their support's price. None
        // is unqueried; LATE also retires a settled target. The pending
        // set only shrinks during drive, even across different cuts.
        let mut prices = vec![None; graph.len()];
        let mut deferred = std::collections::BinaryHeap::new();
        for t in 0..=end {
            if t == end && t < root.body.safe {
                break;
            }
            let now = time(t);
            if t != 0 && now.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut gravity, now.logic_frame_floor());
            }
            self.scratch.gravity = gravity;
            // At unlock the idle path can hard drop every open column
            // with no charge. Reserve long tapes for the actual tucks.
            if t == root.body.safe
                && t != 0
                && t < slam_at
                && let Some(node) = idle
                && node.body.regular()
                && node.body.pose.y > top
            {
                self.instant(node, Some(graph), None);
                if self.possible.is_empty() {
                    return;
                }
                remaining = [0; 2];
                for target in &self.possible {
                    if goals[target] <= end {
                        remaining[target.0 as usize] += 1;
                    }
                }
            }
            let mut swap = self
                .swap
                .filter(|_| t == 0 || t == root.body.safe || t == slam_at);
            if t < root.body.safe
                && t < end
                && let Some(previous) = idle.take()
            {
                let next = time(t + 1);
                let g = &mut self.scratch;
                previous.body.load(g, now, false);
                let via = Link::new(previous.link, next, Action::Wait { soft: false });
                if !g.advance_motion(next, None) {
                    let b = Body::read(g, root.body.held);
                    if t + 1 == root.body.safe || t + 1 == slam_at {
                        after.push(graph, &mut self.links, b, via);
                        idle = after.nodes.first().copied();
                    } else {
                        idle = Some(Node {
                            body: b,
                            link: self.links.len(),
                        });
                        self.links.push(via);
                    }
                }
            }
            // Charge up to the old record to preserve the timer. At the
            // record itself try the last boost that stays on the original
            // one-beat landing row, before full speed skips an entrance.
            let b = root.body;
            if t == 0
                && end > 1
                && b.safe > 1
                && b.turns < 63
                && self.initial.timing.sdf != 41
                && (b.pose.y == b.low && b.total > 30
                    || b.pose.y > b.low
                        && b.resets + 1 >= MAX_LOCK_RESETS
                        && !b.timer_cold(b.safe.into()))
            {
                let soft = (gravity * 0.1).max(0.05) * f64::from(self.initial.handling.sdf);
                for (base, down) in [(soft, true), (gravity * 0.1, false)] {
                    let mut aim = b;
                    if b.pose.y == b.low {
                        let travel = base + 0.05 * f64::from(b.turns.saturating_sub(30));
                        let rows = (b.phase() + travel) as i8;
                        if rows == 0 {
                            continue;
                        }
                        aim.low -= rows;
                    }
                    let Some(limit) = aim.coast_cap(base) else {
                        continue;
                    };
                    let count = limit.saturating_sub(b.turns) & !1;
                    let mut parent = root.link;
                    let g = &mut self.scratch;
                    b.load(g, now, down);
                    if count > 0
                        && let Some([out, back]) =
                            graph.round_trip(b, &graph.vertices[0].controls, false)
                    {
                        let pair = [
                            rotation_key(b.pose.rot, out.state.rot),
                            rotation_key(out.state.rot, b.pose.rot),
                        ];
                        g.turn_motion(out);
                        g.turn_motion(back);
                        g.count_turns(count - 2);
                        parent = self.links.len();
                        self.links
                            .push(Link::new(root.link, now, Action::Charge(pair, count)));
                    }
                    if !g.advance_motion(time(1), None) {
                        after.push(
                            graph,
                            &mut self.links,
                            Body::read(g, b.held),
                            Link::new(parent, time(1), Action::Wait { soft: down }),
                        );
                    }
                }
            }
            let speed = (gravity / 10.).max(0.05) * f64::from(self.initial.handling.sdf) + 1.650004;
            let runway = t + 1 < end && t + 1 < slam_at && self.initial.timing.sdf != 41;
            // Same-cut slams can lower the record one row at a time.
            // Keep the short first route to each pose and let the deepest
            // record spread before repeating the closure for intermediate
            // lows. A disconnected improvement keeps its own queue entry.
            let by_record =
                high && slam_at == 0 && t + 1 < root.body.safe && !matches!(trial, Trial::Coast(_));
            let mut lowest = root.body.low;
            let mut head = 0;
            // The fastest live charge only depends on the whole probes
            // available at this cut, irrespective of the launch column.
            let mut live_limits = [None; 1 + u8::MAX as usize];
            let step = super::flight(now.ticks(), gravity, 1);
            let align = t == 0
                && matches!(trial, Trial::Coast(_))
                && slam_at == 0
                && step(0) < 1.
                && ((step(0) * f64::from(ROW)).fract() - 0.5).abs() <= 0.0001;
            // At unit gravity the unboosted distance is advance_motion's
            // exact frame span. All one-beat launches release horizontal
            // repeats and load their own clock, so only gravity runs here.
            let span = super::flight(now.ticks(), 1., 1)(0);
            let rates = self.initial.fall_rates(gravity, span);
            // Leave the ordinary natural and soft trials alone when
            // their landings are no more than two rows apart.
            let wide = runway && rates[1] - rates[0] > 2.;
            while head < wave.nodes.len() || !deferred.is_empty() {
                let replay = head == wave.nodes.len();
                let index = if replay {
                    let std::cmp::Reverse((_, i)) = deferred.pop().unwrap();
                    i
                } else {
                    head += 1;
                    head - 1
                };
                let node = wave.nodes[index];
                let b = node.body;
                if remaining[b.held as usize] == 0 && (b.held || swap.is_none()) {
                    continue;
                }
                let slot = graph.index_of(b).unwrap();
                // Avoid repeating a tap closure at each cut. Before unlock,
                // a farther phase can still reach a fresh pocket. This only
                // selects trial flights: every miss keeps its opening price.
                let (offset, rank) = wave.class(b);
                let y = f64::from_bits(b.y);
                // On integral heights the client admits row 39. Near
                // the ceiling a rotation or Spin test can consult it.
                // Try normalized witnesses first, retaining exact search.
                if high && y <= 2. && y.fract() == 0. {
                    continue;
                }
                let visit = slot + offset;
                let coasting = wave.coasting(b);
                // A cheaper climb can supersede this trial in the queue.
                if (replay || coasting) && rank > wave.seen[visit] {
                    continue;
                }
                let best = prior[visit];
                if t != slam_at
                    && (rank > best || rank == best && (b.safe == 0 || y <= heights[visit]))
                {
                    continue;
                }
                // A row improves the rank by two, a capped charge by
                // only one. Keep same-record charges in the FIFO.
                lowest = lowest.min(b.low);
                if by_record
                    && !replay
                    && b.low > lowest
                    && best != i16::MAX
                    && best > 2 * i16::from(b.low)
                {
                    deferred.push(std::cmp::Reverse((b.low, index)));
                    continue;
                }
                prior[visit] = rank;
                heights[visit] = y;
                let v = &graph.vertices[slot];
                let c = &v.controls;
                let room = c.clearance;
                let regular = b.regular();
                let support = || graph.below(v).last().copied().unwrap_or(slot);
                // A raw probe over one free row can stall. Hard drop
                // preserves Spin, so keep a restored airborne Spin
                // separate from the plain pose on its support.
                if b.safe == 0 && (regular || room != 1) {
                    let j = if b.spin == Spin::None {
                        support()
                    } else {
                        slot
                    };
                    if prices[j].replace(LATE) != Some(LATE) && self.possible.contains(&v.target) {
                        self.drop(now, node, Some(room));
                        self.possible.remove(&v.target);
                        remaining[b.held as usize] -= 1;
                        if remaining == [0, 0] {
                            return;
                        }
                    }
                }
                let steps = if regular {
                    Some(room)
                } else {
                    graph.double_probe(b).and_then(|p| p.steps)
                };
                let setup = match trial {
                    Trial::Coast(limit) if t + 1 < end && (t == 0 || b.safe > 1) => Some(limit),
                    _ => None,
                };
                // Only the lowered kick test needs different controls.
                // The whole-step probe is independent of the tap row.
                let lowered = f64::from_bits(b.y).fract() == 0. && b.total <= 30;
                let glide = setup.is_some() || coasting;
                // Approaching the stack, align before charging: the next
                // column may need a slower exit. At unlock an uncapped
                // arrival can also survive contact for a final tap.
                let approach = wide
                    && b.pose.y > top
                    && regular
                    && !fast
                    && !glide
                    && b.turns < 63
                    && f64::from(room) <= 2. * speed;
                let tap_charge = (b.safe > 1 || b.safe == 1 && b.resets == MAX_LOCK_RESETS)
                    && !lowered
                    && !fast
                    && !glide
                    && !approach;
                let pressure = (matches!(trial, Trial::Uncharged) || glide)
                    && b.safe > 1
                    && b.resets < MAX_LOCK_RESETS;
                // Earn immunity before the first kick can replace
                // a raw boundary phase with .1.
                let raw_charge =
                    single && split && !regular && b.total < 31 && (precursor || b.turns > 30);
                let try_charge = pressure || raw_charge || glide && b.total < 31;
                let mut landing = |lo, hi, possible: &VisitSet<Target>| {
                    let j = support();
                    let target = graph.vertices[j].target;
                    let price = prices[j]
                        .get_or_insert_with(|| goals.get(&target).copied().unwrap_or(LATE));
                    if !(lo..=hi).contains(price) {
                        return None;
                    }
                    if !possible.contains(&target) {
                        *price = LATE;
                        return None;
                    }
                    Some(*price)
                };
                // After a fresh landing, spend a spare safety step on
                // support before climbing back to the aperture.
                let idle_contact =
                    coasting && room == 0 && b.safe > 1 && t + 1 < end && b.resets == 0;
                // Check for a useful wait before building a charge that
                // neither a tap nor a remaining lock can consume.
                let lock_only = room == 0 || t + 1 == end && b.safe > 1 && regular;
                let wait = t < end
                    && (!lock_only || idle_contact || landing(0, t + 1, &self.possible).is_some());
                // If a fresh kick would lose the next one-row coast,
                // earn immunity within the pairs used to cap pressure.
                // At the cap one pair can still change the kick test.
                let reset_turns = (MAX_LOCK_RESETS - b.resets).max(2).next_multiple_of(2);
                let protect = t == 0
                    && setup.is_some()
                    && !fast
                    && regular
                    && b.total < 31
                    && b.total + reset_turns >= 31
                    && step(0) + 0.1 < 1. - 0.5001 / f64::from(ROW)
                    && step(0) + b.phase() >= 1.;
                let mut tap = node;
                let mut launch = node;
                let mut live = None;
                let mut short = None;
                if t < end
                    && (wait || tap_charge || try_charge)
                    && (room != 0 && b.turns < 63
                        || b.resets < MAX_LOCK_RESETS
                        || protect
                        || raw_charge)
                    && let Some([out, back]) =
                        graph.round_trip(b, c, regular || forced && b.total == 31)
                {
                    let mut charge = |turns| {
                        let g = &mut self.scratch;
                        b.load(g, now, false);
                        // The pair returns on the same row. Only a fresh
                        // kick can leave a different fractional height.
                        if out.test == 1 || b.total == 31 {
                            g.count_turns(turns);
                            g.spin = back.spin;
                        } else {
                            g.turn_motion(out);
                            g.turn_motion(back);
                            g.count_turns(turns - 2);
                        }
                        let pair = [
                            rotation_key(b.pose.rot, out.state.rot),
                            rotation_key(out.state.rot, b.pose.rot),
                        ];
                        let link = self.links.len();
                        self.links
                            .push(Link::new(node.link, now, Action::Charge(pair, turns)));
                        Node {
                            body: Body::read(g, b.held),
                            link,
                        }
                    };
                    // Restored speed can saturate before kick immunity.
                    // Keep turning in place until the raw launch has both.
                    let mut turns = (63 - b.turns).max(reset_turns);
                    if raw_charge {
                        turns = turns.max(31 - b.total);
                    }
                    let turns = turns.next_multiple_of(2);
                    launch = charge(turns);
                    // Twenty turns buy one row per beat. Try the pair
                    // nearest one row short of full speed, preserving
                    // the departure phase for a sideways exit.
                    const SHORT: u8 = 63 - 20;
                    const WHOLE: u8 = 30 + 20;
                    if approach
                        && b.turns < SHORT
                        && (b.total == 31 || out.test == 1)
                        && f64::from(room) + 1. >= speed
                    {
                        short = Some(charge((SHORT - b.turns).next_multiple_of(2)));
                    } else if node.link == root.link
                        && matches!(opening, Trial::Moving(_))
                        && !lowered
                        && b.turns + 2 <= WHOLE
                    {
                        // Seed the slow approach once, with the largest
                        // pair boost that adds at most one whole row.
                        short = Some(charge((WHOLE - b.turns) & !1));
                    }
                    if protect && launch.body.y == b.y {
                        let need = (31 - b.total).next_multiple_of(2);
                        tap = if need == turns { launch } else { charge(need) };
                    }
                    if let Some(limit) = setup
                        && room >= 2
                        && (b.total == 31 || out.test == 1)
                        && regular
                    {
                        // Build a small remainder before climbing.
                        // Use the slowest pair on the last landing
                        // row that still leaves a one-row exit.
                        let capped = step(63).min(f64::from(room));
                        let gate = (b.phase() + capped).floor();
                        let fits = |&k: &u8| {
                            let travel = step(k);
                            travel <= capped
                                && (gate..gate + limit).contains(&(b.phase() + travel + 0.0000005))
                        };
                        if let Some(k) = (b.turns..63).step_by(2).find(fits)
                            && k > b.turns
                        {
                            live = Some(charge(k - b.turns));
                        }
                    }
                    // Brake on the last free row of a coast too. If
                    // only the last live speed crosses the row, a pair
                    // of turns may miss it by exactly one turn.
                    let brake = setup.is_some() && room == 1 && coasting;
                    if wait && live.is_none() && (fast && room != 0 || brake) {
                        let rows = usize::from(steps.unwrap_or(room));
                        if let Some(limit) =
                            *live_limits[rows].get_or_insert_with(|| last_live(rows, &step))
                            && limit < 63
                            && limit >= b.turns
                        {
                            let extra = (limit - b.turns) & !1;
                            live = Some(if extra == 0 { node } else { charge(extra) });
                            // At a half-microcell tie, subtracting the
                            // row before rounding can change the landing.
                            let crosses =
                                |turns| crate::realtime::free_fall_y(y, step(turns)) > y.ceil();
                            if brake
                                && regular
                                && extra >= 2
                                && b.turns + extra < limit
                                && !crosses(limit - 1)
                                && crosses(limit)
                            {
                                let base = if extra == 2 { node } else { charge(extra - 2) };
                                live = self.turn_triple(base, now, 0).or(live);
                            }
                        } else if single
                            && regular
                            && b.phase() + step(b.turns) < 1.
                            && b.phase() + step(63) < f64::from(room)
                            && let Some(first) = (31..63).find(|&k| step(k) >= 1.)
                        {
                            // At unlock, the inherited step misses row one
                            // and the full charge flies past it in midair.
                            // Try the first whole-step pair as well.
                            let probe = charge((first - b.turns).next_multiple_of(2));
                            let g = &mut self.scratch;
                            probe.body.load(g, now, false);
                            let next = time(t + 1);
                            if !g.advance_motion(next, steps) {
                                let via = Link::new(probe.link, next, Action::Wait { soft: false });
                                after.push(graph, &mut self.links, Body::read(g, b.held), via);
                            }
                        }
                    }
                }
                let offer = if b.held { None } else { swap.take() };
                if tap_charge {
                    tap = launch;
                }
                if try_charge && launch.link != tap.link {
                    wave.offer(graph, launch, false);
                }
                let mut class = (offset, rank);
                if tap.link != node.link {
                    class = wave.class(tap.body);
                    if b.safe > 1 {
                        wave.seen[visit] = wave.seen[visit].min(class.1);
                    }
                }
                // Carry a straight flight through empty rows. With the
                // record inside the stack a regular flight won't reset
                // charge here, even if it carries a hot timer.
                let open = runway
                    && b.safe > 1
                    && b.pose.y - top > speed.ceil() as i8
                    && if b.low <= top {
                        regular
                    } else {
                        !lowered && b.timer_cold(b.safe.into())
                    };
                // Before slams activate, even a raw height uses the
                // graph's taps unless the kick test starts one row lower.
                if !open && offer.is_none() && (regular || !lowered && t < slam_at) {
                    wave.taps(graph, v, self, tap, now, class);
                } else if !open || offer.is_some() {
                    immediate(
                        &mut self.scratch,
                        now,
                        tap.body,
                        offer,
                        (!lowered).then_some(c),
                        |body, action| {
                            if open && body.held == b.held {
                                return;
                            }
                            wave.push(
                                graph,
                                &mut self.links,
                                body,
                                Link::new(
                                    if body.held != b.held {
                                        node.link
                                    } else {
                                        tap.link
                                    },
                                    now,
                                    action,
                                ),
                            );
                        },
                    );
                }
                if !wait {
                    continue;
                }
                if room == 0
                    && gravity < 20.
                    && b.spin == Spin::None
                    && b.resets < MAX_LOCK_RESETS
                    && let Some(i) = c.sides.iter().position(Option::is_some)
                {
                    let keys = [InputKey::MoveLeft, InputKey::MoveRight];
                    let pair = [keys[i], keys[1 - i]];
                    let turns = (MAX_LOCK_RESETS - b.resets).next_multiple_of(2);
                    launch = Node {
                        body: Body {
                            resets: MAX_LOCK_RESETS,
                            ..b
                        },
                        link: self.links.len(),
                    };
                    self.links
                        .push(Link::new(node.link, now, Action::Charge(pair, turns)));
                }
                // A soft drop may be unable to stop above an entrance.
                // Keep a charged flight at the natural rate as well.
                let coast = if b.safe > 1 && !launch.body.timer_cold(b.safe.into()) {
                    let gap = height_origin(b.pose.piece)
                        - f64::from(b.low)
                        - f64::from_bits(launch.body.y);
                    gap <= speed
                        && gap + 0.000004
                            >= gravity * 0.1
                                + 0.05 * f64::from(launch.body.turns.saturating_sub(30))
                } else {
                    false
                };
                let slow = if align && coasting && regular && room > 1 && b.turns + 3 <= 30 {
                    self.realign(node, now, c, step(0)).unwrap_or(node)
                } else {
                    node
                };
                let next = time(t + 1);
                // Already on support, the cap forces a lock. From a
                // regular height an overrun does too, unless a new low
                // will clear the cap. Use the same strict test as gravity.
                let rest = b.pose.offset(0, -(room as i8));
                let terminal = |src: Body, soft: bool| {
                    let boost = 0.5 * span * f64::from(src.turns.saturating_sub(30));
                    regular
                        && src.resets == MAX_LOCK_RESETS
                        && (room == 0
                            || rest.y >= src.low && rates[soft as usize] + boost > f64::from(room))
                };
                let mut fly = |src: Node, soft| {
                    if terminal(src.body, soft) {
                        return;
                    }
                    let g = &mut self.scratch;
                    src.body.load(g, now, soft);
                    if !g.process_gravity(span, steps) {
                        after.push(
                            graph,
                            &mut self.links,
                            Body::read(g, b.held),
                            Link::new(src.link, next, Action::Wait { soft }),
                        );
                    }
                };
                // The inherited rate can fit a gap that full charge skips.
                // Keep it at launch and while a partial boost survives.
                let inherited = t + 1 < end
                    && room > 0
                    && self.initial.timing.sdf != 41
                    && launch.link != node.link
                    && b.turns < 63
                    && (t == 0 || b.turns > 30);
                if inherited {
                    fly(node, true);
                }
                if let Some(short) = short {
                    fly(short, true);
                }
                if idle_contact
                    || (fast || glide)
                        && room > 0
                        && launch.link != node.link
                        && (!forced || b.resets < MAX_LOCK_RESETS)
                {
                    fly(slow, false);
                }
                // Brake one cut before impact so the next charged soft
                // beat can still reach the opening above support.
                if room > 0
                    && (t + 1 < end || b.safe <= 1)
                    && (self.initial.timing.sdf == 41
                        || self.initial.handling.sdf as f64 * gravity >= 20.
                        || f64::from(room) <= 2. * speed
                        || coast)
                {
                    fly(live.unwrap_or(launch), false);
                }
                let g = &mut self.scratch;
                let mut via = Link::new(launch.link, next, Action::Wait { soft: true });
                let direct = terminal(launch.body, true);
                let mut locked = direct || {
                    launch.body.load(g, now, true);
                    g.process_gravity(span, steps)
                };
                if !locked {
                    if t + 1 == end && b.safe > 1 {
                        continue;
                    }
                    after.push(graph, &mut self.links, Body::read(g, b.held), via);
                    if t + 2 >= root.body.safe || t + 1 >= end {
                        continue;
                    }
                    // A coast has no taps to rebuild pressure. With a
                    // cold timer it must start capped and touch support
                    // without setting a new low, even across a frame end.
                    if regular
                        && (launch.body.resets < MAX_LOCK_RESETS || rest.y < b.low)
                        && b.timer_cold(b.safe.into())
                    {
                        continue;
                    }
                    let Some(at) = landing(t + 2, end.min(root.body.safe - 1), &self.possible)
                    else {
                        continue;
                    };
                    // A single soft drop can coast through the next frame
                    // after a new low, keeping the old timer. Only the
                    // frame boundary splits its distance.
                    let finish = time(at);
                    let boundary = now.ticks().saturating_add(50 - now.ticks() % 50);
                    // Charging can erase the very delay this wait needs.
                    if !b.timer_cold(usize::from(at - t)) && launch.body.locking == 0 {
                        launch = node;
                        via.parent = node.link;
                    }
                    launch.body.load(g, now, true);
                    via.at = finish;
                    if finish.ticks() <= boundary {
                        locked = g.advance_motion(finish, steps);
                    } else if !g.advance_motion(Time::from_ticks(boundary), steps) {
                        crate::rules::finish_gravity_frame(&mut g.gravity, boundary / 50);
                        locked = g.advance_motion(finish, None);
                        g.gravity = gravity;
                    }
                }
                if locked {
                    let (p, spin) = if direct {
                        let spin = if room == 0 {
                            launch.body.spin
                        } else {
                            Spin::None
                        };
                        (rest, spin)
                    } else {
                        (g.game.active(), g.spin)
                    };
                    // A capped arrival can lock on support where the
                    // uncharged flight survives to take another tap.
                    if !inherited
                        && (t + 1 < end || b.safe <= 1)
                        && room > 0
                        && b.resets < MAX_LOCK_RESETS
                        && node.link != launch.link
                    {
                        b.load(g, now, true);
                        if !g.advance_motion(next, steps) {
                            after.push(
                                graph,
                                &mut self.links,
                                Body::read(g, b.held),
                                Link::new(node.link, next, Action::Wait { soft: true }),
                            );
                        }
                    }
                    // The direct crossing locks the plain support.
                    // The uncapped alternative above is still live.
                    if direct && room > 0 {
                        if prices[support()].replace(LATE) == Some(LATE) {
                            continue;
                        }
                        // If the original rate also overran, both paths
                        // cleared Spin and locked on the same support.
                        if launch.link != node.link && terminal(b, true) {
                            via.parent = node.link;
                        }
                    }
                    let pending = self.possible.len();
                    let link = self.links.len();
                    self.links.push(via);
                    self.record(p, spin, b.held, link, false);
                    self.links.pop();
                    if self.possible.len() < pending {
                        remaining[b.held as usize] -= 1;
                        if remaining == [0, 0] {
                            return;
                        }
                    }
                }
            }
            wave.nodes.clear();
            wave.seen.fill(i16::MAX);
            std::mem::swap(&mut wave, &mut after);
        }
    }

    // When at most one airborne one-row descent fits the whole horizon,
    // bound its step. At a half-microcell tie shaft_exits tests each row.
    fn shaft_step(&self, b: Body, end: u8) -> Option<f64> {
        let g = self.initial;
        // Hold or a lowered kick can seed a separate tap component.
        if end == 0
            || !b.held
            || b.spin != Spin::None
            || b.safe == 0 && (g.timing.sdf == 41 || !g.is_20g(true))
            || g.gravity <= 19.5
            || b.total <= 30 && g.falling_y.fract() == 0.
        {
            return None;
        }
        let unit = f64::from(ROW);
        // The last beat of a short crossing must be natural: soft
        // drop already travels at least two rows before any boost.
        let shortfall = (2. - g.gravity / 10.) * unit;
        // Infinite soft drop reaches support in whole steps. Optional
        // slams also cost only whole steps; their absence does not
        // change this bound on the drift of positive waits.
        let factor = if g.timing.sdf == 41 {
            1.
        } else {
            f64::from(g.handling.sdf)
        };
        let drift = (shortfall * factor).ceil() as u32 + 2;
        let total = drift * u32::from(end - 1) + shortfall.ceil() as u32 + 3;
        if total >= super::TURN_STEP {
            return None;
        }

        // Each moving beat adds an integral number of .05 rows minus
        // gravity's shortfall from 20G, scaled by SDF on soft drop.
        // A successful whole probe rounds the launch first. Charge,
        // shifts and whole-step slams preserve this grid; a fresh
        // kick restarts at .1, the upper end of a grid interval.
        // Up to 19.99999G every fractional flight retreats by at
        // least one microcell. A short crossing ends just below the
        // row boundary: the remaining drift cannot reach the previous
        // grid point. Once gravity exceeds that threshold the minimum
        // one-microcell phase alone forces two rows.
        let phase = (b.phase() * unit + 0.5001) as u32;
        if b.regular() && (1..ROW).contains(&phase) {
            if (phase - 1) % super::TURN_STEP > total {
                return Some(2.);
            }
            // Just beyond a grid point, even the smallest retreat
            // can pass it. The first wait then starts too far above
            // zero, and no later wait can reach another grid point.
            let mut clock = g.clock();
            clock.advance(u16::from(end - 1));
            let retreat = ((2. - clock.gravity / 10.) * unit + 0.4999) as u32;
            if phase > super::TURN_STEP && phase % super::TURN_STEP < retreat {
                return Some(2.);
            }
        }
        Some(super::minimum_probe(g.gravity, 0))
    }

    // A first-beat lock can also be an entrance to several higher
    // signatures. Climb uncharged, brake at that support, then try one
    // final tap. Every miss keeps its original price for exact search.
    fn contact_trial(&mut self, root: Node, graph: &Graph, goals: &Rows<Target, u8>, end: u8) {
        let opening = Time::from_ticks(self.initial.now.ticks() + 5);
        let mut entry = vec![false; graph.len()];
        for v in &graph.vertices {
            if v.pose.0.y - v.controls.clearance as i8 > root.body.pose.y
                && self.possible.contains(&v.target)
                && (2..=end).contains(&goals[&v.target])
            {
                for &(i, _) in graph.incoming(v) {
                    let i = usize::from(i);
                    let from = &graph.vertices[i];
                    entry[i] = from.below.is_empty()
                        && from.above().next().is_some()
                        && self
                            .locks
                            .get(&from.target)
                            .is_some_and(|l| l.at == opening);
                }
            }
        }
        if !entry.contains(&true) {
            return;
        }
        let pending = self.possible.len();
        let mut seed = Some(root);
        let whole = crate::realtime::free_fall_y(self.initial.falling_y, 1.);
        let adjust = whole.fract() + self.initial.gravity * 0.1 < 1.;
        let mut clock = self.initial.clock();
        let coast = Action::Wait { soft: false };
        for t in 2..=end {
            let Some(start) = seed.take() else { break };
            let now = clock.now;
            let gravity = clock.gravity;
            clock.advance(1);
            let next = clock.now;
            let finish = Time::from_ticks(next.ticks() + 5);
            let step = super::flight(next.ticks(), clock.gravity, 1)(0);
            // Keep the least charge at any regular phase, distinct
            // from an intact double probe or a still-fresh kick.
            let mut wave = Wave::new(graph.len(), true, Trial::Coast(1.));
            wave.offer(graph, start, false);
            let mut head = 0;
            while let Some(&node) = wave.nodes.get(head) {
                head += 1;
                let b = node.body;
                let i = graph.index_of(b).unwrap();
                let y = f64::from_bits(b.y);
                let (offset, rank) = wave.class(b);
                if y <= 2. && y.fract() == 0. || rank > wave.seen[i + offset] {
                    continue;
                }
                let v = &graph.vertices[i];
                let via = self.links[node.link];
                let landed = via.at == next;
                let g = &mut self.scratch;
                g.gravity = if landed { clock.gravity } else { gravity };
                if landed && !matches!(via.action, Action::Wait { .. }) {
                    if !b.regular() || !self.possible.contains(&v.target) {
                        continue;
                    }
                    b.load(g, next, true);
                    if g.advance_motion(finish, None) {
                        let (p, spin) = (g.game.active(), g.spin);
                        let link = self.links.len();
                        let drop = Action::Wait { soft: true };
                        self.links.push(Link::new(node.link, finish, drop));
                        self.record(p, spin, b.held, link, false);
                        if self.possible.is_empty() {
                            return;
                        }
                    }
                    continue;
                }
                let lowered = y.fract() == 0. && b.total <= 30;
                let controls = (!lowered).then_some(&v.controls);
                immediate(g, via.at, b, None, controls, |body, action| {
                    let tap = Link::new(node.link, via.at, action);
                    wave.push(graph, &mut self.links, body, tap);
                });
                let Some(&bottom) = graph.below(v).last() else {
                    continue;
                };
                // If the rounded opening misses a row, a spare beat
                // can supply the fraction before climbing back up.
                if t < end && adjust && seed.is_none() {
                    b.load(g, now, false);
                    if !g.advance_motion(next, None) {
                        let body = Body::read(g, true);
                        if body.regular() && body.phase() + step >= 1. {
                            let link = self.links.len();
                            self.links.push(Link::new(node.link, next, coast));
                            seed = Some(Node { body, link });
                        }
                    }
                }
                if !entry[bottom] || !b.regular() {
                    continue;
                }
                let Some(limit) = last_live(v.below.len(), super::flight(now.ticks(), gravity, 1))
                else {
                    continue;
                };
                if b.turns > limit {
                    continue;
                }
                let mut parent = node.link;
                b.load(g, now, false);
                let extra = (limit - b.turns) & !1;
                if limit > 30
                    && extra > 0
                    && let Some([out, back]) = graph.round_trip(b, &v.controls, b.total == 31)
                {
                    g.turn_motion(out);
                    g.turn_motion(back);
                    g.count_turns(extra - 2);
                    let pair = [
                        rotation_key(b.pose.rot, out.state.rot),
                        rotation_key(out.state.rot, b.pose.rot),
                    ];
                    parent = self.links.len();
                    let charge = Action::Charge(pair, extra);
                    self.links.push(Link::new(node.link, now, charge));
                }
                if !g.advance_motion(next, None)
                    && g.game.active().y == graph.vertices[bottom].pose.0.y
                {
                    let wait = Link::new(parent, next, coast);
                    wave.push(graph, &mut self.links, Body::read(g, true), wait);
                }
            }
            if self.possible.len() < pending {
                return;
            }
        }
    }

    pub(in super::super) fn launch(
        &mut self,
        root: Node,
        entries: &mut VisitSet<super::Entrance>,
    ) -> Option<(Graph, Pending)> {
        let b = root.body;
        let g = self.initial;
        let length = (self.deadline - g.now).ticks() / 5;
        let forced = g.gravity >= 20.;
        if length == 0
            || forced && b.safe == 0
            || b.safe <= 1 && b.spin != Spin::None
            || self.ceiling.is_some()
        {
            return None;
        }
        let top = self.stack_top();
        let high = top + 2 > b.pose.y || self.swap.is_some_and(|p| top + 2 > p.y);
        // An elevated snapshot can still use the safety wave in open
        // air. All wall turns must have room at its actual height; a
        // replacement continues to enter at its own spawn.
        let spawn = b.pose.piece.spawn();
        if b.pose.y > spawn.y
            && (b.safe <= 1
                || high
                || (0..4).any(|rot| {
                    g.game.board().collides_active(&crate::PieceState {
                        y: b.pose.y,
                        rot,
                        ..spawn
                    })
                }))
        {
            return None;
        }
        let fast = self.fast_safety(b, top);
        let lowered = b.total <= 30 && g.falling_y.fract() == 0.;
        if forced && !fast {
            return None;
        }
        // One beat per row covers the opening flight. The exact search
        // owns any exits that still need a longer approach.
        let height = self.swap.map_or(b.pose.y, |p| p.y.max(b.pose.y));
        let end = length.min(u64::from(b.safe.max((height + 3) as u8))) as u8;
        // Direct columns may already have been emitted unless the
        // stack reaches above the active origin.
        let step = if !forced && top > b.pose.y {
            self.shaft_step(b, end)
        } else {
            None
        };
        if !fast && b.safe <= 1 && (high || b.regular()) && step.is_none() {
            return None;
        }
        let slam_at = g
            .clock()
            .first_slam(end.into(), g.handling)
            .map_or(LATE, |t| ((t - g.now).ticks() / 5) as u8);
        // On a high stack, project raw taps before building the graph.
        // Keep these exits apart from the unresolved launch prices.
        if high && !b.regular() {
            self.boundary_landings(root, false, entries);
        }
        let mut graph = Graph::new(g, entries, length);
        let (mut goals, opening) = if fast {
            // The lowered tests can enter a different tap component.
            // Populate the same seeds as the later exact preparation.
            if lowered {
                graph.prepare(self, entries, false);
            }
            let mut frame = graph.safety_prices(self, length);
            graph.lowered.clear();
            // On a longer embargo also enforce the inherited timer
            // and contact bounds. Keep stalled raw locks apart from
            // their ordinary support, just as in the exact search.
            if !forced && b.safe > 2 && (g.is_20g(true) || !b.regular()) {
                let (mut contacts, _) = graph.opening(self, b, end, slam_at, entries);
                contacts.retain(|key, at| {
                    if self.possible.contains(key) {
                        return true;
                    }
                    frame.get(key).is_some_and(|&price| {
                        *at = (*at).max(price);
                        true
                    })
                });
                (contacts, Trial::Single)
            } else {
                for &key in &self.possible {
                    frame.insert(key, 1);
                }
                (frame, Trial::Single)
            }
        } else {
            graph.opening(self, b, end, slam_at, entries)
        };
        if let Some(step) = step {
            // Grant every tap and every longer flight. Preserve raw
            // locks above support and later cuts beyond this horizon.
            let reachable = graph.shaft_exits(step, b.low);
            goals.retain(|key, beat| {
                if reachable.contains(key) || self.possible.contains(key) {
                    return true;
                }
                *beat = end + 1;
                length > u64::from(end)
            });
        }
        let raw = std::mem::take(&mut self.possible);
        if b.safe == 0 && step.is_some() {
            // The immediate closure also owns blocked raw hard drops.
            self.possible.extend(raw.iter().copied());
            self.possible.extend(goals.keys().copied());
            self.instant(root, Some(&graph), None);
            goals.retain(|key, _| !self.locks.contains_key(key));
            self.possible.clear();
        }
        if !goals.is_empty() {
            self.drive(root, &graph, &goals, end, slam_at, opening);
            // Try a shared contact only in the one-row window: a .1
            // kick can reach support, and base gravity need not overrun.
            let trial_end = end.min(b.safe.saturating_sub(1)).min(3);
            if b.held
                && trial_end >= 2
                && top > b.pose.y
                && slam_at == 0
                && g.gravity >= 9.
                && super::flight(g.now.ticks(), g.gravity, 1)(0) <= 1.
                && self.possible.len() > 1
                && self
                    .possible
                    .iter()
                    .any(|k| (2..=trial_end).contains(&goals[k]))
            {
                self.contact_trial(root, &graph, &goals, trial_end);
            }
            // A miss restarts the boundary tap closure at the original
            // clock, possibly before soft drop crossed 20G.
            self.scratch.gravity = self.initial.gravity;
        }
        self.links.truncate(1);
        let mut pending = Pending::new();
        // A later witness is still useful: only the earlier cuts
        // between the lower bound and this tape remain to be checked.
        for (target, beat) in goals {
            if self
                .locks
                .get(&target)
                .is_none_or(|lock| (lock.at - g.now).ticks() > u64::from(beat) * 5)
            {
                pending
                    .entry(u16::from(beat.max(1)))
                    .or_default()
                    .push(target);
            }
        }
        self.possible = raw;
        Some((graph, pending))
    }
}
