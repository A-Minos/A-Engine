//! The last positive segment has exactly one possible duration. Work back
//! from its exits with one bit per local rotation count. A forced contact
//! must itself score, even if the pose could turn into the target later.
use std::cell::{Cell, OnceCell};

use super::{Body, Edge, MAX_LOCK_RESETS, Need, VecDeque, expiring};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Turns {
    free: u64,
    spent: u64,
    expiring: u64,
    // A live arrival needs resets < budget or a record below its
    // current low. A new low can open the suffix even at the cap.
    budget: u8,
    recharge: i8,
}

impl Turns {
    const ANY: u8 = MAX_LOCK_RESETS + 1;
    const NONE: Self = Self {
        free: 0,
        spent: 0,
        expiring: 0,
        budget: 0,
        recharge: i8::MAX,
    };
    const ALL: Self = Self {
        free: !0,
        spent: !0,
        expiring: !0,
        budget: Self::ANY,
        recharge: i8::MAX,
    };

    fn mask(self, b: Body) -> u64 {
        if b.resets >= self.budget && b.low <= self.recharge {
            0
        } else if expiring(b.resets, f64::from_bits(b.locking)) {
            self.expiring
        } else if b.resets >= MAX_LOCK_RESETS {
            self.spent
        } else {
            self.free
        }
    }

    fn merge(&mut self, other: Self) -> bool {
        if other.free | other.spent | other.expiring == 0
            || other.budget == 0 && other.recharge == i8::MAX
        {
            return false;
        }
        let old = *self;
        self.budget = self.budget.max(other.budget);
        self.recharge = if self.budget == Self::ANY {
            i8::MAX
        } else {
            self.recharge.min(other.recharge)
        };
        self.free |= other.free;
        self.spent |= other.spent;
        self.expiring |= other.expiring;
        *self != old
    }

    // A fall can clear the counters here if a fresh arrival (zero
    // resets) can continue. A deeper record remains available too.
    fn record_limit(self, y: i8) -> i8 {
        if self.budget == 0 {
            self.recharge
        } else {
            self.recharge.min(y)
        }
    }

    fn before_turn(self) -> Self {
        // A turn from 63 stays at 63.
        let before = |m: u64| (m >> 1) | (m & (1 << 63));
        Self {
            free: before(self.free),
            spent: before(self.spent),
            expiring: before(self.expiring),
            ..self
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Travel {
    airborne: u64,
    contact: u64,
    no_excess: u64,
}

impl Travel {
    // One bit per charge; turns 0 through 30 share the base speed.
    fn add(ray: &mut [Self], boost: u32, least: f64, rows: usize) {
        let bits = if boost == 0 {
            (1 << 31) - 1
        } else {
            1 << (30 + boost)
        };
        for (n, t) in ray.iter_mut().enumerate().take(rows.saturating_add(1)) {
            t.contact |= bits;
            if least < (n + 1) as f64 {
                t.airborne |= bits;
            }
            if least <= n as f64 {
                t.no_excess |= bits;
            }
        }
    }
}

// At a narrow entrance the fastest *live* approach need not be the
// fastest one reaching the row. Keep three independent ways through:
// a slow enough charge, an unspent reset, or a new record en route.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Live {
    turns: u8,
    resets: u8,
    recharge: i8,
    // Exclusive phase ceiling after lifetime kick immunity. Zero
    // rules out the approach without a fresh kick.
    phase: u32,
}

impl Live {
    const NONE: Self = Self {
        turns: 0,
        resets: 0,
        recharge: i8::MAX,
        phase: 0,
    };
    const ALL: Self = Self {
        turns: 64,
        phase: super::ROW + 1,
        ..Self::NONE
    };

    fn merge(&mut self, alt: Self) -> bool {
        if alt.turns == 0 && alt.resets == 0 && alt.recharge == i8::MAX {
            return false;
        }
        let old = *self;
        self.phase = self.phase.max(alt.phase);
        self.turns = self.turns.max(alt.turns);
        if self.turns == 64 {
            self.resets = 0;
            self.recharge = i8::MAX;
        } else {
            self.resets = self.resets.max(alt.resets);
            self.recharge = self.recharge.min(alt.recharge);
        }
        *self != old
    }

    fn allows(self, b: Body, gate: Option<(u8, u32)>) -> bool {
        if b.turns >= self.turns && b.resets >= self.resets && b.low <= self.recharge {
            return false;
        }
        if b.total < 31 || !b.regular() || self == Self::ALL {
            return true;
        }
        let phase = b.phase() * f64::from(super::ROW);
        // If every entrance crosses one row in the air, all departures
        // have the same speed cap. Without a new low, every decrement
        // in that cap is a mandatory turn before crossing.
        if let Some((cap, room)) = gate
            && b.low <= self.recharge
            && self.turns < 64
        {
            let turns = b.turns + cap.saturating_sub(self.turns);
            let boost = u32::from(turns.saturating_sub(30)) * super::TURN_STEP;
            return phase + f64::from(boost) < f64::from(room);
        }
        phase < f64::from(self.phase)
    }

    fn before_tap(mut self, edge: Edge, from: &super::Vertex, y: i8) -> Self {
        if edge.resets(from, y) && (self.turns > 0 || self.resets > 0) {
            self.recharge = self.recharge.min(y);
        }
        self.resets = self.resets.saturating_sub(1);
        if matches!(edge, Edge::Turn | Edge::Kick) && self.turns < 64 {
            self.turns = self.turns.saturating_sub(1);
        }
        self
    }
}

struct Safety {
    layers: Vec<Vec<Live>>,
    gate: Option<(u8, u32)>,
    phase_locked: bool,
    micro: Option<Vec<Live>>,
}

#[derive(Default)]
pub(super) struct Gates {
    any: OnceCell<Vec<Turns>>,
    low: OnceCell<Vec<Turns>>,
    shaft: OnceCell<Option<(u64, u64)>>,
    safety: [OnceCell<Safety>; 3],
    visits: Cell<usize>,
}

impl super::Slice<'_> {
    pub(super) fn safety_live(&self, i: usize, b: Body, here: usize, cut: usize) -> bool {
        let g = self.game;
        if !(1..=3).contains(&cut) {
            return true;
        }
        // Until a raw integer kick regularizes the height, the lowered
        // tests need not belong to this graph. At a half-microcell tie
        // just below the double probe, all tests still use the pose row.
        if b.total <= 30 && !b.regular() && !(0.5..Body::DOUBLE_PROBE).contains(&b.phase()) {
            return true;
        }
        // A natural exit needs one more positive wait on its ray.
        // At unlock, the last tap and hard drop can share the cut.
        let end = cut - usize::from(cut < usize::from(g.safe_lock_steps));
        if here >= end {
            return true;
        }
        // Pay for a graph-wide pass only once enough approaches
        // have survived the cheap labels to fill the graph once.
        let visits = self.last.visits.get();
        if visits < self.graph.len() {
            self.last.visits.set(visits + 1);
            return true;
        }
        let Safety {
            layers,
            gate,
            phase_locked,
            micro,
        } = self.last.safety[cut - 1].get_or_init(|| self.safety_layers(end));
        // With no phase-changing approach, even a fresh kick to .1
        // is too high. A whole slam preserves the rounded fraction;
        // only a raw double probe can still wrap it to one microcell.
        if *phase_locked
            && layers[0][i] == Live::NONE
            && b.regular()
            && b.phase() >= 2. - g.gravity * 0.1 + 0.000005
        {
            return false;
        }
        if here == 0 && layers.len() > end + 1 && b.phase() >= Body::DOUBLE_PROBE {
            return layers[end + 1][i].allows(b, None);
        }
        let left = end - here;
        if left == 1
            && let Some(m) = micro
            && b.total > 30
            && b.phase() <= 0.0000011
        {
            return m[i].allows(b, None);
        }
        layers[left][i].allows(b, if left == 1 { *gate } else { None })
    }

    // On regular rows, integer shifts, kick resets and whole slams
    // are monotone in the absolute height. Keep their maximum at each
    // launch, including the rounding of any new record before it.
    fn opening_heights(&self) -> Vec<f64> {
        let graph = self.graph;
        let mut heights = vec![f64::NEG_INFINITY; graph.len()];
        let mut queue = VecDeque::from([0]);
        heights[0] = self.game.falling_y;
        while let Some(i) = queue.pop_front() {
            let v = &graph.vertices[i];
            let y = heights[i];
            for &(j, edge) in graph.exits(v) {
                let j = usize::from(j);
                let drop = f64::from(v.pose.0.y - graph.vertices[j].pose.0.y);
                let next = match edge {
                    Edge::Slam => crate::realtime::free_fall_y(y, drop),
                    Edge::Kick if self.game.total_rotations <= 30 => y.max(y.floor() + 0.1) + drop,
                    _ => y + drop,
                };
                if next > heights[j] {
                    heights[j] = next;
                    queue.push_back(j);
                }
            }
        }
        heights
    }

    // A slam below the old record clears local speed, not lifetime
    // turns. Count the cheapest tap path to each launch, with and
    // without such a slam. Grant every geometric slam even if its
    // first probe could stall; only the current branch can contribute.
    fn opening_age(&self) -> Vec<[u8; 2]> {
        let graph = self.graph;
        let mut age = vec![[31; 2]; graph.len()];
        age[0][0] = self.game.total_rotations as u8;
        let mut queue = VecDeque::from([(0, 0)]);
        while let Some((i, lane)) = queue.pop_front() {
            let v = &graph.vertices[i];
            for &(to, edge) in graph.exits(v) {
                if matches!(edge, Edge::Hold | Edge::HoldSlam) {
                    continue;
                }
                let j = usize::from(to);
                let next = lane | usize::from(edge.resets(v, graph.vertices[j].pose.0.y));
                let turn = matches!(edge, Edge::Turn | Edge::Kick);
                let cost = age[i][lane] + u8::from(turn);
                if cost < age[j][next] {
                    age[j][next] = cost;
                    if turn {
                        queue.push_back((j, next));
                    } else {
                        queue.push_front((j, next));
                    }
                }
            }
        }
        age
    }

    fn safety_layers(&self, cut: usize) -> Safety {
        let g = self.game;
        let graph = self.graph;
        // Until the first whole slam a double probe pays one fewer
        // step. Afterwards the rounded phase is one microcell, or .1
        // after a fresh kick. Keep separate launch labels for the two.
        let root = Body::read(g, true);
        let start = root.phase();
        let high = graph.boundary && start >= Body::DOUBLE_PROBE;
        let mut opening = if high { 0.00000151 } else { start + 0.00000251 };
        let first = super::flight(g.now.ticks(), g.gravity, 1);
        // Include half a microcell for endpoint rounding. Whole
        // translations of a .1 kick preserve the same microcell.
        const KICK: f64 = 0.1 + 0.5001 / super::ROW as f64;
        if g.total_rotations <= 30 {
            opening = opening.max(KICK);
        }
        // If a fresh kick is short, charge just enough to cross.
        // A suffix capped at this speed inherits at most that residue.
        let boosted = first(30) + KICK < 1.;
        let mut cap = 30;
        if cut == 2 && boosted {
            while first(cap) + opening < 1. {
                cap += 1;
            }
        }
        // Each lift costs a turn per two rows. A boosted fresh kick
        // also has to retain its opening charge: after a record the
        // next boost would already require 31 lifetime turns.
        let mut fresh_ceiling = i8::MIN;
        if g.total_rotations <= 30 {
            let mut fresh = 30 - g.total_rotations as u8;
            if boosted {
                fresh = if first(cap) + KICK < 1. {
                    0
                } else {
                    fresh.min(cap.saturating_sub(g.rotation_resets))
                };
            }
            fresh_ceiling = g.game.active().y + 2 * fresh as i8;
        }
        // Before a one-row entry the opening is either raw, rounded
        // once by a whole slam, or reset to .1 by a fresh kick. Keep
        // the largest of those phases, not the rounding allowance
        // from every possible approach. The landing is on the grid.
        let unit = f64::from(super::ROW);
        let mut residue = 1.;
        let mut tied = false;
        if cut == 2 {
            let raw = if high { 1. } else { start * unit };
            let mut launch = (raw + 0.5001).floor();
            if g.rotation_resets <= cap {
                // Without a compulsory new record the launch can
                // still use the unrounded snapshot.
                launch = launch.max(raw);
            }
            launch = launch.max(1.);
            if g.total_rotations <= 30 {
                launch = launch.max(unit / 10.);
            }
            let arrival = launch + first(cap) * unit;
            residue = (arrival + 0.5001).floor() - unit;
            // Only an ambiguous round needs the actual tap rows.
            let tie = |x: f64| (x + 0.4999).floor() != (x + 0.5001).floor();
            tied = root.regular() && residue > 1. && (tie(raw) || tie(arrival));
        }
        // Include the one-microcell nudge and every raw phase
        // accepted by safety_live, then allow rounding at the exit.
        let low_phase = (residue.max(1.1) + 0.5001) / unit;
        // A spent double probe starts the ordinary layer at one
        // microcell or .1. With only natural waits, cap can exceed
        // 32: gate_entry still requires a one-row crossing without a
        // record, no fresh kick left, and no faster surviving charge.
        // Keep unsplit, stalled and raw approaches at full phase.
        let tiny = (super::kick_crosses(g.gravity)
            || cut == 2
                && high
                && g.falling_y.fract() != 0.
                && g.timing.sdf == 41
                && self.first_slam == Some(0))
            && g.gravity * 0.1 + low_phase < 1.
            && (cut > 1 || opening > low_phase);
        let mut layers = Vec::with_capacity(cut + 1 + usize::from(high));
        let mut queue = VecDeque::new();
        // All taps are free in time, but the final positive segment
        // consumes a safety step. Only the approach to this closure
        // needs speed and pressure labels.
        let mut inside = self.goal.clone();
        queue.extend(
            inside
                .iter()
                .enumerate()
                .filter_map(|(i, &hit)| hit.then_some(i)),
        );
        while let Some(i) = queue.pop_front() {
            for &(j, _) in graph.incoming(&graph.vertices[i]) {
                let j = usize::from(j);
                if !inside[j] {
                    inside[j] = true;
                    queue.push_back(j);
                }
            }
        }
        let narrow = g.gravity < 20.
            && graph.vertices.iter().enumerate().all(|(i, v)| {
                inside[i]
                    || graph
                        .below(v)
                        .iter()
                        .enumerate()
                        .all(|(n, &j)| !inside[j] || n == 0 && v.below.len() > 1)
            });
        // At a one-row gate just under 20G every phase-changing
        // segment loses at least two microcells modulo .05. A kick
        // restarts at .1, boosts add multiples of .05 and an overrun
        // keeps the phase. The first whole probe rounds to within one
        // microcell of the grid. Three beats cannot wrap back into the
        // gate's band; a soft drop always overruns on these rays.
        let soft = g.fall_rates(g.gravity, 0.1 - f64::EPSILON)[1];
        let initial = start * 20.;
        let phase_locked = narrow
            && (initial - initial.round()).abs() <= 0.000022
            && 2. - self.peak * 0.1 > 0.00000151
            && 3. * (2. - g.gravity * 0.1) < 0.04999
            && graph.vertices.iter().all(|v| (v.below.len() as f64) < soft);
        // Before the first wait only a slam to a new low can shed
        // charge. Grant every such support for free and count just
        // the turns needed to climb back to a launch. In three beats
        // an unspent contact still has to keep this charge for the
        // two following gates.
        let mut opening_turns = Vec::new();
        if cut == 3 && g.rotation_resets > 0 {
            opening_turns.resize(graph.len(), g.rotation_resets);
            for (i, v) in graph.vertices.iter().enumerate() {
                if v.below.is_empty() && v.pose.1 == crate::Spin::None && v.pose.0.y < g.lowest_y {
                    opening_turns[i] = 0;
                    queue.push_back(i);
                }
            }
            while let Some(i) = queue.pop_front() {
                for &(j, edge) in graph.exits(&graph.vertices[i]) {
                    let j = usize::from(j);
                    let turns =
                        opening_turns[i] + u8::from(matches!(edge, Edge::Turn | Edge::Kick));
                    if turns < opening_turns[j] {
                        opening_turns[j] = turns;
                        queue.push_back(j);
                    }
                }
            }
        }
        let mut gate = None;
        let terminal = inside
            .iter()
            .map(|&hit| if hit { Live::ALL } else { Live::NONE })
            .collect::<Vec<_>>();
        layers.push(terminal);
        let stage = |left| (left, if left == cut { opening } else { 1.000003 }, false);
        let ordinary = (2..=cut).map(stage);
        let raw = high.then_some((cut, 0.00000151, true));
        let small = tiny.then_some((1, low_phase, false));
        let mut micro: Option<Vec<Live>> = None;
        // Until immunity, shifts, in-place turns and stalled slams
        // leave the raw height unchanged. The first successful slam
        // normalizes it; a kick uses .1. Only an initially integral
        // height can therefore need a lowered kick in opening_age.
        let age = (cut == 2 && tiny && high && root.total <= 30 && g.falling_y.fract() != 0.)
            .then(|| self.opening_age());
        // Without a slam the first approach must fit the next gate's
        // speed cap. A reset path must still have a kick left to
        // restart at .1 between the two waits.
        let gate_entry = |i: usize, j: usize, dest: Live| {
            let v = &graph.vertices[i];
            dest.turns <= cap + 1
                && graph.vertices[j].pose.0.y >= v.highest_low
                && (v.pose.0.y > fresh_ceiling
                    || age.as_ref().is_some_and(|a| {
                        let [kept, reset] = a[i];
                        reset == 31 && (kept == 31 || root.turns + (kept - root.total) > cap)
                    }))
        };
        // First price the last wait at any phase. This identifies
        // the entrances to check before repeating it at low phase.
        for (left, mut phase, double) in std::iter::once(stage(1))
            .chain(small)
            .chain(ordinary)
            .chain(raw)
        {
            let micro_pass = left == 1 && !double && layers.len() > 1;
            if micro_pass && tied {
                let heights = self.opening_heights();
                let mut exact = 1.1_f64;
                for (i, v) in graph.vertices.iter().enumerate() {
                    if heights[i].is_finite()
                        && let Some(&j) = graph.below(v).first()
                        && layers[1][j].turns > 0
                        && gate_entry(i, j, layers[1][j])
                    {
                        let row =
                            super::super::height_origin(v.pose.0.piece) - f64::from(v.pose.0.y);
                        let landed = crate::realtime::free_fall_y(heights[i], first(cap));
                        exact = exact.max(((landed - row) * unit).round());
                    }
                }
                phase = phase.min((exact + 0.5001) / unit);
            }
            let here = cut - left;
            let mut clock = g.clock();
            clock.advance(here as u16);
            let sub = (clock.now.ticks() % 50) as usize;
            let mut live = layers[0].clone();
            for dt in 1..=left.min((50 - sub) / 5) {
                let span = (sub + dt * 5) as f64 / 50. - sub as f64 / 50.;
                let mut travel = [Travel::default(); 41];
                let step = ((clock.gravity.min(400.) * span - 0.000003).min(40.)
                    * f64::from(super::ROW)) as u32;
                for d in g.fall_rates(clock.gravity, span) {
                    for boost in 0..=33 {
                        let distance = d + 0.5 * span * f64::from(boost);
                        let rows = (distance + phase) as usize;
                        // A whole probe leaves at most .999999. A tiny
                        // excess over an integer cannot supply another
                        // row. A raw double probe can, but the excess
                        // then forces contact. Keep any other rate's bit.
                        let excess = (!double
                            && (1.0..40.0).contains(&distance)
                            && distance.fract() > 0.
                            && distance.fract() < 0.00000049)
                            .then(|| {
                                let n = distance as usize + 1;
                                (n, travel[n].no_excess)
                            });
                        Travel::add(&mut travel, boost, distance, rows);
                        if let Some((n, mask)) = excess {
                            travel[n].no_excess = mask;
                        }
                    }
                }
                if narrow && layers.len() == 1 {
                    let cap = (64 - travel[1].airborne.leading_zeros()) as u8;
                    gate = Some((cap, (2 * super::ROW + 3).saturating_sub(step)));
                }
                let after = &layers[left - dt];
                let tiny_arrival = here == 0 && !double && left == 2 && dt == 1;
                for (i, v) in graph.vertices.iter().enumerate() {
                    if live[i] == Live::ALL {
                        continue;
                    }
                    let ray = graph.below(v);
                    for (n, j) in std::iter::once(i).chain(ray.iter().copied()).enumerate() {
                        let t = travel[n.saturating_sub(usize::from(double))];
                        if t.contact == 0 {
                            break;
                        }
                        let contact = n == ray.len();
                        let mut dest = after[j];
                        if dest == Live::NONE {
                            continue;
                        }
                        let blocked = graph.boundary && ray.len() == 1 && n == 0;
                        let hit = contact || blocked;
                        // Only a partial step can land on one free row
                        // before a double probe. A whole step stalls.
                        let allowed = if phase_locked && !inside[j] {
                            0
                        } else if contact && !(double && n == 1) {
                            t.no_excess
                        } else {
                            t.airborne
                        };
                        if !hit && allowed == 0 {
                            continue;
                        }
                        let y = graph.vertices[j].pose.0.y;
                        // A one-row entry without a new record pays
                        // its full charge against the suffix cap.
                        // A soft overrun can instead preserve the old
                        // phase, but requires a spare lock reset.
                        let unspent = dest.turns > 0;
                        if tiny_arrival
                            && n == 1
                            && gate_entry(i, j, dest)
                            && let Some(low) = &micro
                        {
                            let m = low[j];
                            dest.turns = dest.turns.min(m.turns);
                            dest.resets = dest.resets.max(m.resets);
                            dest.recharge = dest.recharge.min(m.recharge);
                        }
                        // A later recharge can relax this charge bound,
                        // but cannot rescue a forced lock on this very
                        // landing. Only a record here can do that.
                        let record = y < v.highest_low
                            && (n != 0 || step < super::ROW)
                            && (dest.turns > 0 || dest.resets > 0 || y > dest.recharge);
                        let clears = record || dest.recharge < v.highest_low;
                        if here == 0
                            && !clears
                            && dest.resets == 0
                            && opening_turns.get(i).is_some_and(|&min| min >= dest.turns)
                        {
                            continue;
                        }
                        // A slow suffix needs a compatible incoming
                        // charge, not just a landing at some faster rate.
                        let speeds = if clears || dest.turns == 64 {
                            allowed
                        } else {
                            allowed & ((1u64 << dest.turns) - 1)
                        };
                        live[i].merge(Live {
                            turns: (64 - speeds.leading_zeros()) as u8,
                            resets: if hit && (unspent || clears) {
                                MAX_LOCK_RESETS
                            } else {
                                dest.resets
                            },
                            recharge: if hit && record { y } else { i8::MAX },
                            phase: if dest.phase == 0 {
                                0
                            } else {
                                let rows = n as u32 * super::ROW;
                                let travel = if hit { step.min(rows) } else { step };
                                (dest.phase + rows + 2)
                                    .saturating_sub(travel)
                                    .min(super::ROW + 1)
                            },
                        });
                    }
                }
            }
            if double {
                for (i, v) in graph.vertices.iter().enumerate() {
                    for &(j, edge) in graph.exits(v) {
                        if matches!(edge, Edge::Slam) {
                            let j = usize::from(j);
                            let y = graph.vertices[j].pose.0.y;
                            if y + 1 < v.pose.0.y {
                                live[i].merge(layers[cut][j].before_tap(edge, v, y));
                            }
                        }
                    }
                }
            }
            queue.extend(
                live.iter()
                    .enumerate()
                    .filter_map(|(i, &l)| (!inside[i] && l != Live::NONE).then_some(i)),
            );
            while let Some(i) = queue.pop_front() {
                let v = &graph.vertices[i];
                let y = v.pose.0.y;
                for &(j, e) in graph.incoming(v) {
                    let j = usize::from(j);
                    if live[j] == Live::ALL
                        || double && matches!(e, Edge::Slam) && y < graph.vertices[j].pose.0.y
                    {
                        continue;
                    }
                    let m = live[i].before_tap(e, &graph.vertices[j], y);
                    if live[j].merge(m) {
                        queue.push_back(j);
                    }
                }
            }
            if micro_pass {
                micro = Some(live);
            } else {
                layers.push(live);
            }
        }
        Safety {
            layers,
            gate,
            phase_locked,
            micro,
        }
    }

    // Keep the approach and entrance heights in the same pass. The
    // floor bounds recharges; the actual rows resolve half-cell ties.
    pub(super) fn shaft_rows(&self) -> Option<(u64, u64)> {
        *self.last.shaft.get_or_init(|| {
            let mut approaches = 0;
            let mut entrances = 0;
            for &j in &self.active {
                if self.levels[0].get(j) != Need::NEVER {
                    continue;
                }
                let v = &self.graph.vertices[j];
                let row = 1 << (v.pose.0.y + 3);
                approaches |= row;
                let ray = self.graph.below(v);
                for (n, &k) in ray.iter().enumerate() {
                    if self.levels[0].get(k) != Need::NEVER {
                        if n > 0 || ray.len() == 1 {
                            return None;
                        }
                        entrances |= row;
                    }
                }
            }
            Some((approaches, entrances))
        })
    }

    pub(super) fn shaft_floor(&self) -> Option<i8> {
        self.shaft_rows().map(|(rows, _)| {
            super::super::set_lanes(rows)
                .next()
                .map_or(i8::MAX, |i| i as i8 - 3)
        })
    }

    pub(super) fn through_shaft(&self, i: usize, b: Body, left: usize) -> bool {
        use super::{ROW, TURN_STEP};
        if !self.hard
            || !b.held
            || self.first_slam != Some(0)
            || self.peak >= 20.
            || self.game.gravity < 10.
            || left == 3 && !b.regular()
            || self.levels[0].get(i) != Need::NEVER
        {
            return true;
        }
        let Some(low) = self.shaft_floor() else {
            return true;
        };
        // Every entrance to the final tap closure stops in the air
        // after one row. Slams preserve the rounded phase. An uncut
        // two-beat fall would cross at least two rows.
        let base = self.game.gravity * 100_000.;
        let start = if b.regular() {
            b.phase() * f64::from(ROW)
        } else if !self.graph.boundary && b.total == 31 && b.phase() > 0.5 {
            f64::from(ROW - 1)
        } else {
            return true;
        };
        let unit = (base + 0.4999) as u32;
        let phase = (start + 0.4999) as u32;
        let boost = u32::from(b.turns.saturating_sub(30));
        let least = if left == 3 || b.low > low { 0 } else { boost };
        let budget = 2 * ROW - unit;
        if phase + least * TURN_STEP < budget
            || b.total < 31 && ROW / 10 + least * TURN_STEP < budget
        {
            return true;
        }
        if left == 1 || least * TURN_STEP >= budget {
            return false;
        }
        if self.game.timing.sdf != 41 || left != 3 && self.peak != self.game.gravity {
            return true;
        }
        // For a three-beat launch, check the boundary of the one-beat
        // region. If only a one-row contact can enter, it preserves the
        // rounded phase and leaves at most one adjustment before the exit.
        let (budget, fast) = if left == 3 {
            let inside = |j| self.levels[1].get(j) != Need::NEVER;
            if inside(i)
                || self.graph.vertices.iter().enumerate().any(|(k, v)| {
                    !inside(k)
                        && (self.levels[0].get(k) != Need::NEVER
                            || self.graph.exits(v).iter().any(|&(j, _)| inside(j.into()))
                            || v.below.len() > 1 && self.graph.below(v).iter().copied().any(inside))
                })
            {
                return true;
            }
            // Adjustment on beat one or two, exit on beat three. The
            // no-adjustment case above also admits an earlier exit.
            let mut clock = self.game.clock();
            clock.advance(1);
            let fast = clock.gravity * 100_000.;
            clock.advance(1);
            (2 * ROW - (clock.gravity * 100_000. + 0.4999) as u32, fast)
        } else {
            (budget, base)
        };
        let spread = ((fast + 0.5001) as u32 - unit) + ((start + 0.5001) as u32 - phase);
        // Either the first boost is retained to the exit, or the
        // descent resets it. With just one record left, an approach
        // using that reset must pay the entire original boost first.
        let fits = |p: u32, lo: u32, hi: u32, extra: u32| {
            let first = (p + unit + lo * TURN_STEP) % ROW;
            let minimum = if first + (hi - lo) * TURN_STEP + spread < ROW {
                first
            } else if first % TURN_STEP + spread < TURN_STEP {
                first % TURN_STEP
            } else {
                // Both sides of a half-microcell tie are possible.
                // The interval can include an exact row crossing.
                0
            };
            minimum.max(1) + extra < budget
        };
        // The forced contact may clear even a full adjustment charge.
        let retained = if left == 3 {
            33
        } else {
            (budget - 1) / TURN_STEP
        };
        let pass = |p| {
            fits(p, least, retained.min(33), least * TURN_STEP)
                || b.low > low && fits(p, if b.low == low + 1 { boost } else { 0 }, 33, 0)
        };
        pass(phase.max(1)) || b.total < 31 && pass(ROW / 10)
    }

    pub(in super::super) fn last_mask(&self, i: usize, b: Body) -> u64 {
        // After Hold, taps and whole slams preserve a regular fraction
        // up to rounding. A kick can restart at .1 until immunity.
        // Keep one low table per slice. After immunity, a band narrower
        // than a boost step separates a whole probe from a .05 advance.
        let high = if self.game.game.hold_used() && self.game.total_rotations > 30 {
            f64::from(super::HALF_STEP) / f64::from(super::ROW)
        } else {
            0.100001
        };
        let low = b.held && b.phase() <= high;
        let gate = if low { &self.last.low } else { &self.last.any };
        gate.get_or_init(|| self.propagate(low.then_some(high)))[i].mask(b)
    }

    // A successful first fall regularizes the launch. Without a new
    // low it also retains at least the pressure and charge we paid.
    pub(super) fn last_after_fall(&self, i: usize, turns: u8, resets: u8) -> bool {
        let m = self.last.any.get_or_init(|| self.propagate(None))[i];
        (resets < m.budget || self.game.lowest_y > m.recharge)
            && (m.free | m.spent | m.expiring) >> turns != 0
    }

    fn propagate(&self, high: Option<f64>) -> Vec<Turns> {
        let low = high.is_some();
        let g = self.game;
        let peak = self.peak;
        let graph = self.graph;
        let terminal = &self.levels[0].base;
        let mut travel = vec![
            Travel::default();
            graph.vertices.iter().map(|v| v.below.len()).max().unwrap() + 1
        ];
        let soft = |gravity: f64| {
            if g.timing.sdf == 41 {
                40.
            } else {
                (gravity / 10.).max(0.05) * f64::from(g.handling.sdf)
            }
        };
        // A rise before the earliest finish applies to every last
        // beat in this slice, and can force a previously live contact.
        let slowest = self.finish_gravity;
        for (slow, fast) in [(slowest / 10., peak / 10.), (soft(slowest), soft(peak))] {
            for boost in 0..=33 {
                // Admit either side of a row boundary, including the
                // client's rounding and whole-height nudge.
                let extra = f64::from(boost) / 20.;
                // An overrun is tested before rounding. Even a tiny
                // excess over the clearance can force the wrong lock.
                let lo =
                    (slow + extra - 0.000003).max(super::minimum_probe(slowest, 30 + boost as u8));
                let hi = fast + extra + 0.000003;
                let rows = if let Some(phase) = high {
                    (hi + phase + 0.000002) as usize
                } else {
                    (hi as usize).saturating_add(1)
                };
                Travel::add(&mut travel, boost, lo, rows);
            }
        }
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let unspent = 1u64
            .checked_shl(u32::from(MAX_LOCK_RESETS + excess))
            .unwrap_or(0)
            .wrapping_sub(1);
        let mut masks = vec![Turns::NONE; graph.len()];
        let mut queue = VecDeque::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            if low && !v.pose.2 {
                continue;
            }
            let m = &mut masks[i];
            let below = graph.below(v);
            // Airborne exits require hard drop. A forced contact can
            // score even before hard drop opens.
            if self.hard {
                let exits = std::iter::once(i).chain(below.iter().copied());
                let mut air = 0;
                for (n, j) in exits.take(below.len()).enumerate() {
                    if terminal[j] != Need::NEVER {
                        air |= travel[n].airborne;
                    }
                }
                *m = Turns {
                    free: air,
                    spent: air,
                    expiring: air,
                    ..Turns::NONE
                };
            }
            let bottom = below.last().copied().unwrap_or(i);
            let landing = travel[below.len()];
            if self.goal[bottom] {
                m.free |= landing.contact;
                m.spent |= landing.contact;
                m.expiring |= landing.contact;
            } else if terminal[bottom] != Need::NEVER {
                m.free |= landing.contact & unspent;
                if !below.is_empty() {
                    // A new low clears the counters but leaves the
                    // accumulated delay until a subsequent tap.
                    let y = graph.vertices[bottom].pose.0.y;
                    let live = if y < v.highest_low {
                        if m.spent == 0 && landing.no_excess == 0 {
                            m.recharge = y;
                        }
                        landing.contact
                    } else {
                        landing.no_excess
                    };
                    m.free |= live;
                    m.spent |= live;
                }
                m.expiring |= landing.no_excess;
            }
            if *m != Turns::NONE {
                m.budget = Turns::ANY - u8::from(m.spent == 0 || m.recharge != i8::MAX);
                queue.push_back(i);
            }
        }
        self.close_masks(&mut masks, &mut queue, low, self.first_slam.is_some());
        masks
    }

    fn close_masks(
        &self,
        masks: &mut [Turns],
        queue: &mut VecDeque<usize>,
        low: bool,
        instant: bool,
    ) {
        let graph = self.graph;
        while let Some(to) = queue.pop_front() {
            let m = masks[to];
            let y = graph.vertices[to].pose.0.y;
            for &(from, edge) in graph.incoming(&graph.vertices[to]) {
                let from = usize::from(from);
                let src = &graph.vertices[from];
                if masks[from] == Turns::ALL
                    || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                {
                    continue;
                }
                let mut before = match edge {
                    Edge::Turn | Edge::Kick => m.before_turn(),
                    Edge::Hold | Edge::HoldSlam if low || m.free & 1 == 0 => continue,
                    Edge::Hold | Edge::HoldSlam => Turns::ALL,
                    Edge::Slam if y < src.pose.0.y && y < src.highest_low && m.free & 1 != 0 => {
                        Turns {
                            budget: m.budget,
                            recharge: m.record_limit(y),
                            ..Turns::ALL
                        }
                    }
                    Edge::Shift | Edge::Slam => m,
                };
                if before.budget < Turns::ANY {
                    before.budget = before.budget.saturating_sub(1);
                }
                if masks[from].merge(before) {
                    queue.push_back(from);
                }
            }
        }
    }

    // An uncut wait may cross a different set of rows. A split carries
    // both speed and pressure until a fall establishes a new record.
    pub(in super::super) fn approach_masks(
        &self,
        first: crate::movegen::timed::Clock,
        depth: usize,
    ) -> impl Fn(Body, usize) -> u64 + '_ {
        let g = self.game;
        let graph = self.graph;
        let last = self.last.any.get_or_init(|| self.propagate(None));
        let mut layers = smallvec::SmallVec::<[Vec<Turns>; 2]>::new();
        for left in 2..=depth {
            let mut clock = first;
            clock.advance((depth - left) as u16);
            let crate::movegen::timed::Clock { now, gravity } = clock;
            let mut masks = vec![Turns::NONE; graph.len()];
            let sub = (now.ticks() % 50) as usize;
            let safe = u64::from(g.safe_lock_steps) > (now - g.now).ticks() / 5 + 1;
            for dt in 1..=left.min((50 - sub) / 5) {
                let span = (sub + dt * 5) as f64 / 50. - sub as f64 / 50.;
                let mut travel = [Travel::default(); 41];
                for d in g.fall_rates(gravity, span) {
                    for boost in 0..=33 {
                        let distance = d + 0.5 * span * f64::from(boost);
                        Travel::add(&mut travel, boost, distance, distance.ceil() as usize);
                    }
                }
                for &i in &self.active {
                    let v = &graph.vertices[i];
                    let ray = graph.below(v);
                    let m = &mut masks[i];
                    if *m == Turns::ALL {
                        continue;
                    }
                    for (n, j) in std::iter::once(i).chain(ray.iter().copied()).enumerate() {
                        let t = travel[n];
                        if t.contact == 0 {
                            break;
                        }
                        let contact = n == ray.len();
                        if contact && self.goal[j] {
                            m.merge(Turns {
                                free: t.contact,
                                spent: t.contact,
                                expiring: t.contact,
                                ..Turns::ALL
                            });
                            continue;
                        }
                        if dt == left && safe || self.levels[left - dt].get(j) == Need::NEVER {
                            continue;
                        }
                        let after = match left - dt {
                            0 => Turns::ALL,
                            1 => last[j],
                            more => layers[more - 2][j],
                        };
                        let free = if contact { t.contact } else { t.airborne };
                        let spent = if contact && n == 0 {
                            0
                        } else if contact {
                            t.no_excess
                        } else {
                            free
                        };
                        let y = graph.vertices[j].pose.0.y;
                        let reset = !ray.is_empty() && y < v.highest_low && after.free & 1 != 0;
                        let budget = after.budget.min(Turns::ANY - u8::from(spent == 0));
                        if reset {
                            m.merge(Turns {
                                free,
                                spent: free,
                                expiring: spent,
                                budget,
                                recharge: after.record_limit(y),
                            });
                        } else {
                            m.merge(Turns {
                                free: free & after.free,
                                spent: spent & after.spent,
                                expiring: after.expiring & if contact { t.no_excess } else { free },
                                budget,
                                recharge: after.recharge,
                            });
                        }
                    }
                }
            }
            let mut queue = self
                .active
                .iter()
                .copied()
                .filter(|&i| masks[i] != Turns::NONE)
                .collect();
            self.close_masks(
                &mut masks,
                &mut queue,
                false,
                g.handling.instant(gravity, true),
            );
            layers.push(masks);
        }
        move |b, left| {
            graph
                .vertex_of(b)
                .map_or(!0, |i| layers[left - 2][i].mask(b))
        }
    }
}
