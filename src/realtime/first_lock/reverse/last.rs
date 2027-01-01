//! The last positive segment has exactly one possible duration. Work back
//! from its exits with one bit per local rotation count. A forced contact
//! must itself score, even if the pose could turn into the target later.
use std::cell::OnceCell;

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

#[derive(Default)]
pub(super) struct Gates {
    any: OnceCell<Vec<Turns>>,
    low: OnceCell<Vec<Turns>>,
    shaft: OnceCell<Option<i8>>,
}

impl super::Slice<'_> {
    pub(super) fn shaft_floor(&self) -> Option<i8> {
        *self.last.shaft.get_or_init(|| {
            let mut bottom = i8::MAX;
            for &j in &self.active {
                if self.levels[0].get(j) != Need::NEVER {
                    continue;
                }
                let v = &self.graph.vertices[j];
                bottom = bottom.min(v.pose.0.y);
                let ray = self.graph.below(v);
                for (n, &k) in ray.iter().enumerate() {
                    if self.levels[0].get(k) != Need::NEVER && (n > 0 || ray.len() == 1) {
                        return None;
                    }
                }
            }
            Some(bottom)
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
