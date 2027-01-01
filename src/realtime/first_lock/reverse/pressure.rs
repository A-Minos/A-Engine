//! Before hard drop opens, either the delay expires or the last contact
//! spends all 15 resets (Approach.Embargo.pressure). Work backwards from
//! support: a fall to a new record erases the resets, but a kick does not.
use super::{
    Body, Edge, Graph, MAX_BOOST, MAX_LOCK_RESETS, ROW, RealtimeGame, Segment, VecDeque,
    minimum_travel,
};

// Highest admissible record low, indexed by what can force a lock.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Records {
    fresh: i8,
    full: i8,
    // When the timer can expire, distinguish an ordinary tap, the
    // last tap preserving the timer and an already capped arrival.
    expires: i8,
    retained: i8,
    capped: i8,
    // Even the shortest contact expires this timer. Any overshoot
    // before the final wait must therefore be avoidable.
    imminent: i8,
}

impl Records {
    const NONE: Self = Self {
        fresh: i8::MIN,
        full: i8::MIN,
        expires: i8::MIN,
        retained: i8::MIN,
        capped: i8::MIN,
        imminent: i8::MIN,
    };
    const ANY: Self = Self {
        fresh: i8::MAX,
        full: i8::MAX,
        expires: i8::MAX,
        retained: i8::MAX,
        capped: i8::MAX,
        imminent: i8::MAX,
    };

    pub(super) fn allows(self, b: Body, left: usize) -> bool {
        let limit = if b.timer_cold(left) {
            if b.resets < MAX_LOCK_RESETS {
                self.fresh
            } else {
                self.full
            }
        } else if b.resets + 1 < MAX_LOCK_RESETS {
            self.expires
        } else if super::expiring(b.resets, f64::from_bits(b.locking)) && b.regular() {
            self.imminent
        } else if b.resets >= MAX_LOCK_RESETS {
            self.capped
        } else {
            self.retained
        };
        // A restored low can be any i8. MIN in a label means no
        // approach; finite bounds come only from actual board rows.
        limit != i8::MIN && b.low <= limit
    }

    fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        self.fresh = self.fresh.max(other.fresh);
        self.full = self.full.max(other.full);
        self.expires = self.expires.max(other.expires);
        self.retained = self.retained.max(other.retained);
        self.capped = self.capped.max(other.capped);
        self.imminent = self.imminent.max(other.imminent);
        *self != before
    }

    // A forced overshoot locks a capped piece unless this fall sets
    // a record. After a record the next tap clears the timer, so the
    // only extra exit over a cold approach is coasting to this goal.
    fn before_fall(self, y: i8, highest_low: i8, coast: bool, forced: bool) -> Self {
        if y >= highest_low {
            return if forced {
                Self {
                    full: i8::MIN,
                    capped: i8::MIN,
                    imminent: i8::MIN,
                    ..self
                }
            } else {
                self
            };
        }
        let mut before = if self.fresh >= y {
            Self::ANY
        } else if self.expires >= y && coast {
            Self {
                fresh: self.fresh,
                full: self.full.min(y),
                ..Self::ANY
            }
        } else {
            Self {
                full: self.full.min(y),
                retained: self.retained.min(y),
                capped: self.capped.min(y),
                imminent: self.imminent.min(y),
                ..self
            }
        };
        if forced {
            before.imminent = i8::MIN;
        }
        before
    }

    // Allow a tap to build full pressure immediately. A shift slamming to
    // a new low clears both the count and the delay, just like Hold.
    fn before_tap(self, edge: Edge, from: i8, y: i8) -> Self {
        if matches!(edge, Edge::Hold | Edge::HoldSlam) {
            return if self.fresh >= y {
                Self::ANY
            } else {
                Self::NONE
            };
        }
        let bound = if matches!(edge, Edge::Slam) && y < from {
            if self.fresh >= y {
                return Self::ANY;
            }
            y
        } else {
            i8::MAX
        };
        let full = self.full.min(bound);
        let capped = self.capped.min(bound);
        // An uncapped tap may survive a later overshoot that would
        // lock a capped arrival on the wrong support.
        let fresh = self.fresh.min(bound).max(full);
        Self {
            fresh,
            full,
            expires: fresh,
            retained: capped,
            capped,
            imminent: self.imminent.min(bound),
        }
    }
}

impl super::Slice<'_> {
    // An expiring timer cannot survive an infinite drop, even on the
    // first record. In an open shaft, before a change of column below
    // the record, a natural fall must pay for both its rows and the
    // phase needed for the rest of the approach.
    pub(super) fn live_record(&self, cut: usize) -> bool {
        let g = self.game;
        if self.hard
            || g.timing.sdf != 41
            || g.total_rotations <= 30
            || !super::expiring(g.lock_resets, g.locking)
            || self.excess_floor == i8::MIN
            || self.excess_floor != g.lowest_y
        {
            return true;
        }
        let held = g.game.hold_used();
        let b = Body::read(g, held);
        if !b.regular() {
            return true;
        }
        let speed = self.segments[0].natural + MAX_BOOST;
        let phase = (b.phase() * f64::from(ROW)) as u32 + 2;
        for (i, v) in self.graph.vertices.iter().enumerate() {
            let (p, spin, branch) = v.pose;
            if branch != held || p.y >= b.low {
                // Hold or a direct lock needs no live record. At forty
                // rows a soft drop could stop without overrun.
                if self.goal[i]
                    || v.below.len() >= 40
                    || self.goal[self.graph.below(v).last().copied().unwrap_or(i)]
                {
                    return true;
                }
                continue;
            }
            if spin != super::Spin::None {
                continue;
            }
            // The first record erases the charge, not the timer or
            // kick immunity. Test both labels on the same arrival.
            let distance = (b.pose.y - p.y) as u32 * ROW;
            for left in 1..cut {
                let reach = (cut - left) as u32 * speed + phase;
                if distance > reach {
                    break;
                }
                if self.pressure(left)[i].expires >= p.y
                    && self.levels[left].get(i).immune <= reach - distance
                {
                    return true;
                }
            }
        }
        false
    }
}

impl Graph {
    pub(super) fn pressure(
        &self,
        g: &RealtimeGame,
        peak: f64,
        goal: &[bool],
        first_slam: Option<usize>,
        mandatory: usize,
        segments: &[Segment],
    ) -> Vec<Vec<Records>> {
        let infinite = g.timing.sdf == 41;
        let minimum = minimum_travel(g.gravity, 0) as usize;
        let start = (g.now.ticks() % 50 / 5) as usize;
        let mut layers = vec![vec![Records::NONE; self.len()]];
        let mut queue = VecDeque::with_capacity(self.len());
        // Falls stay on one branch. A wait can only lead into a row
        // already reached by that branch's tap closure.
        let mut highest = [[i8::MIN; 2]; 11];
        let fall_rows = |dt: usize| {
            let seg = &segments[dt - 1];
            if infinite {
                40
            } else {
                1 + ((seg.natural.max(seg.soft) + dt as u32 * MAX_BOOST) / ROW) as usize
            }
        };
        for left in 1..=segments.len() {
            // At an earlier deadline this tap can only be earlier too.
            let instant = first_slam.is_some_and(|t| t + left <= segments.len());
            let mut layer = layers[left - 1].clone();
            // Crossing back below 20G reopens ordinary shifts and
            // Hold even for a column with an unchanged pressure bound.
            if mandatory != 0 && left == mandatory + 1 {
                queue.extend(
                    layer
                        .iter()
                        .enumerate()
                        .filter_map(|(i, r)| (*r != Records::NONE).then_some(i)),
                );
            }
            // Equality with the clearance leaves no blocked probe. Keep
            // the exact endpoint subtraction from advance_motion: the
            // same number of beats can round to either side of equality.
            let span = (0..=segments.len() - left)
                .map(|off| (start + off) % 10)
                .filter(|&s| s + left <= 10)
                .map(|s| (s + left) as f64 / 10. - s as f64 / 10.)
                .fold(0., f64::max);
            let distance = (peak * span).max(0.05) * f64::from(g.handling.sdf) + 0.5 * span * 33.;
            let mut departure = [i8::MIN; 2];
            for dt in 1..left {
                let reach = fall_rows(dt) as i8;
                for (top, y) in departure.iter_mut().zip(highest[left - dt]) {
                    *top = (*top).max(y.saturating_add(reach));
                }
            }
            for (i, v) in self.vertices.iter().enumerate() {
                if layer[i] == Records::ANY {
                    continue;
                }
                let ray = self.below(v);
                let bottom = ray.last().copied().unwrap_or(i);
                let branch = usize::from(v.pose.2);
                let can_wait = !ray.is_empty() && v.pose.0.y <= departure[branch];
                if !can_wait && !goal[bottom] {
                    continue;
                }
                let mut limit = layer[i];
                // A regular lock needs distance beyond the clearance. A
                // restored first probe can advance one extra row.
                let reach = segments[left - 1].soft
                    + left as u32 * MAX_BOOST
                    + u32::from(self.boundary) * ROW;
                if goal[bottom] && (infinite || ray.len() as u32 * ROW <= reach) {
                    limit.merge(Records {
                        fresh: i8::MIN,
                        imminent: if infinite || ray.is_empty() || (ray.len() as f64) < distance {
                            i8::MAX
                        } else {
                            i8::MIN
                        },
                        full: if ray.is_empty() {
                            i8::MAX
                        } else {
                            self.vertices[bottom].pose.0.y
                        },
                        ..Records::ANY
                    });
                }
                // Until Hold or a new record, the opening charge can
                // only rise. It contributes to both drop rates.
                let charged = if !v.may_recharge && v.pose.2 == g.game.hold_used() {
                    u32::from(g.rotation_resets.saturating_sub(30)) * super::TURN_STEP
                } else {
                    0
                };
                for dt in 1..left {
                    if limit == Records::ANY || !can_wait {
                        break;
                    }
                    let prev = &layers[left - dt];
                    let seg = &segments[dt - 1];
                    let gap = v.pose.0.y.saturating_sub(highest[left - dt][branch]).max(0) as usize;
                    if gap > ray.len() {
                        continue;
                    }
                    // A first record erases boost. With just one wait
                    // left even the last row must be paid for uncharged.
                    let coast = |rows: usize| {
                        goal[bottom]
                            && (infinite || left - dt > 1 || rows as u32 * ROW <= segments[0].soft)
                    };
                    let minimum_travel = seg.min_travel + dt as u32 * charged;
                    let minimum_soft = seg.min_soft + dt as u32 * charged;
                    // Without a new record, a same-row wait would
                    // only repeat the label inherited by this layer.
                    if gap == 0
                        && v.pose.0.y < v.highest_low
                        && minimum == 0
                        && minimum_travel < ROW
                    {
                        limit.merge(prev[i].before_fall(
                            v.pose.0.y,
                            v.highest_low,
                            coast(ray.len()),
                            false,
                        ));
                    }
                    // In the air the incoming fraction can supply one row,
                    // but a full-speed overshoot can stop only on support.
                    let boost = dt as u32 * MAX_BOOST;
                    // A long column may have many exits below the reach
                    // of either rate. An infinite drop can always hit bottom.
                    let reach = fall_rows(dt);
                    // Start deep: one unrestricted exit settles every
                    // lane, so the higher rows need no inspection.
                    for rows in (gap.max(1)..=ray.len().min(reach)).rev() {
                        let j = ray[rows - 1];
                        if prev[j] == Records::NONE {
                            continue;
                        }
                        let d = rows as u32 * ROW;
                        let natural = d <= ROW + seg.natural + boost;
                        if rows < ray.len() {
                            let soft = !infinite
                                && rows as u32 >= seg.soft_air_rows
                                && d + ROW >= minimum_soft;
                            if rows < minimum || d + ROW < minimum_travel || !(natural || soft) {
                                continue;
                            }
                        }
                        // At support, test whether either rate can land
                        // here without also probing the next row.
                        let forced = rows == ray.len()
                            && !(natural && minimum_travel <= d || !infinite && minimum_soft <= d);
                        if !forced && prev[j] == Records::ANY {
                            limit = Records::ANY;
                            break;
                        }
                        limit.merge(prev[j].before_fall(
                            self.vertices[j].pose.0.y,
                            v.highest_low,
                            coast(ray.len() - rows),
                            forced,
                        ));
                        if limit == Records::ANY {
                            break;
                        }
                    }
                }
                if limit != layer[i] {
                    layer[i] = limit;
                    queue.push_back(i);
                }
            }
            highest[left] = highest[left - 1];
            while let Some(i) = queue.pop_front() {
                let v = &self.vertices[i];
                let top = &mut highest[left][usize::from(v.pose.2)];
                *top = (*top).max(v.pose.0.y);
                for &(from, edge) in self.incoming(v) {
                    let from = usize::from(from);
                    // If even the earliest finish has crossed 20G,
                    // ordinary shifts can't leave Hold suspended.
                    // A raw whole probe can still stop a row early.
                    if layer[from] == Records::ANY
                        || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                        || left <= mandatory && matches!(edge, Edge::Hold)
                        || left <= mandatory
                            && matches!(edge, Edge::Shift)
                            && !(self.boundary
                                && v.pose.2 == g.game.hold_used()
                                && v.below.len() == 1)
                    {
                        continue;
                    }
                    if layer[i] == Records::ANY {
                        layer[from] = Records::ANY;
                    } else {
                        let before =
                            layer[i].before_tap(edge, self.vertices[from].pose.0.y, v.pose.0.y);
                        if !layer[from].merge(before) {
                            continue;
                        }
                    }
                    queue.push_back(from);
                }
            }
            layers.push(layer);
        }
        layers
    }
}
