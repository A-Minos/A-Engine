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
        let mut queue = VecDeque::new();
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
            for (i, v) in self.vertices.iter().enumerate() {
                if layer[i] == Records::ANY {
                    continue;
                }
                let ray = self.below(v);
                let bottom = ray.last().copied().unwrap_or(i);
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
                    if limit == Records::ANY || ray.is_empty() {
                        break;
                    }
                    let prev = &layers[left - dt];
                    let seg = &segments[dt - 1];
                    // A first record erases boost. With just one wait
                    // left even the last row must be paid for uncharged.
                    let coast = |rows: usize| {
                        goal[bottom]
                            && (infinite || left - dt > 1 || rows as u32 * ROW <= segments[0].soft)
                    };
                    let minimum_travel = seg.min_travel + dt as u32 * charged;
                    let minimum_soft = seg.min_soft + dt as u32 * charged;
                    if minimum == 0 && minimum_travel < ROW {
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
                    let reach = if infinite {
                        ray.len()
                    } else {
                        1 + ((seg.natural.max(seg.soft) + boost) / ROW) as usize
                    };
                    for (k, &j) in ray.iter().take(reach).enumerate() {
                        if prev[j] == Records::NONE {
                            continue;
                        }
                        let rows = k + 1;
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
            while let Some(i) = queue.pop_front() {
                let v = &self.vertices[i];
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
                    let before =
                        layer[i].before_tap(edge, self.vertices[from].pose.0.y, v.pose.0.y);
                    if layer[from].merge(before) {
                        queue.push_back(from);
                    }
                }
            }
            layers.push(layer);
        }
        layers
    }
}
