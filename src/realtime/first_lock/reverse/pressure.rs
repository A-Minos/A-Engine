//! Before hard drop opens, either the delay expires or the last contact
//! spends all 15 resets (Approach.Embargo.pressure). Work backwards from
//! support: a fall to a new record erases the resets, but a kick does not.
use super::{
    Body, Edge, Graph, MAX_BOOST, MAX_LOCK_RESETS, ROW, RealtimeGame, Segment, VecDeque,
    minimum_travel,
};

// Highest admissible record low, indexed by what can force a lock. More
// resets only help in this relaxation: it grants continued play even on
// contacts that would have forced an earlier lock.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Records {
    fresh: i8,
    full: i8,
    // When the timer can expire, distinguish whether the next tap
    // clears it or reaches the reset cap and preserves it.
    expires: i8,
    retained: i8,
}

impl Records {
    const NONE: Self = Self {
        fresh: i8::MIN,
        full: i8::MIN,
        expires: i8::MIN,
        retained: i8::MIN,
    };
    const ANY: Self = Self {
        fresh: i8::MAX,
        full: i8::MAX,
        expires: i8::MAX,
        retained: i8::MAX,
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
        } else {
            self.retained
        };
        b.low <= limit
    }

    fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        self.fresh = self.fresh.max(other.fresh);
        self.full = self.full.max(other.full);
        self.expires = self.expires.max(other.expires);
        self.retained = self.retained.max(other.retained);
        *self != before
    }

    // A fall preserves the timer. If a fresh arrival at y can finish,
    // setting a record is harmless. Otherwise the record must precede it.
    fn before_fall(self, y: i8) -> Self {
        if self.fresh >= y {
            Self::ANY
        } else if self.expires >= y {
            Self {
                fresh: self.fresh,
                full: self.full.min(y),
                ..Self::ANY
            }
        } else {
            Self {
                full: self.full.min(y),
                retained: self.retained.min(y),
                ..self
            }
        }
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
        Self {
            fresh: full,
            full,
            expires: full,
            retained: self.retained.min(bound),
        }
    }
}

impl Graph {
    pub(super) fn pressure(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        first_slam: Option<usize>,
        segments: &[Segment],
    ) -> Vec<Vec<Records>> {
        let infinite = g.timing.sdf == 41;
        let minimum = minimum_travel(g.gravity, 0) as usize;
        let mut layers = vec![vec![Records::NONE; self.len()]];
        let mut queue = VecDeque::new();
        for left in 1..=segments.len() {
            // At an earlier deadline this tap can only be earlier too.
            let instant = first_slam.is_some_and(|t| t + left <= segments.len());
            let mut layer = layers[left - 1].clone();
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
                        full: if ray.is_empty() {
                            i8::MAX
                        } else {
                            self.vertices[bottom].pose.0.y
                        },
                        ..Records::ANY
                    });
                }
                for dt in 1..left {
                    if limit == Records::ANY || ray.is_empty() {
                        break;
                    }
                    let prev = &layers[left - dt];
                    let seg = &segments[dt - 1];
                    if minimum == 0 && seg.min_travel < ROW {
                        limit.merge(prev[i].before_fall(v.pose.0.y));
                    }
                    // In the air the incoming fraction can supply one row,
                    // but a full-speed overshoot can stop only on support.
                    let boost = dt as u32 * MAX_BOOST;
                    for (k, &j) in ray.iter().enumerate() {
                        if prev[j] == Records::NONE {
                            continue;
                        }
                        let rows = k + 1;
                        let d = rows as u32 * ROW;
                        if rows < ray.len() {
                            let natural = d <= ROW + seg.natural + boost;
                            let soft =
                                !infinite && d + ROW >= seg.min_soft && d <= ROW + seg.soft + boost;
                            if rows < minimum || d + ROW < seg.min_travel || !(natural || soft) {
                                continue;
                            }
                        } else if !infinite && d > ROW + seg.soft + boost {
                            continue;
                        }
                        limit.merge(prev[j].before_fall(self.vertices[j].pose.0.y));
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
                for &(from, edge) in &v.incoming {
                    let from = usize::from(from);
                    if layer[from] == Records::ANY
                        || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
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
