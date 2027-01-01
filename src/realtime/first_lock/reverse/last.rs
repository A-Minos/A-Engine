//! The last positive segment has exactly one possible duration. Work back
//! from its exits with one bit per local rotation count. A forced contact
//! must itself score, even if the pose could turn into the target later.
use super::{Body, Edge, Graph, LOCK_DELAY_FRAMES, MAX_LOCK_RESETS, Need, RealtimeGame, VecDeque};

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Turns {
    free: u64,
    spent: u64,
    expiring: u64,
}

impl Turns {
    const ALL: Self = Self {
        free: !0,
        spent: !0,
        expiring: !0,
    };

    fn allows(self, b: Body) -> bool {
        let mask = if b.resets + 1 >= MAX_LOCK_RESETS
            && f64::from_bits(b.locking) + (0.1 - f64::EPSILON) > LOCK_DELAY_FRAMES
        {
            self.expiring
        } else if b.resets >= MAX_LOCK_RESETS {
            self.spent
        } else {
            self.free
        };
        mask & (1 << b.turns) != 0
    }

    fn before_turn(self) -> Self {
        // A turn from 63 stays at 63.
        let before = |m: u64| (m >> 1) | (m & (1 << 63));
        Self {
            free: before(self.free),
            spent: before(self.spent),
            expiring: before(self.expiring),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Travel {
    airborne: u64,
    contact: u64,
    no_excess: u64,
}

pub(super) struct Gates {
    any: Vec<Turns>,
    low: Option<Vec<Turns>>,
}

impl Gates {
    pub(super) fn allows(&self, i: usize, b: Body) -> bool {
        // After Hold, without instant shifts, taps can only translate
        // the height by whole rows or reset its fraction to .1.
        if b.held
            && let Some(low) = &self.low
        {
            let y = f64::from_bits(b.y);
            if y - y.floor() <= 0.100001 {
                return low[i].allows(b);
            }
        }
        self.any[i].allows(b)
    }
}

impl Graph {
    pub(super) fn last_turns(
        &self,
        g: &RealtimeGame,
        peak: f64,
        goal: &[bool],
        terminal: &[Need],
    ) -> Gates {
        let instant = g.handling.instant(peak, true);
        let held = self
            .vertices
            .iter()
            .zip(goal)
            .any(|(v, &hit)| hit && v.pose.2);
        Gates {
            any: self.propagate(g, peak, goal, terminal, false),
            low: (!instant && held).then(|| self.propagate(g, peak, goal, terminal, true)),
        }
    }

    fn propagate(
        &self,
        g: &RealtimeGame,
        peak: f64,
        goal: &[bool],
        terminal: &[Need],
        low: bool,
    ) -> Vec<Turns> {
        let mut travel =
            vec![Travel::default(); self.vertices.iter().map(|v| v.below.len()).max().unwrap() + 1];
        let soft = |gravity: f64| {
            if g.timing.sdf == 41 {
                40.
            } else {
                (gravity / 10.).max(0.05) * f64::from(g.handling.sdf)
            }
        };
        for (slow, fast) in [(g.gravity / 10., peak / 10.), (soft(g.gravity), soft(peak))] {
            for boost in 0..=33 {
                let bits = if boost == 0 {
                    (1 << 31) - 1
                } else {
                    1 << (30 + boost)
                };
                // Admit either side of a row boundary, including the
                // client's rounding and whole-height nudge.
                let extra = f64::from(boost) / 20.;
                let lo = slow + extra - 0.000003;
                let hi = fast + extra + 0.000003;
                let rows = if low {
                    (hi + 0.100003) as usize
                } else {
                    (hi as usize).saturating_add(1)
                };
                for (n, t) in travel.iter_mut().enumerate().take(rows.saturating_add(1)) {
                    t.contact |= bits;
                    if lo < (n + 1) as f64 {
                        t.airborne |= bits;
                    }
                    if lo <= n as f64 {
                        t.no_excess |= bits;
                    }
                }
            }
        }
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let unspent = 1u64
            .checked_shl(u32::from(MAX_LOCK_RESETS + excess))
            .unwrap_or(0)
            .wrapping_sub(1);
        let mut masks = vec![Turns::default(); self.vertices.len()];
        let mut queue = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            let m = &mut masks[i];
            for (n, j) in std::iter::once(i)
                .chain(self.below(v).iter().copied())
                .enumerate()
            {
                if n < v.below.len() {
                    if terminal[j] != Need::NEVER {
                        m.free |= travel[n].airborne;
                        m.spent |= travel[n].airborne;
                        m.expiring |= travel[n].airborne;
                    }
                } else if goal[j] {
                    m.free |= travel[n].contact;
                    m.spent |= travel[n].contact;
                    m.expiring |= travel[n].contact;
                } else if terminal[j] != Need::NEVER {
                    m.free |= travel[n].contact & unspent;
                    if n != 0 {
                        // A new low clears the counters but leaves the
                        // accumulated delay until a subsequent tap.
                        let live = if self.vertices[j].pose.0.y < v.highest_low {
                            travel[n].contact
                        } else {
                            travel[n].no_excess
                        };
                        m.free |= live;
                        m.spent |= live;
                    }
                    m.expiring |= travel[n].no_excess;
                }
            }
            if *m != Turns::default() {
                queue.push_back(i);
            }
        }
        let instant = g.handling.instant(peak, true);
        while let Some(to) = queue.pop_front() {
            let m = masks[to];
            let y = self.vertices[to].pose.0.y;
            for &(from, edge) in &self.vertices[to].incoming {
                let from = usize::from(from);
                let src = &self.vertices[from];
                if masks[from] == Turns::ALL
                    || !instant && matches!(edge, Edge::Slam | Edge::HoldSlam)
                {
                    continue;
                }
                let before = match edge {
                    Edge::Turn | Edge::Kick => m.before_turn(),
                    Edge::Hold | Edge::HoldSlam if m.free & 1 == 0 => continue,
                    Edge::Hold | Edge::HoldSlam => Turns::ALL,
                    Edge::Slam if y < src.pose.0.y && y < src.highest_low && m.free & 1 != 0 => {
                        Turns::ALL
                    }
                    Edge::Shift | Edge::Slam => m,
                };
                let old = masks[from];
                masks[from] = Turns {
                    free: old.free | before.free,
                    spent: old.spent | before.spent,
                    expiring: old.expiring | before.expiring,
                };
                if masks[from] != old {
                    queue.push_back(from);
                }
            }
        }
        masks
    }
}
