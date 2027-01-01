use super::{Body, Edge, MAX_LOCK_RESETS, Need, ROW, Slice, TURN_STEP, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Window {
    min: u32,
    max: u32,
    end: u8,
}

impl Window {
    const FREE: Self = Self {
        min: 0,
        max: ROW,
        end: 64,
    };
    const NONE: Self = Self {
        min: ROW,
        max: 0,
        end: 0,
    };

    fn join(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
            end: self.end.max(other.end),
        }
    }

    fn permits(self, turns: u8, phase: (u32, u32)) -> bool {
        turns < self.end && self.min <= phase.1 && phase.0 <= self.max
    }

    fn turn(mut self, kick: bool) -> Self {
        if self.end < 2 {
            return Self::NONE;
        }
        if self.end < 64 {
            self.end -= 1;
        }
        if kick && self.min <= ROW / 10 && self.max >= ROW / 10 {
            self.min = 0;
            self.max = ROW;
        }
        self
    }

    fn before(self, gap: u32, flight: &Flight, contact: bool) -> Self {
        if self.end == 0 {
            return self;
        }
        let top = gap + if contact { 0 } else { self.max.min(ROW - 1) };
        if top < flight.base {
            return Self::NONE;
        }
        let boost = (top - flight.base) / flight.unit;
        let end = if contact {
            self.end.min(flight.stop[(gap / ROW) as usize])
        } else {
            self.end.min(31 + boost.min(33) as u8)
        };
        if end == 0 {
            return Self::NONE;
        }
        let distance = flight.far + flight.unit * u32::from(end.saturating_sub(31));
        let distance = if contact { distance.min(gap) } else { distance };
        // The nudge after quantization maps a zero residue to cell one.
        let lower = if self.min <= 1 { 0 } else { self.min };
        let min = (gap + lower).saturating_sub(distance);
        let max = (gap + self.max.min(ROW - 1) - flight.base).min(ROW);
        if min > max {
            Self::NONE
        } else {
            Self { min, max, end }
        }
    }
}

struct Flight {
    base: u32,
    far: u32,
    unit: u32,
    stop: [u8; 41],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Passage {
    coast: Window,
    spare: Window,
    budget: [u8; MAX_LOCK_RESETS as usize + 1],
    reset: Window,
    low: i8,
}

impl Passage {
    const NONE: Self = Self {
        coast: Window::NONE,
        spare: Window::NONE,
        budget: [0; MAX_LOCK_RESETS as usize + 1],
        reset: Window::NONE,
        low: i8::MAX,
    };
    const FREE: Self = Self {
        coast: Window::FREE,
        ..Self::NONE
    };

    fn merge(&mut self, other: Self) -> bool {
        let old = *self;
        self.coast = self.coast.join(other.coast);
        if other.spare.end > 0 {
            self.spare = self.spare.join(other.spare);
            self.budget = std::array::from_fn(|r| self.budget[r].max(other.budget[r]));
        }
        if other.reset.end > 0 {
            self.reset = self.reset.join(other.reset);
            self.low = self.low.min(other.low);
        }
        *self != old
    }

    fn arrival(self, y: i8, low: i8) -> Self {
        if y >= low {
            return self;
        }
        let mut reach = self.coast.join(self.spare);
        if y > self.low {
            reach = reach.join(self.reset);
        }
        if reach.end == 0 {
            return self;
        }
        reach.end = 64;
        Self {
            reset: self.reset.join(reach),
            low: self.low.min(y),
            ..self
        }
    }

    fn tap(mut self) -> Self {
        self.budget.copy_within(1.., 0);
        self.spare.end = self.budget[0];
        if self.spare.end == 0 {
            self.spare = Window::NONE;
        }
        self
    }

    fn turn(self, kick: bool) -> Self {
        Self {
            coast: self.coast.turn(kick),
            spare: self.spare.turn(kick),
            budget: self
                .budget
                .map(|v| if v < 64 { v.saturating_sub(1) } else { 64 }),
            reset: self.reset.turn(kick),
            ..self
        }
    }

    fn wait(self, rows: usize, flight: &Flight, contact: bool) -> Self {
        let gap = rows as u32 * ROW;
        let mut stay = Self {
            coast: self.coast.before(gap, flight, contact),
            spare: self.spare.before(gap, flight, contact),
            reset: self.reset.before(gap, flight, contact),
            ..self
        };
        if contact {
            stay.spare = stay.spare.join(self.spare).join(self.coast);
            stay.budget = self.budget.map(|v| v.max(self.coast.end));
            stay.budget[MAX_LOCK_RESETS as usize] = 0;
            stay.reset = stay.reset.join(self.reset);
        } else {
            stay.budget = self.budget.map(|v| v.min(stay.spare.end));
        }
        stay
    }
}

impl Slice<'_> {
    pub(in super::super) fn timed_approach(
        &self,
        last: usize,
    ) -> impl Fn(Body, usize) -> bool + '_ {
        let g = self.game;
        let graph = self.graph;
        let mut layers = Vec::with_capacity(last + 1);
        layers.push(
            self.levels[0]
                .base
                .iter()
                .map(|n| {
                    if *n == Need::NEVER {
                        Passage::NONE
                    } else {
                        Passage::FREE
                    }
                })
                .collect::<Vec<_>>(),
        );
        let mut queued = vec![false; graph.len()];
        let mut q = VecDeque::with_capacity(graph.len());
        for left in 1..=last {
            let mut clock = g.clock();
            clock.advance((last - left) as u16);
            let sub = (clock.now.ticks() % 50 / 5) as usize;
            let mut now = layers[left - 1].clone();
            for dt in 1..=left.min(10 - sub) {
                let duration = (sub + dt) as f64 / 10. - sub as f64 / 10.;
                let base = (clock.gravity * duration).min(40.) * f64::from(ROW);
                let mut limit = 0;
                let distance = super::flight(clock.now.ticks(), clock.gravity, dt as u64);
                let stop = std::array::from_fn(|rows| {
                    while limit < 64 && distance(limit) <= rows as f64 {
                        limit += 1;
                    }
                    limit
                });
                let flight = Flight {
                    base: (base + 0.4999) as u32,
                    far: (base + 0.5001) as u32,
                    unit: dt as u32 * TURN_STEP,
                    stop,
                };
                let after = &layers[left - dt];
                for (i, v) in graph.vertices.iter().enumerate() {
                    if now[i].coast == Window::FREE {
                        continue;
                    }
                    let ray = graph.below(v);
                    if ray.is_empty() {
                        continue;
                    }
                    for (n, j) in std::iter::once(i).chain(ray.iter().copied()).enumerate() {
                        if after[j] == Passage::NONE {
                            continue;
                        }
                        let contact = n == ray.len();
                        if !contact && flight.base > (n + 1) as u32 * ROW {
                            continue;
                        }
                        let p = if contact && self.goal[j] {
                            Passage::FREE
                        } else {
                            after[j]
                                .arrival(graph.vertices[j].pose.0.y, g.lowest_y)
                                .wait(n, &flight, contact)
                        };
                        if now[i].merge(p) && !queued[i] {
                            queued[i] = true;
                            q.push_back(i);
                        }
                    }
                }
            }
            while let Some(i) = q.pop_front() {
                queued[i] = false;
                let v = &graph.vertices[i];
                let tap = now[i].tap();
                let turn = tap.turn(false);
                let kick = tap.turn(true);
                for &(j, edge) in graph.incoming(v) {
                    let j = usize::from(j);
                    if now[j].coast == Window::FREE {
                        continue;
                    }
                    let next = match edge {
                        Edge::Turn => turn,
                        Edge::Kick => kick,
                        Edge::Slam if v.pose.0.y < graph.vertices[j].pose.0.y => {
                            now[i].arrival(v.pose.0.y, g.lowest_y).tap()
                        }
                        _ => tap,
                    };
                    if now[j].merge(next) && !queued[j] {
                        queued[j] = true;
                        q.push_back(j);
                    }
                }
            }
            layers.push(now);
        }
        move |b: Body, here: usize| {
            if !b.regular() {
                return true;
            }
            let Some(i) = graph.index_of(b) else {
                return true;
            };
            let s = layers[last - here][i];
            let cell = b.phase() * f64::from(ROW);
            let phase = (
                (cell + 0.00001) as u32,
                ((cell - 0.00001).ceil() as u32).max(1),
            );
            s.coast.permits(b.turns, phase)
                || b.low > s.low && s.reset.permits(b.turns, phase)
                || b.turns < s.budget[b.resets as usize] && s.spare.permits(b.turns, phase)
        }
    }
}
