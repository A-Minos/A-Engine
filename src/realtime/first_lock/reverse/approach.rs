use super::super::height_origin;
use super::{
    Body, Edge, Graph, MAX_LOCK_RESETS, Need, ROW, Slice, TURN_STEP, VecDeque, flight,
    minimum_probe,
};
use crate::realtime::free_fall_y;
use std::cell::OnceCell;

const KICK_BAND: (u32, u32) = (0, ROW / 10);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Opening {
    Fresh,
    Immune(Option<u32>),
    Double,
    Boosted,
}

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

    fn before(self, gap: u32, flight: &Flight, contact: bool, floor: u8) -> Self {
        if self.end == 0 {
            return self;
        }
        let top = gap + if contact { 0 } else { self.max.min(ROW - 1) };
        let least = flight.base + flight.unit * u32::from(floor.saturating_sub(30));
        if top < least {
            return Self::NONE;
        }
        let end = if contact {
            self.end.min(flight.stop[(gap / ROW) as usize])
        } else {
            let room = (top - flight.base).saturating_sub(flight.min_phase);
            self.end.min(31 + (room / flight.unit).min(33) as u8)
        };
        if end <= floor {
            return Self::NONE;
        }
        let distance = flight.far + flight.unit * u32::from(end.saturating_sub(31));
        let distance = if contact { distance.min(gap) } else { distance };
        // The nudge after quantization maps a zero residue to cell one.
        let lower = if self.min <= 1 { 0 } else { self.min };
        let min = (gap + lower).saturating_sub(distance);
        let max = (gap + self.max.min(ROW - 1) - least).min(ROW);
        if min > max || min == ROW && flight.base > ROW {
            Self::NONE
        } else {
            Self { min, max, end }
        }
    }
}

struct Flight {
    min_phase: u32,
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

    fn permits(self, b: Body, phase: (u32, u32)) -> bool {
        self.coast.permits(b.turns, phase)
            || b.low > self.low && self.reset.permits(b.turns, phase)
            || b.turns < self.budget[b.resets as usize] && self.spare.permits(b.turns, phase)
    }

    // Filter individual departures before joining them. An immune
    // tap preserves its microcell; a fresh kick can supply .1.
    fn at(mut self, (lo, hi): (u32, u32)) -> Self {
        let outside = |w: Window| hi < w.min || lo > w.max;
        if outside(self.coast) {
            self.coast = Window::NONE;
        }
        if outside(self.spare) {
            self.spare = Window::NONE;
            self.budget.fill(0);
        }
        if outside(self.reset) {
            self.reset = Window::NONE;
            self.low = i8::MAX;
        }
        self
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

    fn wait(self, rows: usize, flight: &Flight, contact: bool, floor: u8) -> Self {
        let gap = rows as u32 * ROW;
        let mut stay = Self {
            coast: self.coast.before(gap, flight, contact, floor),
            spare: self.spare.before(gap, flight, contact, floor),
            reset: self.reset.before(gap, flight, contact, floor),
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

// A slice keeps its terminal tap closure, goal set, graph and clock
// when through() rebuilds later levels. Each launch below has one
// fixed deadline, shared by the witness and exact passes.
#[derive(Default)]
pub(super) struct Openings {
    short: [OnceCell<Vec<Vec<Passage>>>; 3],
    air: [OnceCell<Option<Air>>; 4],
}

// An immune turn preserves the phase. At a specified launch speed
// the last partial step is the only source of drift after the first
// whole probe rounds the height onto the microcell grid.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Band {
    lo: u32,
    hi: u32,
}

impl Band {
    const NONE: Self = Self { lo: ROW, hi: 0 };
    const ANY: Self = Self { lo: 1, hi: ROW - 1 };

    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    fn before(self, rows: u32, travel: f64) -> Self {
        if self == Self::NONE {
            return self;
        }
        let d = travel * f64::from(ROW);
        let gap = rows * ROW;
        // At the bottom endpoint the integer nudge can supply cell one.
        let low = gap + if self.lo == 1 { 0 } else { self.lo };
        let lo = low.saturating_sub((d + 0.5001) as u32).max(1);
        let hi = (gap + self.hi)
            .saturating_sub((d + 0.4999) as u32)
            .min(ROW - 1);
        if lo <= hi {
            Self { lo, hi }
        } else {
            Self::NONE
        }
    }

    fn permits(self, cell: f64) -> bool {
        ((cell + 0.5001) as u32).max(1) >= self.lo && ((cell + 0.4999) as u32).max(1) <= self.hi
    }
}

struct Air {
    distance: Vec<usize>,
    layers: Vec<Vec<Band>>,
    tight: Vec<[Band; 64]>,
    floor: i8,
}

impl Graph {
    // Before the first whole probe, immune shifts and turns translate
    // the height by integral rows. If every such translation is exact,
    // the launch rows themselves settle half-microcell rounding ties.
    pub(super) fn opening_cells(&self, phase: f64, live: impl Fn(usize) -> bool) -> (u32, u32) {
        let cell = phase * f64::from(ROW);
        let wide = (
            ((cell + 0.4999) as u32).max(1),
            ((cell + 0.5001) as u32).max(1),
        );
        if self.boundary || wide.0 == wide.1 {
            return wide;
        }
        let mut band = Band::NONE;
        for (i, v) in self.vertices.iter().enumerate() {
            if i != 0 && !live(i) {
                continue;
            }
            let row = height_origin(v.pose.0.piece) - 1. - f64::from(v.pose.0.y);
            let launch = row + phase;
            if launch - row != phase {
                return wide;
            }
            let y = free_fall_y(launch, 1.);
            let k = ((y - y.floor()) * f64::from(ROW)).round() as u32;
            band = band.join(Band { lo: k, hi: k });
        }
        (band.lo, band.hi)
    }
}

fn microcells(b: Body) -> (u32, u32) {
    let cell = b.phase() * f64::from(ROW);
    (
        (cell + 0.00001) as u32,
        ((cell - 0.00001).ceil() as u32).max(1),
    )
}

impl Slice<'_> {
    fn approach_layers(&self, last: usize, opening: Opening) -> Vec<Vec<Passage>> {
        let g = self.game;
        let graph = self.graph;
        let immune = matches!(opening, Opening::Immune(_));
        let initial = match opening {
            Opening::Immune(Some(cell)) => Some((cell, cell)),
            Opening::Double | Opening::Boosted => Some(KICK_BAND),
            _ => None,
        };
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
            let fixed = if left == last { initial } else { None };
            let boosted = left == last && opening == Opening::Boosted;
            let double = left == last && opening == Opening::Double;
            if let Some(range) = fixed {
                for (i, p) in now.iter_mut().enumerate() {
                    *p = p.at(range);
                    let v = &graph.vertices[i];
                    if boosted
                        && v.pose.0.y < g.lowest_y
                        && graph.incoming(v).iter().any(|&(src, edge)| {
                            matches!(edge, Edge::Slam)
                                && graph.vertices[usize::from(src)].pose.0.y > v.pose.0.y
                        })
                    {
                        // A same-cut slam can erase the surplus. Grant
                        // every continuation after such a record.
                        *p = Passage::FREE;
                        queued[i] = true;
                        q.push_back(i);
                    }
                }
            }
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
                    min_phase: fixed.map_or(0, |band| band.0),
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
                    // The inherited boost cannot disappear on the way
                    // up a shaft with no possible lower record.
                    let floor = if v.may_recharge {
                        0
                    } else {
                        v.min_charge.max(g.rotation_resets)
                    };
                    for (n, j) in std::iter::once(i).chain(ray.iter().copied()).enumerate() {
                        if after[j] == Passage::NONE {
                            continue;
                        }
                        let contact = n == ray.len();
                        if !contact && flight.base > (n + 1) as u32 * ROW {
                            continue;
                        }
                        // At full speed the fall would cross another
                        // row, so this arrival cannot have earned kick
                        // immunity. If it must tap before waiting again,
                        // every available kick must be tested at .1.
                        if boosted && !contact && dt < left && flight.stop[n + 1] < 64 {
                            let w = &graph.vertices[j];
                            let trapped = graph.exits(w).iter().all(|&(to, edge)| {
                                let at = after[usize::from(to)];
                                matches!(edge, Edge::Kick)
                                    && at.coast.min.min(at.spare.min).min(at.reset.min) > ROW / 10
                            });
                            if trapped
                                && std::iter::once(j)
                                    .chain(graph.below(w).iter().copied())
                                    .all(|to| layers[left - dt - 1][to] == Passage::NONE)
                            {
                                continue;
                            }
                        }
                        // From an integral height the first whole
                        // probe either stalls or crosses two rows.
                        // Grant every longer exit, even following a
                        // stalled beat: layer one includes all goals.
                        let p = if contact && self.goal[j] || double && n >= 2 {
                            Passage::FREE
                        } else {
                            after[j]
                                .arrival(graph.vertices[j].pose.0.y, g.lowest_y)
                                .wait(n, &flight, contact, floor)
                        };
                        let p = fixed.map_or(p, |band| p.at(band));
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
                let kick = if immune { turn } else { tap.turn(true) };
                for &(j, edge) in graph.incoming(v) {
                    let j = usize::from(j);
                    if now[j].coast == Window::FREE {
                        continue;
                    }
                    let next = match edge {
                        Edge::Turn => turn,
                        Edge::Kick
                            if !graph.vertices[j].may_recharge
                                && graph.vertices[j].min_inherited_turns == u8::MAX =>
                        {
                            turn
                        }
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
        layers
    }

    // Test tight openings before the witness merges two different
    // landing phases in a single lane. Exact shares the same bound.
    pub(super) fn short_approach(
        &self,
        last: usize,
    ) -> Option<impl Fn(usize, Body, usize) -> bool + '_> {
        let g = self.game;
        if g.gravity >= 10. || g.total_rotations > 30 {
            return None;
        }
        // With a surplus of 32 local turns the first immune launch
        // must be at full speed, unless a new low cleared the charge.
        let surplus = g.total_rotations + 32 <= u64::from(g.rotation_resets);
        let first = super::minimum_probe(g.gravity, g.rotation_resets);
        let opening = match last {
            // A blocked lock above support must already be settled.
            // Keep the double probe intact until a successful fall or
            // a lowered kick leaves a regular fraction in KICK_BAND.
            2 if surplus
                && self.boundary_filter
                && g.falling_y.fract() == 0.
                && first >= 1.
                && self.levels[1].get(0) == Need::NEVER =>
            {
                Opening::Double
            }
            // If even the initial speed skips a one-row airborne
            // opening, there is little to gain by filtering boosts.
            3 if surplus && first < 2. && self.levels[1].get(0) == Need::NEVER => Opening::Boosted,
            // With one spare beat, a long climb can bank phase for
            // three contacts. Near 10 G even the first boosted speed
            // already overruns a single row on a shorter climb.
            3 if !self.graph.boundary
                && super::minimum_probe(g.gravity, 31) > 1.
                && self.levels[1].get(0) == Need::NEVER =>
            {
                Opening::Fresh
            }
            4 if self.graph.boundary && self.levels[2].get(0) == Need::NEVER => Opening::Fresh,
            _ => return None,
        };
        let table = &self.openings.short[last - 2];
        Some(move |i: usize, b: Body, here: usize| {
            let raw = here == 0 && opening == Opening::Double && b.phase() == 1.;
            let phase = if raw {
                KICK_BAND
            } else if b.regular() {
                microcells(b)
            } else {
                return true;
            };
            let layers = if here == 0 || opening == Opening::Fresh {
                if opening != Opening::Fresh && phase.1 > KICK_BAND.1
                    || opening == Opening::Boosted && b.low != g.lowest_y
                {
                    return true;
                }
                table.get_or_init(|| self.approach_layers(last, opening))
            } else {
                let Some(layers) = table.get() else {
                    return true;
                };
                layers
            };
            let permits = |j: usize| layers[last - here][j].permits(b, phase);
            permits(i) || raw && b.total <= 30 && self.graph.lowered.iter().copied().any(permits)
        })
    }

    // Grant a reset even after a kick below the record. The piece
    // would normally need a successful fall there to clear its speed.
    fn can_reset(&self) -> Vec<bool> {
        let graph = self.graph;
        let mut stack = Vec::new();
        let mut reset = vec![false; graph.len()];
        for (i, v) in graph.vertices.iter().enumerate() {
            if v.pose.0.y < self.game.lowest_y {
                reset[i] = true;
                stack.push(i);
            }
        }
        while let Some(i) = stack.pop() {
            for &(j, _) in graph.incoming(&graph.vertices[i]) {
                let j = usize::from(j);
                if !reset[j] {
                    reset[j] = true;
                    stack.push(j);
                }
            }
        }
        reset
    }

    // If the fastest lane skips every remaining entrance even from
    // the lowest possible fraction, only a same-cut record can help.
    pub(super) fn full_gate(&self) -> Option<Vec<bool>> {
        let mut clock = self.game.clock();
        clock.advance(1);
        let drop = flight(clock.now.ticks(), clock.gravity, 1)(63);
        for (i, v) in self.graph.vertices.iter().enumerate() {
            if self.levels[0].get(i) != Need::NEVER {
                continue;
            }
            for (n, &j) in self.graph.below(v).iter().enumerate() {
                if self.levels[0].get(j) == Need::NEVER {
                    continue;
                }
                let row = height_origin(v.pose.0.piece) - f64::from(v.pose.0.y) - 1.;
                if n + 1 == v.below.len() || free_fall_y(row, drop) <= row + (n + 2) as f64 {
                    return None;
                }
            }
        }
        Some(self.can_reset())
    }

    // When every remaining beat must cross a gate there are no
    // uncut waits to consider. Each pose has just one relevant time.
    // Grant arbitrary extra turns, but pay those between gates.
    fn tight_air(&self, last: usize, distance: &[usize]) -> Vec<[Band; 64]> {
        let graph = self.graph;
        let mut cost = distance
            .iter()
            .map(|&d| {
                if d == 0 {
                    [Band::ANY; 64]
                } else {
                    [Band::NONE; 64]
                }
            })
            .collect::<Vec<_>>();
        let mut queued = vec![false; graph.len()];
        let mut queue = VecDeque::new();
        for left in 1..=last {
            let mut clock = self.game.clock();
            clock.advance((last - left) as u16);
            let step = flight(clock.now.ticks(), clock.gravity, 1);
            for (i, v) in graph.vertices.iter().enumerate() {
                if distance[i] != left {
                    continue;
                }
                for (k, &j) in graph.below(v).iter().enumerate() {
                    if distance[j] != left - 1 {
                        continue;
                    }
                    // Only narrow airborne entrances need the exact
                    // landing band. Grant unrestricted alternative exits.
                    if k > 0 || v.below.len() == 1 {
                        cost[i] = [Band::ANY; 64];
                    } else {
                        let mut best = Band::NONE;
                        for n in (0..64).rev() {
                            best = best.join(cost[j][n].before(1, step(n as u8)));
                            cost[i][n] = cost[i][n].join(best);
                        }
                    }
                    if !queued[i] {
                        queued[i] = true;
                        queue.push_back(i);
                    }
                }
            }
            while let Some(i) = queue.pop_front() {
                queued[i] = false;
                for &(j, edge) in graph.incoming(&graph.vertices[i]) {
                    let j = usize::from(j);
                    if distance[j] != left {
                        continue;
                    }
                    let turn = usize::from(matches!(edge, Edge::Kick | Edge::Turn));
                    let mut changed = false;
                    for n in 0..64 {
                        let old = cost[j][n];
                        cost[j][n] = old.join(cost[i][(n + turn).min(63)]);
                        changed |= old != cost[j][n];
                    }
                    if changed && !queued[j] {
                        queued[j] = true;
                        queue.push_back(j);
                    }
                }
            }
        }
        cost
    }

    fn air_layers(&self, last: usize) -> Option<Air> {
        let g = self.game;
        let graph = self.graph;
        let len = graph.len();
        let mut distance = self.levels[0]
            .base
            .iter()
            .map(|&n| if n == Need::NEVER { usize::MAX } else { 0 })
            .collect::<Vec<_>>();
        // Compute the number of distinct falls still needed. A whole
        // ray costs just one beat; an instant slam costs nothing.
        let mut queue = VecDeque::new();
        for left in 1..=last {
            for (i, v) in graph.vertices.iter().enumerate() {
                if distance[i] <= left {
                    continue;
                }
                for (k, &j) in graph.below(v).iter().enumerate() {
                    if distance[j] < left {
                        if left == 1 && (k > 0 || v.below.len() == 1) {
                            return None;
                        }
                        distance[i] = left;
                        queue.push_back(i);
                    }
                }
            }
            if queue.is_empty() {
                break;
            }
            while let Some(i) = queue.pop_front() {
                for &(j, _) in graph.incoming(&graph.vertices[i]) {
                    let j = usize::from(j);
                    if distance[j] > left {
                        distance[j] = left;
                        queue.push_back(j);
                    }
                }
            }
        }

        // Once this floor is reached, no later reset can occur on
        // any route that still meets the deadline.
        let floor = graph
            .vertices
            .iter()
            .zip(&distance)
            .filter(|&(_, &d)| d <= last)
            .map(|(v, _)| v.pose.0.y)
            .min()?;
        let tight = if floor < g.lowest_y {
            self.tight_air(last, &distance)
        } else {
            Vec::new()
        };

        // Before the first record, all available speeds lie in the
        // inherited suffix. Split that small set instead of pairing
        // a slow gate's phase with a faster gate's turn allowance.
        let width = usize::from(64 - g.rotation_resets);
        let mut layers = Vec::with_capacity(last + 1);
        let mut first = vec![Band::NONE; width * len];
        for lane in first.chunks_mut(len) {
            for (c, &d) in lane.iter_mut().zip(&distance) {
                if d == 0 {
                    *c = Band::ANY;
                }
            }
        }
        layers.push(first);
        let mut queued = vec![false; len * width];
        let (lo, hi) = graph.opening_cells(Body::read(g, true).phase(), |_| true);
        let start = Band { lo, hi };
        for left in 1..=last {
            let mut now = layers[0].clone();
            // Zero-time taps cannot change the rounded opening cell.
            // Test each departure before taking the interval hull.
            let usable = |band: Band| {
                if left < last || band.lo <= start.hi && band.hi >= start.lo {
                    band
                } else {
                    Band::NONE
                }
            };
            let mut clock = g.clock();
            clock.advance((last - left) as u16);
            let until = left.min(10 - (clock.now.ticks() % 50 / 5) as usize);
            for lane in 0..width {
                let base = lane * len;
                let turns = g.rotation_resets + lane as u8;
                let mut travel = [0.; 6];
                for (dt, d) in travel[..until].iter_mut().enumerate() {
                    *d = flight(clock.now.ticks(), clock.gravity, dt as u64 + 1)(turns);
                }
                for (i, v) in graph.vertices.iter().enumerate() {
                    if distance[i] > left || distance[i] == 0 {
                        continue;
                    }
                    let ray = graph.below(v);
                    let mut best = Band::NONE;
                    // A kick may reach this row before a fall really
                    // sets a record. Grant the reset in that case too.
                    if v.pose.0.y < g.lowest_y {
                        best = Band::ANY;
                    } else if turns >= v.min_charge {
                        // Just one successful tap reaches the reset
                        // cap. Any speed increase proves one was spent.
                        let spare = lane == 0 && v.keeps_excess;
                        for (dt, &d) in travel[..until].iter().enumerate() {
                            let rest = left - dt - 1;
                            if ray.is_empty() && spare {
                                best = best.join(usable(layers[rest][base + i]));
                            }
                            for (k, &j) in ray.iter().enumerate() {
                                if distance[j] > rest {
                                    continue;
                                }
                                let record = graph.vertices[j].pose.0.y < g.lowest_y;
                                let after = if !record {
                                    layers[rest][base + j]
                                } else if distance[j] == rest && graph.vertices[j].pose.0.y == floor
                                {
                                    tight[j][0]
                                } else {
                                    Band::ANY
                                };
                                let rows = k + 1;
                                if rows == ray.len() {
                                    // Infinite soft drop and natural
                                    // overshoot preserve the fraction.
                                    if spare || record || self.goal[j] {
                                        best = best.join(usable(after));
                                    }
                                    if d > rows as f64 {
                                        continue;
                                    }
                                }
                                let mut before = after.before(rows as u32, d);
                                if distance[j] == 0 && before != Band::NONE {
                                    // On the last airborne entrance the
                                    // tie at the actual row may cross
                                    // one more cell than the lower bound.
                                    let row =
                                        height_origin(v.pose.0.piece) - f64::from(v.pose.0.y) - 1.;
                                    let y = row + f64::from(before.hi) / f64::from(ROW);
                                    if free_fall_y(y, d) > row + (rows + 1) as f64 {
                                        before.hi -= 1;
                                        if before.hi < before.lo {
                                            before = Band::NONE;
                                        }
                                    }
                                }
                                best = best.join(usable(before));
                            }
                        }
                    }
                    if best != Band::NONE {
                        now[base + i] = best;
                        queue.push_back(base + i);
                        queued[base + i] = true;
                    }
                }
            }
            while let Some(id) = queue.pop_front() {
                queued[id] = false;
                let i = id % len;
                let base = id - i;
                let band = now[id];
                for &(j, edge) in graph.incoming(&graph.vertices[i]) {
                    let j = usize::from(j);
                    let mut offer = |k: usize| {
                        let new = now[k].join(band);
                        if now[k] != new {
                            now[k] = new;
                            if !queued[k] {
                                queued[k] = true;
                                queue.push_back(k);
                            }
                        }
                    };
                    if matches!(edge, Edge::Turn | Edge::Kick) {
                        if base >= len {
                            offer(base - len + j);
                        }
                        if base + len < width * len {
                            continue;
                        }
                    }
                    offer(base + j);
                }
            }
            layers.push(now);
        }
        Some(Air {
            distance,
            layers,
            tight,
            floor,
        })
    }

    pub(super) fn air_gate(&self, last: usize) -> Option<impl Fn(usize, Body, usize) -> bool + '_> {
        let g = self.game;
        // Limit the table to sixteen inherited speeds, with one
        // whole probe guaranteed before any partial step.
        if !(3..=6).contains(&last)
            || g.total_rotations <= 30
            || g.rotation_resets < 48
            || g.lock_resets + 1 < MAX_LOCK_RESETS
            || g.gravity >= 10.
            || self.graph.boundary
            || !Body::read(g, true).regular()
            || minimum_probe(g.gravity, g.rotation_resets) < 1.
        {
            return None;
        }
        let air = self.openings.air[last - 3]
            .get_or_init(|| self.air_layers(last))
            .as_ref()?;
        Some(move |i: usize, b: Body, here: usize| {
            let left = last - here;
            let cell = b.phase() * f64::from(ROW);
            if b.low < g.lowest_y {
                return air.distance[i] <= left
                    && (b.low != air.floor
                        || air.distance[i] < left
                        || air.tight[i][usize::from(b.turns)].permits(cell));
            }
            // The caller may test just the first lane of a charge batch.
            let base = usize::from(b.turns - g.rotation_resets) * self.graph.len();
            air.layers[left][base + i..]
                .iter()
                .step_by(self.graph.len())
                .any(|w| w.permits(cell))
        })
    }

    fn air(&self, last: usize) -> Option<&Air> {
        self.openings.air.get(last.checked_sub(3)?)?.get()?.as_ref()
    }

    // A detour to the lowest productive row can put another gate
    // before the ascent. Let climb() build that extra layer too.
    pub(super) fn air_floor(&self, last: usize, beats: usize) -> Option<i8> {
        let air = self.air(last)?;
        if air.floor >= self.game.lowest_y || beats + 1 >= last {
            return None;
        }
        self.graph
            .vertices
            .iter()
            .zip(&air.distance)
            .any(|(v, &d)| v.pose.0.y == air.floor && d == beats + 1)
            .then_some(air.floor)
    }

    // Just before the tight ascent, follow taps to a column with
    // a one-beat launch into that record. The real fall still decides
    // whether it lands at the requested height and phase.
    pub(super) fn air_refill(
        &self,
        last: usize,
        depth: usize,
        floor: i8,
        paths: &mut [super::Climb],
    ) {
        let graph = self.graph;
        let mut clock = self.game.clock();
        clock.advance((last - depth - 1) as u16);
        let step = flight(clock.now.ticks(), clock.gravity, 1);
        let low = self.game.lowest_y;
        let left = (depth + 1) as u8;
        let mut queue = VecDeque::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            let drop = v.pose.0.y - floor;
            if drop > 0
                && f64::from(drop) <= 1. + step(63)
                && f64::from(drop + 1) > step(self.game.rotation_resets)
                && graph
                    .below(v)
                    .get(drop as usize - 1)
                    .is_some_and(|&j| paths[j].beats == depth)
            {
                paths[i].refill = Some(super::Refill {
                    low,
                    left,
                    taps: 0,
                    ascent_cap: paths[i].cap,
                });
                queue.push_back((i, 0));
            }
        }
        while let Some((i, taps)) = queue.pop_front() {
            for &(j, _) in graph.incoming(&graph.vertices[i]) {
                let path = &mut paths[usize::from(j)];
                if path.refill.is_none() {
                    path.refill = Some(super::Refill {
                        low,
                        left,
                        taps: taps + 1,
                        ascent_cap: path.cap,
                    });
                    queue.push_back((usize::from(j), taps + 1));
                }
            }
        }
    }

    pub(in super::super) fn air_guide(
        &self,
        paths: &[super::Climb],
        b: Body,
        here: usize,
        last: usize,
    ) -> Option<super::Climb> {
        let i = self.graph.index_of(b)?;
        let left = last - here;
        let mut path = paths[i].guide(b, left);
        // Preserve enough room for the turns between later gates.
        // The actual residue changes the best charge at each launch.
        if b.low < self.game.lowest_y
            && let Some(air) = self.air(last)
            && b.low == air.floor
            && left == air.distance[i]
        {
            let cell = b.phase() * f64::from(ROW);
            if let Some(cap) = (b.turns..=63)
                .rev()
                .find(|&q| air.tight[i][usize::from(q)].permits(cell))
            {
                path.cap = cap;
            }
        }
        Some(path)
    }

    // A forced record followed by two distinct falls leaves exactly
    // one beat for each, even when an uncut wait would be legal.
    pub(super) fn launch_live(&self, cut: usize) -> bool {
        let g = self.game;
        if Graph::high_stack(g)
            && let Some(check) = self.air_gate(cut)
            && !check(0, Body::read(g, true), 0)
        {
            return false;
        }
        if cut != 3
            || g.gravity >= 10.
            || !Graph::high_stack(g)
            || minimum_probe(g.gravity, (g.rotation_resets + 1).min(63)) <= 1.
            || self.levels[1].get(0) != Need::NEVER
        {
            return true;
        }
        // Integral translations preserve this lattice at every height.
        // A fresh kick or successful slam leaves at most .1 instead.
        let root = Body::read(g, true);
        let raw = self.boundary_filter
            && root.phase() >= Body::DOUBLE_PROBE
            && (g.falling_y * (1u64 << 47) as f64).fract() == 0.;
        if !raw && (!root.regular() || microcells(root).1 > ROW / 10) {
            return true;
        }
        let graph = self.graph;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let floors = &self.floors.as_ref().unwrap().uncapped;
        let mut to_end = vec![u8::MAX; graph.len()];
        let mut queue = VecDeque::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            if terminal(i) {
                continue;
            }
            for &j in graph.below(v) {
                if !terminal(j) {
                    continue;
                }
                // Every exit must land on a single row with all resets
                // spent, then tap. Without a record even the slowest
                // approach overruns; gaining height takes a turn.
                let turns = (root.turns + u8::from(v.pose.0.y > root.pose.y)).min(63);
                if v.below.len() != 1
                    || self.goal[j]
                    || floors[i] <= 2
                    || graph.vertices[j].pose.0.y < root.low
                    || minimum_probe(g.gravity, turns) <= 1.
                {
                    return true;
                }
                to_end[i] = 0;
                queue.push_back(i);
            }
        }
        // The entire final approach stays above the old record.
        // Count only turns it must spend after entering this region.
        while let Some(i) = queue.pop_front() {
            let v = &graph.vertices[i];
            if v.pose.0.y < root.low {
                return true;
            }
            for &(j, edge) in graph.incoming(v) {
                let j = usize::from(j);
                let turns = (to_end[i] + u8::from(matches!(edge, Edge::Kick | Edge::Turn))).min(63);
                if to_end[j] > turns {
                    to_end[j] = turns;
                    queue.push_back(j);
                }
            }
        }
        let reset = self.can_reset();
        let seeded = |i: usize| reset[i] || terminal(i) || to_end[i] != u8::MAX;
        if seeded(0) || graph.lowered.iter().copied().any(seeded) {
            return true;
        }

        let mut clock = g.clock();
        let setup = flight(clock.now.ticks(), clock.gravity, 1);
        clock.advance(1);
        let entry = flight(clock.now.ticks(), clock.gravity, 1);
        clock.advance(1);
        let impact = flight(clock.now.ticks(), clock.gravity, 1);
        let cap = (31..=63).rev().find(|&t| impact(t) <= 1.).unwrap_or(30);
        // A first descent of two rows (three on a double probe)
        // leaves at most this fraction, including a fresh kick,
        // rounding and the integer nudge at both crossings.
        let high = 0.100005 + (setup(63) - 2.).max(0.);
        for (i, v) in graph.vertices.iter().enumerate() {
            if terminal(i) || to_end[i] != u8::MAX {
                continue;
            }
            for (k, &j) in graph.below(v).iter().enumerate() {
                if to_end[j] != u8::MAX
                    && (k > 0 || entry(cap.saturating_sub(to_end[j])) + high >= 1.)
                {
                    return true;
                }
            }
        }

        // Only a short first descent can still supply enough phase.
        // Test the actual launch row: a half-microcell tie can change
        // sides after a whole-row translation.
        let surplus = root.total <= 30 && root.turns >= root.total + 32;
        let base = if raw || root.total < 31 {
            0.
        } else {
            (root.phase() - 0.000002).max(0.)
        };
        let short = if raw { 2 } else { 1 };
        for (i, v) in graph.vertices.iter().enumerate() {
            if reset[i] || terminal(i) {
                continue;
            }
            let turn_floor = root.turns.max(v.min_charge);
            for (k, &j) in graph.below(v).iter().take(short).enumerate() {
                if !reset[j] {
                    continue;
                }
                let row = height_origin(v.pose.0.piece) - f64::from(v.pose.0.y);
                // Moving vertically without losing the double probe
                // requires an immune kick. Its first whole step then
                // regularizes at the same cell as an integral launch.
                if raw
                    && (!(turn_floor == 63 || surplus && v.pose.0.y != root.pose.y)
                        || free_fall_y(row, setup(63)) <= row + 2.)
                {
                    return true;
                }
                if k == 0 {
                    let w = &graph.vertices[j];
                    // Before a record, the first tap here must preserve
                    // the fraction. A mandatory kick thus needs immunity.
                    let kick = surplus
                        && w.pose.0.y >= root.low
                        && graph
                            .exits(w)
                            .iter()
                            .all(|&(_, edge)| matches!(edge, Edge::Kick));
                    let speed = if kick { 63 } else { turn_floor };
                    if free_fall_y(row - 1. + base, setup(speed)) <= row + 1. {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(in super::super) fn timed_approach(
        &self,
        last: usize,
    ) -> impl Fn(Body, usize) -> bool + '_ {
        let variants = [const { OnceCell::new() }; 2];
        let opening = OnceCell::new();
        move |b: Body, here: usize| {
            if !b.regular() {
                return true;
            }
            let Some(i) = self.graph.index_of(b) else {
                return true;
            };
            let phase = microcells(b);
            // Specialize one opening microcell. Later cuts share its
            // suffix, while other launch phases retain the full window.
            let immune = b.total == 31;
            let fixed = if immune && here == 0 && phase.0 == phase.1 {
                Some(opening.get_or_init(|| {
                    (
                        phase.0,
                        self.approach_layers(last, Opening::Immune(Some(phase.0))),
                    )
                }))
            } else {
                opening.get()
            };
            let layers = if let Some((at, table)) = fixed
                && immune
                && (here > 0 || phase == (*at, *at))
            {
                table
            } else {
                variants[usize::from(immune)].get_or_init(|| {
                    let opening = if immune {
                        Opening::Immune(None)
                    } else {
                        Opening::Fresh
                    };
                    self.approach_layers(last, opening)
                })
            };
            layers[last - here][i].permits(b, phase)
        }
    }
}
