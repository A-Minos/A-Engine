//! Approaching two rows per beat from below. A missing turn costs
//! exactly one .05 lane per beat. Only gravity and rounding change
//! the residue within a lane. Price the first odd crossing, then
//! require a replayable route at that price before accepting a menu.
use super::super::{Edge, output_key};
use super::{
    Action, FirstLockTable, Graph, InputKey, Launch, Link, MAX_LOCK_RESETS, Plan, ROW,
    RealtimeGame, Search, Shafts, Step, TURN_STEP, Time, VecDeque, flight, free_fall_y,
    height_origin, minimum_probe, rotation_key,
};

#[derive(Clone, Copy)]
struct Charge {
    beat: usize,
    cell: u32,
    link: usize,
}

impl Charge {
    fn plan(self) -> Plan {
        Plan {
            prefix_phase: self.cell,
            prefix_beats: self.beat as u32,
            steps: Vec::new(),
        }
    }
}

struct Descent<'a> {
    graph: &'a Graph,
    game: &'a RealtimeGame,
    cell: u32,
    target: u32,
    short: f64,
    width: u32,
    // Until this age the flight may still be below full charge.
    young: usize,
    floor: i8,
    useful: Vec<usize>,
    launches: [u64; 10],
    gates: u64,
}

// Before the first paid fall, an overrun can preserve the raw phase
// only on an untouched support. After that, all launch cells are on
// the microcell grid and phase-preserving taps cost no time.
enum Opening<'a> {
    Trial { target: u32, through: usize },
    All { idle: usize, improve: &'a [u32] },
}

enum Source<'a> {
    Price,
    Trial(Charge),
    Charged(&'a [Option<Charge>]),
}

impl Descent<'_> {
    fn upper(&self, beats: u32) -> u32 {
        (self.short * f64::from(beats) + 0.5001) as u32
    }

    // Trial tries to pay the missing lanes directly. If that cannot
    // attain the bound, keep every pre-saturation charge and lane,
    // including all uncut flights. The strict window in solve ensures
    // that phases in one lane cross the same rows (LeakageLane).
    fn charge(&self, s: &mut Search<'_>, opening: Opening<'_>) -> Vec<Option<Charge>> {
        let g = self.game;
        let graph = self.graph;
        let at = |t| Time::from_ticks(g.now.ticks() + t as u64 * 5);
        let width = usize::from(64 - g.rotation_resets);
        let (end, idle) = match opening {
            Opening::Trial { through, .. } => (through, 0),
            Opening::All { idle, improve } => (improve.len() - 1, idle),
        };
        let mut heads = vec![None; end + 1];
        let mut arrivals = vec![Vec::new(); end + 1];
        let mut seen = vec![0u32; graph.len() * width];
        let mut queue = VecDeque::new();
        let origin = height_origin(g.game.active().piece) - 1.;
        for t in 0..=end {
            let now = at(t);
            seen.fill(0);
            if t <= idle {
                if t > 0 {
                    s.links
                        .push(Link::new(0, now, Action::Wait { soft: false }));
                }
                let link = if t == 0 { 0 } else { s.links.len() - 1 };
                arrivals[t].push((self.cell, 0usize, g.rotation_resets, link));
            }
            let mut seeds = std::mem::take(&mut arrivals[t]);
            seeds.sort_unstable_by_key(|p| p.0);
            for (cell, from, turns, link) in seeds {
                let lane = (cell - 1) / TURN_STEP;
                let mut debt = 0;
                let mut span = (end - t).min(10 - (now.ticks() % 50 / 5) as usize);
                let mut required = 0;
                let bit = match opening {
                    Opening::Trial { target, .. } => {
                        debt = cell.saturating_sub(target).div_ceil(TURN_STEP);
                        span = span.min(1);
                        1
                    }
                    Opening::All { improve, .. } if cell != self.cell => {
                        if cell - lane * TURN_STEP >= improve[t] {
                            continue;
                        }
                        if improve[t] != ROW {
                            required = lane as usize;
                        }
                        1 << lane
                    }
                    // No loss yet: the lifted opening can be just above
                    // the next lane even if a flight will borrow it back.
                    Opening::All { .. } => 1 << (ROW / TURN_STEP),
                };
                let mut admit = |i: usize, q: u8| {
                    if self.useful[i] == usize::MAX || u32::from(63 - q) * ((end - t) as u32) < debt
                    {
                        return false;
                    }
                    let x = &mut seen[i * width + usize::from(q - g.rotation_resets)];
                    let fresh = *x & bit == 0;
                    *x |= bit;
                    fresh
                };
                if !admit(from, turns) {
                    continue;
                }
                queue.push_back((from, turns, link));
                while let Some((i, q, parent)) = queue.pop_front() {
                    if q == 63 {
                        let reached = Charge {
                            beat: t,
                            cell,
                            link: parent,
                        };
                        if matches!(opening, Opening::All { .. }) {
                            heads[t].get_or_insert(reached);
                            continue;
                        }
                        if i == 0 {
                            heads[t] = Some(reached);
                            return heads;
                        }
                    }
                    let v = &graph.vertices[i];
                    let p = v.pose.0;
                    if required != 0 {
                        let room = (p.y - self.floor) as usize + 2 * (62 - q) as usize;
                        if usize::from(63 - q) * room.min(end - t) < required {
                            continue;
                        }
                    }
                    for &(j, edge) in graph.exits(v) {
                        let j = usize::from(j);
                        let turn = matches!(edge, Edge::Turn | Edge::Kick);
                        let next = (q + u8::from(turn)).min(63);
                        if !admit(j, next) {
                            continue;
                        }
                        let dest = graph.vertices[j].pose.0;
                        let action = if turn {
                            Action::Tap(rotation_key(p.rot, dest.rot))
                        } else {
                            let key = if dest.x < p.x {
                                InputKey::MoveLeft
                            } else {
                                InputKey::MoveRight
                            };
                            if p.y == dest.y {
                                Action::Tap(key)
                            } else {
                                Action::Slam(key)
                            }
                        };
                        queue.push_back((j, next, s.links.len()));
                        s.links.push(Link::new(parent, now, action));
                    }
                    if q == 63
                        || matches!(opening, Opening::Trial { .. }) && debt < u32::from(63 - q)
                    {
                        continue;
                    }
                    let base = origin - f64::from(p.y);
                    let ray = graph.below(v);
                    for dt in 1..=span {
                        let d = flight(now.ticks(), g.gravity, dt as u64)(q);
                        if d > ray.len() as f64 {
                            break;
                        }
                        let y = free_fall_y(base + f64::from(cell) / f64::from(ROW), d);
                        let moved = ((y - base) * f64::from(ROW)).round() as u32;
                        let j = ray[(moved / ROW) as usize - 1];
                        if self.useful[j] != usize::MAX {
                            arrivals[t + dt].push((moved % ROW, j, q, s.links.len()));
                            s.links.push(Link::new(
                                parent,
                                at(t + dt),
                                Action::Wait { soft: false },
                            ));
                        }
                    }
                }
            }
        }
        heads
    }

    // Lowest possible phase per cut. Before saturation grant the
    // largest loss for the duration. Later, ties depend on the slot
    // and the absolute integer row before the last fractional probe.
    fn leakage(&self, marks: &mut [Step], source: Source<'_>) -> Option<usize> {
        let g = self.game;
        let origin = height_origin(g.game.active().piece);
        let rate = |t: usize| t as u32 * self.upper(self.width) / self.width;
        let limit = marks.len() - 1;
        let unknown = Step {
            phase: ROW,
            ..Step::default()
        };
        let mut frame = match source {
            Source::Price => {
                marks[0] = Step {
                    phase: self.target,
                    ..Step::default()
                };
                0
            }
            Source::Trial(seed) => {
                marks[seed.beat] = Step {
                    phase: seed.cell,
                    ..Step::default()
                };
                seed.beat
            }
            Source::Charged(_) => {
                marks[0] = unknown;
                0
            }
        };
        while frame < limit {
            let slot = ((g.now.ticks() / 5 + frame as u64) % 10) as usize;
            let end = (frame + 10 - slot).min(limit);
            let prior = marks[end].phase;
            marks[frame + 1..=end].fill(unknown);
            for t in frame..end {
                if let Source::Charged(heads) = source
                    && let Some(Some(seed)) = heads.get(t)
                    && seed.cell < marks[t].phase
                {
                    marks[t] = Step {
                        phase: seed.cell,
                        ..Step::default()
                    };
                }
                let cell = marks[t].phase;
                if cell == ROW {
                    continue;
                }
                let early = t < self.young && matches!(source, Source::Price);
                let at = g.now.ticks() + 5 * t as u64;
                for dt in 1..=end - t {
                    let mut rows = self.launches[dt - 1];
                    if rows == 0 && !early {
                        break;
                    }
                    let full = 2. * dt as f64;
                    let d = flight(at, g.gravity, dt as u64)(63);
                    let amount = (full - d) * f64::from(ROW);
                    let lo = (amount + 0.4999) as u32;
                    let mut loss = if !early {
                        (amount + 0.5001) as u32
                    } else if dt == 1 && g.lock_resets < MAX_LOCK_RESETS {
                        // Effective age can trail wall time on support.
                        rate(t + 1) - rate(t)
                    } else {
                        self.upper(dt as u32)
                    };
                    let old = marks[t + dt];
                    if cell >= loss + old.phase && old.rows != 0 {
                        continue;
                    }
                    let mut gates = self.gates;
                    if !early && lo != loss {
                        let mut winners = 0;
                        let mut possible = rows;
                        while possible != 0 {
                            let i = possible.trailing_zeros();
                            possible &= possible - 1;
                            let base = (origin + 1. + full - f64::from(i)) * f64::from(ROW)
                                + f64::from(cell);
                            if !Shafts::wins(base, d - (full - 1.), ROW - loss + 1) {
                                winners |= 1 << i;
                            }
                        }
                        if cell >= lo {
                            gates &= winners;
                        }
                        if winners == 0 {
                            loss = lo;
                        } else if cell == lo && gates == 0 && rows != winners {
                            // An exact integer nudges to one, just like
                            // the bound of an unattainable extra wrap.
                            rows &= !winners;
                            loss = lo;
                        } else {
                            rows = winners;
                        }
                    }
                    if dt == 1 && gates != 0 && cell < loss {
                        marks[t + 1] = Step {
                            beats: 1,
                            rows: gates,
                            phase: ROW,
                        };
                        return Some(t + 1);
                    }
                    if cell < loss {
                        if matches!(source, Source::Trial(_)) {
                            continue;
                        }
                        rows = 0;
                    }
                    let left = cell.saturating_sub(loss).max(1);
                    if left < old.phase || left == old.phase && old.rows == 0 && rows != 0 {
                        marks[t + dt] = Step {
                            beats: dt,
                            rows,
                            phase: left,
                        };
                    }
                }
            }
            frame = end;
            // Every uncut flight ends by this boundary. Equal phases
            // can share all the remaining real launch choices.
            if matches!(source, Source::Trial(_))
                && frame >= self.young
                && marks[frame].phase == prior
            {
                return Some(limit);
            }
        }
        None
    }

    fn solve(
        &self,
        s: &mut Search<'_>,
        rise: bool,
        bound: usize,
        last: usize,
    ) -> Option<(usize, Plan)> {
        let loss = (self.short + 0.4999) as u32;
        let mut marks = Vec::new();
        let quoted = if !rise && (self.width != 1 || loss != self.upper(1)) {
            let end = last.min((self.target / loss + 1) as usize);
            marks.resize(end + 1, Step::default());
            let Some(cut) = self.leakage(&mut marks, Source::Price) else {
                if end as u64 == (s.deadline - self.game.now()).ticks() / 5 {
                    s.possible.clear();
                }
                return None;
            };
            cut
        } else {
            bound
        };
        let target = if rise && loss == 0 { 1 } else { self.target };
        let lanes = (self.cell - target).div_ceil(TURN_STEP) as usize;
        let through = if rise && loss == 0 {
            2
        } else if lanes <= usize::from(63 - self.game.rotation_resets) {
            lanes.min(1)
        } else {
            lanes.min(self.young)
        };
        let trial = self
            .charge(s, Opening::Trial { through, target })
            .into_iter()
            .flatten()
            .next()
            .filter(|h| h.beat < quoted);
        if marks.is_empty() {
            let seed = trial?;
            let mut plan = seed.plan();
            let rest = (quoted - seed.beat - 1) as u32;
            if rise {
                // Cell one survives arbitrarily many single cuts. Wrap
                // once just before a rise using a longer, uncut fall.
                let next = self.game.gravity + crate::rules::GRAVITY_STEP;
                let gain = ((flight(0, next, 1)(63) - 2.) * f64::from(ROW) + 0.5001) as u32;
                let tail = (2..=rest.min(10)).find(|&d| {
                    (self.short * f64::from(d) + 0.4999) as u32 >= 2
                        && self.upper(d) <= gain + 1
                        && self.launches[d as usize - 1] != 0
                })?;
                if self.upper(1) > 1 || seed.cell > (rest - tail) * loss + 1 {
                    return None;
                }
                if rest > tail {
                    plan.push(
                        Step {
                            beats: 1,
                            rows: self.launches[0],
                            phase: 1,
                        },
                        rest - tail,
                    );
                }
                plan.steps.push((
                    Step {
                        beats: tail as usize,
                        rows: self.launches[tail as usize - 1],
                        phase: ROW + 1 - self.upper(tail),
                    },
                    1,
                ));
            } else {
                let phase = seed.cell.checked_sub(loss * rest)?;
                if phase >= loss {
                    return None;
                }
                plan.push(
                    Step {
                        beats: 1,
                        rows: self.launches[0],
                        phase: phase.max(1),
                    },
                    rest,
                );
            }
            plan.push(
                Step {
                    beats: 1,
                    rows: self.gates,
                    phase: ROW,
                },
                1,
            );
            return Some((seed.link, plan));
        }
        let mut heads = Vec::new();
        let time = if trial
            .is_some_and(|h| self.leakage(&mut marks[..=quoted], Source::Trial(h)) == Some(quoted))
        {
            quoted
        } else {
            let idle = if self.game.lock_resets >= MAX_LOCK_RESETS {
                0
            } else if self.graph.vertices[0].below.is_empty() {
                9
            } else {
                return None;
            };
            let end = self.young + idle;
            if end as u32 * self.upper(self.width) >= self.target.min(TURN_STEP) * self.width {
                return None;
            }
            // Any initial wait longer than nine beats can be shifted
            // earlier by a frame at identical gravity. A slow prefix
            // only matters if it can still improve a charged label.
            let mut improve = vec![ROW; end + 1];
            if let Some(h) = trial {
                for t in (h.beat..=end).rev() {
                    let span =
                        (end - t).min(10 - ((self.game.now.ticks() / 5 + t as u64) % 10) as usize);
                    improve[t] = (1..=span).fold(marks[t].phase, |x, n| {
                        x.max(improve[t + n] + self.upper(n as u32))
                    });
                }
            }
            heads = self.charge(
                s,
                Opening::All {
                    idle,
                    improve: &improve,
                },
            );
            if let Some(h) = trial
                && heads[h.beat].is_none_or(|other| h.cell <= other.cell)
            {
                heads[h.beat] = Some(h);
            }
            marks.resize(last + 1, Step::default());
            let Some(cut) = self.leakage(&mut marks, Source::Charged(&heads)) else {
                if last as u64 == (s.deadline - self.game.now()).ticks() / 5 {
                    s.possible.clear();
                }
                return None;
            };
            cut
        };
        // Reuse the tail of the table for the forward sequence.
        let mut i = time;
        let mut start = time + 1;
        while marks[i].beats != 0 {
            let step = marks[i];
            if step.rows == 0 {
                return None;
            }
            start -= 1;
            marks[start] = step;
            i -= step.beats;
        }
        let seed = if heads.is_empty() { trial? } else { heads[i]? };
        let mut plan = seed.plan();
        for &step in &marks[start..=time] {
            plan.push(step, 1);
        }
        Some((seed.link, plan))
    }
}

impl Graph {
    // All productive approaches retain their charge and every live
    // entrance needs an odd row at full speed. The final batch can
    // share a single prefix exactly when all its locks are settled.
    pub(in super::super) fn decline(
        &self,
        s: &mut Search<'_>,
        exits: &[(u32, f64, usize)],
        cell: u32,
        short: f64,
        deadline: u64,
        terminal: impl Fn(usize) -> bool,
    ) -> bool {
        let g = s.initial;
        let loss = (short + 0.4999) as u32;
        if loss >= TURN_STEP {
            return false;
        }
        let stable = g.clock().stable_ticks() / 5;
        let origin = height_origin(g.game.active().piece);
        let upper = |n: u32| (short * f64::from(n) + 0.5001) as u32;
        let rise = upper(1) < 2
            || loss == 1
                && exits.iter().all(|&(gap, _, i)| {
                    let row = origin - f64::from(self.vertices[i].pose.0.y);
                    let low = (row * f64::from(ROW) + 1.) / f64::from(ROW);
                    gap != ROW
                        || (0..10).all(|slot| {
                            free_fall_y(low, flight(slot * 5, g.gravity, 1)(63) - 1.) > row + 1.
                        })
                });
        let mut ports = Vec::new();
        let mut gates = 0;
        let door = if rise { 3 * ROW } else { ROW };
        for &(gap, room, i) in exits {
            // A three-row support cannot take a whole two-beat flight.
            if gap != ROW && room >= 4. {
                return false;
            }
            if gap == door {
                let v = &self.vertices[i];
                ports.push((i, self.below(v)[(gap / ROW - 1) as usize]));
                gates |= 1u64 << (v.pose.0.y + 3);
            }
        }
        if rise && (ports.is_empty() || deadline <= stable) {
            s.possible.clear();
            return true;
        }
        if ports.is_empty() {
            return false;
        }
        let mut width = 1;
        for n in 2..=10 {
            if upper(n) * width > upper(width) * n {
                width = n;
            }
        }
        // The crossing is strict, even if an integer was nudged back
        // to cell one. A first payment beyond a small residue forces
        // the next whole lane (DeclineBound.target).
        let mut target = (cell - 1) % TURN_STEP + 1;
        if target < loss && cell > target {
            target += TURN_STEP;
        }
        let bound = if rise {
            stable + 1
        } else {
            u64::from(target * width / upper(width) + 1)
        };
        if bound <= 20 || !rise && bound > stable {
            return false;
        }
        if bound > deadline {
            s.possible.clear();
            return true;
        }
        if !s.possible.is_subset(&self.at_entry(&ports)) {
            return false;
        }
        let mut gates_at = vec![false; self.len()];
        for &(i, _) in &ports {
            gates_at[i] = true;
        }
        let mut useful = self.productive(g, &gates_at, None);
        let mut launches = [0; 10];
        let mut floor = g.game.active().y;
        let mut lift = 0;
        for (i, v) in self.vertices.iter().enumerate() {
            if useful[i] == usize::MAX || terminal(i) {
                useful[i] = usize::MAX;
                continue;
            }
            floor = floor.min(v.pose.0.y);
            if v.min_charge <= g.rotation_resets {
                for &(j, _) in self.exits(v) {
                    let j = usize::from(j);
                    if useful[j] != usize::MAX && !terminal(j) {
                        lift = lift.max(self.vertices[j].pose.0.y - v.pose.0.y);
                    }
                }
            }
            for slot in launches.iter_mut().take(v.below.len() / 2) {
                *slot |= 1 << (v.pose.0.y + 3);
            }
        }
        // Spend the available height first at the cheapest charge.
        // Even the first whole step normalizes a restored fraction.
        let mut budget = (u32::from(g.game.active().y.abs_diff(floor)) + 1) * ROW - cell - 1;
        let mut young = 0;
        for q in g.rotation_resets..63 {
            let price = (minimum_probe(g.gravity, q) * f64::from(ROW) - 0.5001) as u32;
            young += budget / price;
            budget = budget % price
                + (if q == g.rotation_resets {
                    lift as u32
                } else {
                    2
                }) * ROW;
        }
        let slope = Descent {
            graph: self,
            game: g,
            cell,
            target,
            short,
            width,
            young: young.max(1) as usize,
            floor,
            useful,
            launches,
            gates,
        };
        let mark = s.links.len();
        let from = s.out.inputs.len();
        let landing = slope
            .solve(s, rise, bound as usize, stable.min(deadline) as usize)
            .and_then(|(link, path)| self.bounce(s, Launch::Charged(link), &ports, &path, 2));
        s.links.truncate(mark);
        let Some(game) = landing else {
            s.out.inputs.truncate(from);
            return s.possible.is_empty();
        };
        let prefix = from..s.out.inputs.len();
        let mut suffixes = FirstLockTable::default();
        game.first_locks_into(game.now(), &mut suffixes);
        let mut ready = Vec::new();
        for item in suffixes.iter() {
            let key = (item.used_hold, output_key(&item.state, item.spin));
            if s.possible.contains(&key) {
                ready.push((key, item));
            }
        }
        if ready.len() != s.possible.len() {
            s.out.inputs.truncate(from);
            return false;
        }
        s.possible.clear();
        s.out.shared.get_or_insert_default().prefix = prefix;
        for (key, item) in ready {
            let start = s.out.inputs.len();
            s.out.inputs.extend_from_slice(item.inputs);
            s.locks
                .insert(key, item.map_inputs(|_| start..s.out.inputs.len()));
        }
        true
    }
}
