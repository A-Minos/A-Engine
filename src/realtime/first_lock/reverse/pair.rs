//! Check the opening of a climb when the witness pass misses.
//! Bound the first launch by the turns retained on the second departure.
//! The ordinary reverse levels allow extra charge from unrelated exits.
use super::{Edge, MAX_LOCK_RESETS, Need, Slice, VecDeque, flight};
use crate::realtime::free_fall_y;

const PAD: f64 = 1e-9;

// Taps translate by whole rows or reset to .1. The first slam may also
// round a restored fraction; further whole steps keep it on that grid.
// Pad both sides of the round for the floating-point translations.
fn upper(phase: f64) -> f64 {
    phase.max(free_fall_y(phase + PAD, 1.) - 1.) + PAD
}

// Independent bounds at the first departure. A slam can round the
// height, spend the high starting fraction, and reset local speed.
// The last three minima distinguish which lifetime turns remain.
#[derive(Clone, Copy, PartialEq)]
struct Launch {
    height: f64,
    rounded: f64,
    turns: u8,
    intact: u8,
    regular: u8,
    resets: u8,
    regular_resets: u8,
    kick_phase: bool,
    raw: u8,
    moved: u8,
    reset: u8,
}

impl Launch {
    // To keep a fraction below .1, the first kick needs immunity.
    // Either the launch retained it at that speed, or it picked up
    // at least .1. A new record could have cleared the extra speed.
    fn skips(self, rows: usize, phase: f64, low: bool, step: impl Fn(u8) -> f64) -> bool {
        let gate = (rows + 1) as f64 - 0.4999 / f64::from(super::ROW);
        let d = step(self.turns);
        d + phase >= gate
            || low
                && d + 0.1 >= gate
                && (self.intact == u8::MAX || step(self.intact) + phase >= gate)
    }

    fn retains(self, cap: u8, rows: usize, capped: bool, step: impl Fn(u8) -> f64) -> bool {
        if self.intact > cap {
            return false;
        }
        // One whole probe crosses two rows, so a single row of
        // clearance requires a partial step. On longer capped rays
        // even the highest raw launch must reach support without
        // overshooting. Use the actual row to resolve half-cell ties.
        if !capped || rows == 1 {
            return step(self.intact) < rows as f64;
        }
        let room = (rows - 1) as f64;
        let top = self.height.ceil();
        (self.intact..=cap)
            .rev()
            .map(step)
            .find(|&d| d <= room)
            .is_some_and(|d| free_fall_y(top, d) > top + room)
    }
}

fn launch_cell(phase: f64, pad: f64) -> u32 {
    ((phase * f64::from(super::ROW) + pad) as u32).clamp(1, super::ROW - 1)
}

// To stop just short of a whole row the last beat must lose at least
// 1.5 microcells: even cell one would otherwise nudge past the integer.
// At this charge the shortfall is at most `short`, and a later rise
// only closes the entrance. Until then all natural beats drift strictly
// backwards modulo .05. A kick restarts on the grid; whole slams and
// blocked probes preserve the cell. Count the first possible nudge too.
pub(super) fn skips_air(g: &super::RealtimeGame, phase: f64, short: f64, beats: u64) -> bool {
    if short <= 1.4999 {
        return true;
    }
    // A whole first probe quantizes the raw launch separately. Each
    // uncut wait then rounds only its last fraction, so half a cell
    // per beat covers both directions for any subdivision.
    let budget = beats as f64 * (short + 0.5001);
    if budget >= f64::from(super::TURN_STEP) {
        return false;
    }
    let stable = g.clock().stable_ticks() / 5 >= beats;
    let steps = u32::from(63 - g.rotation_resets.max(30));
    let misses = |pad| {
        let cell = launch_cell(phase, pad) - 1;
        // With less than a step of drift, each whole .05 in the
        // opening must be spent before the gate (or the first nudge).
        // Earlier beats can spend at most the missing boost steps.
        // At fixed gravity they also lose at least short - .5001 each:
        // passing the grid point strictly cannot leave cell one there.
        let prior = (cell / super::TURN_STEP).div_ceil(steps.max(1));
        let gap = cell % super::TURN_STEP;
        f64::from(gap) >= budget
            || stable && f64::from(gap + 1) < f64::from(prior) * (short - 0.5001)
    };
    misses(0.4999) && misses(0.5001)
}

// A one-row airborne exit has to spend the starting phase as
// shortfall from two rows per beat. On this path no record clears
// the boost. Price every beat at the least charge at the gate,
// then refund the turns that could still be missing on approach.
fn spends_phase(g: &super::RealtimeGame, cut: u64, turns: u8, cell: u32, floor: i8) -> bool {
    use super::{ROW, TURN_STEP, minimum_probe};
    let phase = if g.total_rotations <= 30 {
        cell.min(ROW / 10)
    } else {
        cell
    };
    let loss = |gravity| ((2. - minimum_probe(gravity, turns)) * f64::from(ROW) + 0.5001).max(0.);
    let first = (g.clock().stable_ticks() / 5).min(cut);
    let mut spent = first as f64 * loss(g.gravity)
        + (cut - first) as f64 * loss(g.gravity + crate::rules::GRAVITY_STEP);
    if spent >= f64::from(phase) {
        return true;
    }
    // Up to the next charge, each turn could lift two rows and
    // every live landing still lies above the shaft floor. Count
    // from the last kick reset if it replaced the original phase.
    let rate = minimum_probe(g.gravity, g.rotation_resets) - 0.000001;
    let room =
        f64::from(g.game.active().y) - f64::from(floor) + 1. - f64::from(phase) / f64::from(ROW);
    for charge in g.rotation_resets.max(30)..turns {
        let rows = room + 2. * f64::from(charge - g.rotation_resets);
        let beats = (rows / rate).floor().clamp(0., (cut - 1) as f64);
        spent += beats * f64::from(TURN_STEP);
    }
    spent >= f64::from(phase)
}

impl super::Graph {
    // An immune tap translates the raw height by whole rows. The first
    // successful double probe of an instant shift needs two free rows
    // and lands on cell one. A blocked attempt is just a plain shift.
    // Keep those raw parents beyond all priced layers: the same pose
    // and charge can recur after the slam with a different phase.
    pub(super) fn double_slams(
        &self,
        turns: u8,
        raw: usize,
        prev: &mut [usize],
    ) -> Vec<(u32, u8, usize, usize)> {
        let mut seeds = Vec::new();
        if !self.boundary {
            return seeds;
        }
        prev[raw..].fill(usize::MAX);
        let mut queue = VecDeque::from([(0usize, turns, 0usize)]);
        while let Some((i, charge, parent)) = queue.pop_front() {
            if prev[raw + i] != usize::MAX {
                continue;
            }
            prev[raw + i] = parent;
            let slot = if i == 0 { 0 } else { raw + i };
            let v = &self.vertices[i];
            for &(j, edge) in self.exits(v) {
                let j = usize::from(j);
                if matches!(edge, Edge::Slam) {
                    if self.vertices[j].pose.0.y + 1 < v.pose.0.y {
                        seeds.push((1, charge, j, slot));
                    }
                } else if prev[raw + j] == usize::MAX {
                    if matches!(edge, Edge::Shift) {
                        queue.push_front((j, charge, slot));
                    } else {
                        queue.push_back((j, (charge + 1).min(63), slot));
                    }
                }
            }
        }
        seeds
    }

    // Before pricing individual cuts, try the same test at full charge
    // over the entire query. Grant all other falls, including contacts
    // and approaches that could have cleared their boost at a new low.
    pub(in super::super) fn preprice_shaft(
        &self,
        g: &super::RealtimeGame,
        deadline: u64,
        pending: &mut super::super::Pending,
    ) -> bool {
        let full = super::minimum_probe(g.gravity, 63);
        if full >= 2.
            || pending.values().flatten().nth(1).is_none()
            || super::minimum_probe(g.gravity, g.rotation_resets) < 1.
        {
            return false;
        }
        let root = super::Body::read(g, true);
        let short = (2. - full) * f64::from(super::ROW);
        let drift = skips_air(g, root.phase(), short, deadline);
        let cell = launch_cell(root.phase(), 0.4999);
        let spends = |cut, floor| spends_phase(g, cut, 63, cell, floor);
        let coast = root.total == 31
            && root.resets + 1 == MAX_LOCK_RESETS
            && (11..=u64::from(super::ROW / super::TURN_STEP)).contains(&deadline);
        if !drift && spends(if coast { 10 } else { deadline }, root.pose.y) {
            return false;
        }
        let mut seen = vec![false; self.len()];
        let mut stack = vec![0];
        seen[0] = true;
        while let Some(i) = stack.pop() {
            let v = &self.vertices[i];
            let ray = self.below(v);
            let skip = ray.len() > 1 && !v.may_recharge && v.min_charge == 63;
            let mut offer = |j: usize| {
                if !seen[j] {
                    seen[j] = true;
                    stack.push(j);
                }
            };
            for &(j, _) in self.exits(v) {
                offer(usize::from(j));
            }
            for &j in &ray[usize::from(skip)..] {
                offer(j);
            }
        }
        if !seen.contains(&false) {
            return false;
        }
        let mut earliest = None;
        if !drift {
            // A first exit from this set has to use one of the skipped
            // airborne steps. Grant all earlier falls, even those that
            // pass straight through a skipped row without stopping.
            for (i, v) in self.vertices.iter().enumerate() {
                if seen[i] && self.below(v).first().is_some_and(|&j| !seen[j]) {
                    stack.push(i);
                }
            }
            let mut feed = vec![false; self.len()];
            let mut floor = root.pose.y;
            while let Some(i) = stack.pop() {
                if feed[i] {
                    continue;
                }
                feed[i] = true;
                let v = &self.vertices[i];
                floor = floor.min(v.pose.0.y);
                stack.extend(v.above());
                stack.extend(self.incoming(v).iter().map(|&(j, _)| usize::from(j)));
            }
            if spends(deadline, floor) {
                // Frame prices cover only the first ten beats. If the
                // whole batch needs a later entrance, this lower bound
                // already dominates them. Trial or exact search still
                // has to find every witness.
                if !coast || spends(10, floor) {
                    return false;
                }
                let mut price = deadline as u16;
                while price > 11 && spends(u64::from(price - 1), floor) {
                    price -= 1;
                }
                earliest = Some(price);
            }
        }
        let reached = self
            .vertices
            .iter()
            .zip(seen)
            .filter_map(|(v, live)| live.then_some(v.target))
            .collect::<super::VisitSet<_>>();
        if let Some(price) = earliest {
            if pending.values().flatten().any(|key| reached.contains(key)) {
                return false;
            }
            while let Some(group) = pending.first_entry()
                && *group.key() < price
            {
                let mut keys = group.remove();
                pending.entry(price).or_default().append(&mut keys);
            }
            return true;
        }
        pending.retain(|_, keys| {
            keys.retain(|key| reached.contains(key));
            !keys.is_empty()
        });
        // A single surviving opening can go straight to its exact cut.
        pending.is_empty() || pending.len() == 1 && pending.get(&1).is_some_and(|k| k.len() == 1)
    }

    // On a regular route with no record and a whole opening probe,
    // does every unblocked natural wait spend at least `rows` per beat?
    // Blocked probes only translate the height by whole steps.
    pub(super) fn pays_rows(&self, g: &super::RealtimeGame, rows: usize, beats: u64) -> bool {
        use super::{ROW, minimum_probe};
        let whole = rows as f64;
        let rate = |turns| minimum_probe(g.gravity, turns);
        // The first whole step leaves at least one microcell. A
        // deficit below 1.5 cells still rounds up to the integer,
        // then nudges past it, even over the longest uncut wait.
        let longest = beats.min(10) as f64;
        let mut paid = true;
        let mut span = [(i8::MIN, i8::MAX); 64];
        for v in &self.vertices {
            let turns = v.min_charge.max(g.rotation_resets);
            let least = rate(turns);
            let room = f64::from(v.controls.clearance);
            if least < whole && least <= room {
                if paid {
                    // The column may be too short for a second beat.
                    // At a tie the first whole step can leave cell one
                    // either by nudging an integer or by rounding to it.
                    let duration = ((room + PAD) / least).floor().min(longest);
                    let deficit = (whole - least) * duration * f64::from(ROW);
                    let base =
                        super::super::height_origin(v.pose.0.piece) - 1. - f64::from(v.pose.0.y);
                    paid = deficit <= 1.4999
                        || duration == 1.
                            && deficit <= 1.5001
                            && free_fall_y(base, least) > base + whole
                            && free_fall_y(base + 0.000001, least) > base + whole;
                }
                let (top, bottom) = &mut span[usize::from(turns)];
                *top = (*top).max(v.pose.0.y);
                *bottom = (*bottom).min(v.pose.0.y - v.controls.clearance as i8);
            }
        }
        if paid {
            return true;
        }

        // At the first shortfall the rate is below `whole`. Earlier
        // rates were no higher, so they cannot have wrapped the phase
        // upwards. The deficit must spend the initial cell or a kick's
        // .1. Count half a microcell per beat for rounding down.
        let root = super::Body::read(g, true);
        let mut reserve = (root.phase() * f64::from(ROW) + 0.4999).floor().max(1.);
        if root.total <= 30 {
            reserve = reserve.min(f64::from(ROW / 10));
        }
        let mut top = i8::MIN;
        let mut bottom = i8::MAX;
        let mut elapsed = 0;
        let stable = g.clock().stable_ticks() / 5;
        for turns in g.rotation_resets..=63 {
            let speed = rate(turns);
            if speed >= whole {
                break;
            }
            // At fixed charge below saturation there is no turn to
            // lift the piece. All these waits, including the first
            // failing one, fit between the highest possible launch
            // and the lowest support with at most this minimum charge.
            let (hi, lo) = span[usize::from(turns)];
            top = top.max(hi);
            bottom = bottom.min(lo);
            if top < bottom {
                continue;
            }
            // Fill the earliest beats with the lowest available
            // charges. This minimizes both charge and gravity at
            // each beat. No uncut flight straddles the first rise.
            let mut duration = beats - elapsed;
            if turns < 63 {
                duration = duration.min(((f64::from(top - bottom) + PAD) / speed) as u64);
            }
            let opening = duration.min(stable.saturating_sub(elapsed));
            reserve -= opening as f64 * ((whole - speed) * f64::from(ROW) + 0.5001);
            if duration > opening {
                let raised = minimum_probe(g.gravity + crate::rules::GRAVITY_STEP, turns);
                reserve -= (duration - opening) as f64
                    * ((whole - raised) * f64::from(ROW) + 0.5001).max(0.);
            }
            elapsed += duration;
            if reserve <= 0. {
                return false;
            }
        }
        true
    }
}

impl Slice<'_> {
    // The unlock cut is already settled. A slam can shed the inherited
    // charge before a climb through two one-row contacts.
    pub(in super::super) fn try_reset(&self, search: &mut super::super::Search<'_>, cut: usize) {
        if self.first_slam != Some(0) || self.game.gravity >= 10. {
            return;
        }
        // A mixed batch can share the cells, not the opening. Try the
        // replacement from spawn; a miss leaves both branches pending.
        let hold_first = !self.game.game.hold_used() && search.possible.iter().any(|key| key.0);
        if cut == 3 && (hold_first || !super::charged_rim(super::Body::read(self.game, true))) {
            return;
        }
        if self.safety || hold_first {
            self.pair_flight(
                search,
                0,
                cut,
                &super::aperture::Chamber::Record { hold_first },
            );
        }
    }
    // Use the one-beat cone as a cut in the graph. Check its boundary
    // and the terminal boundary directly: even a geometric shortcut to
    // support can be closed by the reset cap.
    fn forced_crossings(&self, cut: usize) -> bool {
        use super::{ROW, TURN_STEP};
        let graph = self.graph;
        let g = self.game;
        let root = super::Body::read(g, true);
        let phase = root.phase();
        if graph.boundary && (!self.boundary_filter || phase < 0.5) {
            return false;
        }
        let start = (phase * f64::from(ROW) + 0.4999) as u32;
        let stride = |gravity: f64| (gravity * 100_000. + 0.4999) as u32;
        let first = stride(g.gravity);
        let mut clock = g.clock();
        clock.advance(1);
        let second = stride(clock.gravity);
        // At a restored speed even an opening inside the chamber
        // may have to leave it for a new low. Two airborne one-row
        // flights cannot pay three rows with no fresh kick between.
        if cut == 2
            && !graph.boundary
            && root.total == 31
            && root.turns > 30
            && start + first + second >= 3 * ROW
            && self.reentry_price() == Some(3)
        {
            return true;
        }
        // A frame rise to 20G can leave only the opening beat. Even
        // before that rise, a single adjustment cannot open the gate
        // if it drifts strictly back from the .05 grid and the combined
        // shortfall stays within that step. Kicks restart on the grid.
        let gap = 2 * ROW - first;
        let grid = start.next_multiple_of(TURN_STEP);
        let single = cut == 1
            || second + 1 >= 2 * ROW
            || cut == 2
                && grid - start + 2 * gap <= TURN_STEP
                && (phase * f64::from(ROW) + 0.5001) as u32 <= grid
                && g.gravity * 100_000. + 0.5001 < f64::from(2 * ROW);
        let origin = super::super::height_origin(root.pose.piece) - 1.;
        let rows = |mask| super::super::set_lanes(mask).map(|i| i as i8 - 3);
        let misses = move |exits, residue| {
            let last = flight(clock.now.ticks(), clock.gravity, 1)(0);
            rows(exits).all(|y| {
                let base = origin - f64::from(y);
                free_fall_y(base + residue, last) > base + 2.
            })
        };
        if !single && self.levels[1].get(0) != Need::NEVER {
            // Already inside the one-beat cone: spend the first beat
            // adjusting phase, not entering a second gate. A gap wider
            // than one boost step plus rounding admits a full grid step.
            if cut != 2 || !root.regular() || start < gap || second + TURN_STEP + 2 < 2 * ROW {
                return false;
            }
            let Some((approaches, exits)) = self.shaft_rows() else {
                return false;
            };
            // A blocked approach or a whole slam retains the launch
            // cell. Require raw translations to round alike before
            // sharing the same starting fraction across all rows.
            let mut cell = None;
            for y in rows(approaches) {
                let base = origin - f64::from(y);
                let raw = base + phase;
                let p = ((free_fall_y(raw, 1.) - base - 1.) * f64::from(ROW)).round() as u32;
                if raw - base != phase || *cell.get_or_insert(p) != p {
                    return false;
                }
            }
            let Some(cell) = cell else { return false };
            let step = flight(g.now.ticks(), g.gravity, 1);
            let kick = (root.total <= 30 && cell != ROW / 10).then_some(ROW / 10);
            // Without a record every adjustment carries its boost into
            // the entrance, which needs space for at least cell one.
            let retained = self.shaft_floor().is_some_and(|low| root.low <= low);
            let mut residue = 1f64;
            for p in std::iter::once(cell).chain(kick) {
                let fraction = f64::from(p) / f64::from(ROW);
                residue = residue.min(fraction);
                for boost in 0..=33 {
                    let extra = boost * TURN_STEP;
                    if retained && second + extra + 1 >= 2 * ROW {
                        break;
                    }
                    // One extra cell can wrap to the integer nudge.
                    let low = (p + first + extra) % ROW;
                    if low + 1 < ROW && low + second >= 2 * ROW {
                        continue;
                    }
                    let distance = step(30 + boost as u8);
                    for y in rows(approaches) {
                        let raw = origin - f64::from(y) + fraction;
                        residue = residue.min(free_fall_y(raw, distance).rem_euclid(1.));
                    }
                }
            }
            return misses(exits, residue);
        }
        // Two one-row airborne flights cannot cover three rows.
        // With one beat in between, its landing must still be in layer
        // one. It can't lose charge before the exit, so the adjustment
        // is at most two rows (or preserves phase on a blocked probe).
        // Five rows in all therefore rule out even that split.
        let pair = first + second;
        let need = if single {
            gap
        } else if cut == 3 {
            if pair < 3 * ROW {
                return false;
            }
            clock.advance(1);
            (5 * ROW).saturating_sub(pair + stride(clock.gravity))
        } else {
            (3 * ROW).saturating_sub(pair)
        };
        // Rounding the two flights can add at most two microcells
        // to a launch at cell one. Resolve such ties on the real rows.
        let tied = !single && cut == 2 && (2..=3).contains(&need) && start > 0;
        if !tied && need > 1 && (start < need || g.total_rotations <= 30 && need > ROW / 10) {
            return false;
        }
        let outside = if single { 1 } else { 2 };
        let layer = |i| {
            if self.levels[0].get(i) != Need::NEVER {
                0
            } else if single || self.levels[1].get(i) != Need::NEVER {
                1
            } else {
                2
            }
        };
        if graph.lowered.iter().any(|&i| layer(i) != outside) {
            return false;
        }
        let floors = &self.floors.as_ref().unwrap().uncapped;
        let mut ceiling = g.game.active().y;
        let mut entry = i8::MAX;
        let mut exits = 0u64;
        let mut queue = VecDeque::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            let from = layer(i);
            if from == 0 {
                continue;
            }
            if from == outside {
                ceiling = ceiling.max(v.pose.0.y);
            } else if v.pose.0.y < g.lowest_y {
                return false;
            }
            if graph.exits(v).iter().any(|&(j, _)| layer(j.into()) < from) {
                return false;
            }
            let ray = graph.below(v);
            for (n, &j) in ray.iter().enumerate() {
                let to = layer(j);
                if to >= from {
                    continue;
                }
                if ray.len() == 1
                    && !self.goal[j]
                    && floors[i] >= cut
                    && graph.vertices[j].pose.0.y >= v.highest_low
                {
                    continue;
                }
                if n != 0 || ray.len() == 1 || from > to + 1 {
                    return false;
                }
                if from == outside {
                    entry = entry.min(v.pose.0.y);
                    queue.push_back(i);
                } else {
                    exits |= 1 << (v.pose.0.y + 3);
                }
            }
        }
        if queue.is_empty() || !single && exits == 0 {
            return true;
        }
        // At the exterior ceiling above the start, every approach has
        // kicked. If .1 skips the first gate, that kick required immunity.
        let row = origin - f64::from(entry);
        let check_turns = !single
            && g.total_rotations <= 30
            && !(entry == ceiling
                && entry > g.game.active().y
                && free_fall_y(row + 0.1, super::minimum_probe(g.gravity, 0)) > row + 2.);
        // Use the least residue from any first entrance at every exit.
        // Whole slams and immune taps preserve that microcell, and the
        // first whole probe normalizes it before the final partial step.
        let needs_phase = if tied {
            let first = flight(g.now.ticks(), g.gravity, 1)(0);
            let residue = queue.iter().fold(1., |lo: f64, &i| {
                let base = origin - f64::from(graph.vertices[i].pose.0.y);
                lo.min(free_fall_y(base + 0.000001, first) - (base + 1.))
            });
            !misses(exits, residue)
        } else {
            need > 1
        };
        if needs_phase && start < need {
            return false;
        }
        let check_round = needs_phase && !root.regular();
        if !check_turns && !check_round {
            return true;
        }
        // A record cannot refund lifetime turns. Grant every descent
        // for free, including the extra beat before the first crossing.
        // At an upper tie also check each possible translation: a first
        // slam crossing two rows could supply just one microcell.
        let mut recharge = false;
        let mut turns = vec![u8::MAX; graph.len()];
        for &i in &queue {
            turns[i] = g.total_rotations.min(31) as u8;
        }
        while let Some(i) = queue.pop_front() {
            let v = &graph.vertices[i];
            if check_round {
                let base = origin - f64::from(v.pose.0.y);
                let y = base + phase;
                if y - base != phase || free_fall_y(y, 1.) > base + 2. {
                    return false;
                }
            }
            let cost = turns[i];
            // To arrive with a fresh kick after a record, even the
            // turns from that low back to the gate must fit. Reaching
            // a different orientation at the low also costs a turn.
            if v.pose.0.y < g.lowest_y
                && cost + u8::from(v.pose.0.rot != graph.vertices[0].pose.0.rot) <= 30
            {
                recharge = true;
            }
            let mut offer = |j: usize, turn| {
                let n = (cost + u8::from(turn)).min(31);
                if n < turns[j] && (check_round || n <= 30) {
                    turns[j] = n;
                    if turn {
                        queue.push_back(j);
                    } else {
                        queue.push_front(j);
                    }
                }
            };
            for &(j, edge) in graph.incoming(v) {
                offer(usize::from(j), matches!(edge, Edge::Turn | Edge::Kick));
            }
            for j in v.above() {
                offer(j, false);
            }
        }
        if !check_turns {
            return true;
        }
        if graph.lowered.iter().any(|&j| turns[j] <= 30) {
            return false;
        }
        if turns[0] > 30 {
            return true;
        }
        // Consider the last entrance. From there to the exit the
        // piece stays in layer one and keeps every rotation. A kick
        // lifts at most two rows; the first crossing already lost one.
        let exit = rows(exits).next().unwrap();
        let climb = ((exit - ceiling + 1).max(0) as u8).div_ceil(2);
        let inherited = (g.rotation_resets + turns[0] - root.total + climb).min(63);
        !recharge && second + u32::from(inherited.saturating_sub(30)) * super::TURN_STEP >= 2 * ROW
    }

    // Remove the clock, keeping the minimum phase at each charge.
    // A larger phase might reach an extra row, so grant every row in
    // the segment's full range. Only keep saturated routes when the
    // caller hasn't already ruled out all entrances at full charge.
    pub(super) fn charge_entry(
        &self,
        cut: usize,
        cell: u32,
        slams: &[(u32, u8, usize, usize)],
        saturated: bool,
    ) -> bool {
        use super::{ROW, TURN_STEP};
        let g = self.game;
        let graph = self.graph;
        let mut full_loss = 0;
        if graph.boundary {
            // Include half a microcell for the last partial step. A
            // frame rise in this window can only open a third row at
            // full charge, never one turn below it.
            let short = (2. - super::minimum_probe(g.gravity, 63)) * f64::from(ROW);
            full_loss = (short + 0.5001).ceil() as u32;
            let mut clock = g.clock();
            clock.advance((cut - 1) as u16);
            if saturated && clock.gravity >= 3.5 || cut as u32 * full_loss > TURN_STEP {
                return true;
            }
        }
        let mut phase = vec![ROW; graph.len()];
        let mut next = phase.clone();
        phase[0] = cell;
        let mut stack = vec![0];
        let total = g.total_rotations.min(31) as u8;
        for turns in g.rotation_resets..63 + u8::from(saturated) {
            for &(_, speed, i, _) in slams {
                if speed == turns && phase[i] > 1 {
                    phase[i] = 1;
                    stack.push(i);
                }
            }
            let loss = full_loss + u32::from(63 - turns) * TURN_STEP;
            let boost = u32::from(turns.saturating_sub(30)) * TURN_STEP;
            let fresh = total + (turns - g.rotation_resets) <= 30;
            while let Some(i) = stack.pop() {
                if self.levels[0].get(i) != Need::NEVER {
                    return true;
                }
                if !graph.boundary && self.limit(i, cut) < Some(turns) {
                    continue;
                }
                let v = &graph.vertices[i];
                let from = phase[i];
                let mut offer = |j: usize, p| {
                    if phase[j] > p {
                        phase[j] = p;
                        stack.push(j);
                    }
                };
                for &(j, e) in graph.exits(v) {
                    let j = usize::from(j);
                    if turns < 63 && matches!(e, Edge::Turn | Edge::Kick) {
                        let reset = fresh && matches!(e, Edge::Kick);
                        next[j] = next[j].min(if reset { ROW / 10 } else { from });
                    } else {
                        offer(j, from);
                    }
                }
                let ray = graph.below(v);
                let Some(&bottom) = ray.last() else { continue };
                if graph.boundary {
                    // At most two rows per beat on a productive route.
                    // After saturation, carry the phase unchanged over
                    // even falls and charge the entire window's possible
                    // shortfall only at the next odd one. This also keeps
                    // a saturated climb from improving forever in a loop.
                    for (n, &j) in ray.iter().enumerate() {
                        let rows = n as u32 + 1;
                        let deficit = if turns < 63 {
                            rows.div_ceil(2) * loss
                        } else {
                            (rows % 2) * cut as u32 * loss
                        };
                        offer(j, (from + rows % 2 * ROW).saturating_sub(deficit).max(1));
                    }
                    continue;
                }
                // Even if the excess would lock, grant the blocked
                // probe. Its successful steps preserved the fraction.
                offer(bottom, from);
                for (dt, segment) in self.segments.iter().take(cut).enumerate() {
                    let extra = (dt as u32 + 1) * boost;
                    let low = segment.min_travel + extra;
                    if low > ray.len() as u32 * ROW {
                        break;
                    }
                    let far = (segment.natural + extra).div_ceil(ROW);
                    for n in (low / ROW).max(1)..=far.min(ray.len() as u32) {
                        let residue = (from + low).saturating_sub(n * ROW).max(1);
                        offer(ray[n as usize - 1], residue);
                    }
                }
            }
            if graph.boundary {
                // Every earlier charge grants the same rays and at
                // least as much loss, even on the last turn: the whole
                // saturated allowance fits in one boost step.
                for (i, &p) in next.iter().enumerate() {
                    if p < phase[i] {
                        phase[i] = p;
                        stack.push(i);
                    }
                }
            } else {
                phase.fill(ROW);
                std::mem::swap(&mut phase, &mut next);
                stack.extend(self.active.iter().copied().filter(|&i| phase[i] < ROW));
            }
        }
        false
    }

    // With pressure capped, a non-scoring contact before the final taps
    // must use the whole distance without probing past its clearance.
    pub(super) fn capped_entry(&self, cut: usize) -> bool {
        use super::{MAX_BOOST, ROW, TURN_STEP};
        let g = self.game;
        let graph = self.graph;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        if g.gravity >= 20. || terminal(0) || !super::Graph::high_stack(g) {
            return true;
        }
        if (1..=3).contains(&cut)
            && super::minimum_probe(g.gravity, 0) >= 1.
            && self.forced_crossings(cut)
        {
            return false;
        }
        if self.peak >= 20. || g.lock_resets < MAX_LOCK_RESETS && g.rotation_resets <= 30 {
            return true;
        }
        // Until a new low even the restored boost is guaranteed. With
        // less than a whole step the first partial fall can round the
        // raw phase directly, before any whole probe has normalized it.
        let whole = super::minimum_probe(g.gravity, g.rotation_resets) >= 1.;
        let root = super::Body::read(g, true);
        if !whole && !root.regular() {
            return true;
        }
        // If every pose before the first turn is grounded and has
        // only kicks, a live flight must already have lost the raw
        // phase. A slam reaching a new low is granted at the gate.
        let phase = if root.regular()
            && root.phase() > 0.1
            && root.total <= 30
            && graph.vertices.iter().all(|v| {
                v.min_charge > root.turns
                    || v.below.is_empty()
                        && !graph.exits(v).iter().any(|&(_, e)| matches!(e, Edge::Turn))
            }) {
            0.1
        } else {
            root.phase()
        };
        let (lo, hi) = if phase >= super::Body::DOUBLE_PROBE {
            // A successful first whole probe uses one step to cross
            // two rows and leaves the normalized height at one microcell.
            if !self.boundary_filter || g.total_rotations <= 30 {
                return true;
            }
            (1, 1)
        } else if graph.boundary {
            // Translations at the upper tie may give either probe.
            // Account for a double probe's lost step at the exit.
            if !self.boundary_filter || phase < 0.5 {
                return true;
            }
            (1, ROW - 1)
        } else {
            // Keep both sides of a half-microcell tie. An ordinary
            // whole probe cannot normalize to the next row.
            (launch_cell(phase, 0.4999), launch_cell(phase, 0.5001))
        };
        // Boosts and fresh kicks lie on the .05 grid. The phase can
        // gain at most the base drift, rounding and an integer nudge
        // per beat. Once the drift covers a full step, grant any phase.
        let start = hi.max(ROW / 10);
        let mut high = start;
        if cut > 1 {
            let grid = (g.gravity * 2.).floor() as u32 * TURN_STEP;
            let drift = (cut as u32 - 1)
                .saturating_mul(self.segments[0].natural - grid + 1)
                .min(TURN_STEP);
            let mut clock = g.clock();
            clock.advance(1);
            if whole && clock.gravity > g.gravity && lo / TURN_STEP != (hi + drift) / TURN_STEP {
                // Only the opening beat can adjust phase before this
                // rise. Without a record even that beat must carry the
                // original boost; bound its absolute landing interval.
                let boost = u32::from(g.rotation_resets.saturating_sub(30)) * TURN_STEP;
                let low = lo + (g.gravity * 100_000. + 0.4999) as u32 + boost;
                let top = hi + (g.gravity * 100_000. + 0.5001) as u32 + MAX_BOOST;
                high = high.max((top - low / ROW * ROW).clamp(1, ROW - 1));
            }
            // Any other adjustment added at least one beat's drift at
            // the new rate. A kick can instead restart on the grid.
            let first = if whole {
                lo + (clock.gravity * 100_000. + 0.4999) as u32 - grid
            } else {
                (phase * f64::from(ROW) + 0.4999) as u32
            };
            let last = hi + drift;
            if first / TURN_STEP == last / TURN_STEP {
                high = high.max(ROW - TURN_STEP + (last % TURN_STEP).max(drift));
            } else {
                high = ROW - 1;
            }
        }
        let far = high + (self.peak * 100_000. + 0.5001) as u32 + MAX_BOOST;
        // With no record on the way here, every launch may already
        // spend the same whole rows per beat as full charge. Shorter
        // rays overrun and keep their fraction. Count the possible gain
        // on a longer ray including uncut waits and frame rises.
        let gain = std::cell::OnceCell::new();
        let reaches = |y: i8, room: u32| {
            if far < room {
                return false;
            }
            if !whole {
                return true;
            }
            let step = *gain.get_or_init(|| {
                if graph.boundary || cut == 1 {
                    return ROW;
                }
                let top = self.peak * 100_000. + f64::from(MAX_BOOST);
                let prior = cut as u32 - 1;
                let upper = (1..=prior.min(self.segments.len() as u32))
                    .map(|dt| ((top * f64::from(dt) + 0.5001) as u32).div_ceil(dt))
                    .max()
                    .unwrap();
                if graph.pays_rows(g, (upper / ROW) as usize, u64::from(prior)) {
                    upper % ROW
                } else {
                    ROW
                }
            });
            let base = super::super::height_origin(g.game.active().piece) - 1. - f64::from(y);
            // For each subframe its last occurrence has at least as
            // much gravity and phase allowance as every earlier one.
            let mut clock = g.clock();
            let first = cut.saturating_sub(self.segments.len());
            clock.advance((first % self.segments.len()) as u16);
            for elapsed in first..cut {
                let phase = (start + (elapsed as u32).saturating_mul(step).min(ROW)).min(ROW - 1);
                let rate = if first == 0 { clock.gravity } else { self.peak };
                let distance = flight(clock.now.ticks(), rate, 1)(63);
                // A regular first probe leaves at most ROW - 1. Check
                // the final half-cell tie at the actual launch height.
                if free_fall_y(base + f64::from(phase) / f64::from(ROW), distance)
                    > base + f64::from(room / ROW)
                {
                    return true;
                }
                clock.advance(1);
            }
            false
        };
        // Hard drop and both kinds of shift are already available.
        // The first entrance to the terminal tap closure must be a fall.
        let mut launches = Vec::new();
        for (i, v) in graph.vertices.iter().enumerate() {
            if terminal(i) {
                continue;
            }
            let ray = graph.below(v);
            for (n, &j) in ray.iter().enumerate() {
                if !terminal(j) {
                    continue;
                }
                let rows = n + 1;
                if self.goal[j]
                    || g.lock_resets < MAX_LOCK_RESETS && v.keeps_excess
                    || v.may_recharge
                    || graph.vertices[j].pose.0.y < v.highest_low
                {
                    return true;
                }
                // No record: even the slowest approach retains its turns.
                // Before normalization a full probe has one less step of
                // clearance. Otherwise the phase must cover any shortfall.
                let turns = v.min_charge.max(g.rotation_resets);
                let least = super::minimum_probe(g.gravity, turns);
                if least < 1. {
                    return true;
                }
                // A live contact must not overrun. An airborne gate
                // allows almost one more row before the probe skips it.
                let air = rows < ray.len();
                let limit = rows + usize::from(air);
                if least > limit as f64 || air && least == limit as f64 {
                    continue;
                }
                if air && whole && root.regular() {
                    let short = (limit as f64 - least) * f64::from(ROW);
                    if skips_air(g, phase, short, cut as u64)
                        || rows == 1
                            && self
                                .shaft_floor()
                                .is_some_and(|floor| !spends_phase(g, cut as u64, turns, lo, floor))
                    {
                        continue;
                    }
                    if short <= 1.5001 {
                        let base = super::super::height_origin(v.pose.0.piece)
                            - 1.
                            - f64::from(v.pose.0.y);
                        let skips = |y| free_fall_y(y, least) > base + limit as f64;
                        if skips(base) && skips(base + 0.000001) {
                            continue;
                        }
                    }
                }
                let room = rows as u32 * ROW;
                let boost = u32::from(turns.saturating_sub(30)) * TURN_STEP;
                if graph.boundary && (air || least <= (rows - 1) as f64) {
                    return true;
                }
                // A longer uncut fall still fits within one frame.
                // Check both sides: reach the row without overrunning
                // support or skipping the airborne gate.
                let mut fits = reaches(v.pose.0.y, room);
                for beats in 2..=cut.min(self.segments.len()) {
                    let segment = &self.segments[beats - 1];
                    if fits || segment.min_travel + beats as u32 * boost > limit as u32 * ROW {
                        break;
                    }
                    fits = high + segment.natural + beats as u32 * MAX_BOOST >= room;
                }
                if fits {
                    launches.push(i);
                    break;
                }
            }
        }
        if launches.is_empty() {
            return false;
        }
        if !root.regular() {
            return true;
        }
        // All approaches to a single airborne row stay above the
        // record. A rotation always advances to the next charge layer.
        let full = super::minimum_probe(g.gravity, 63);
        if whole
            && full < 2.
            && skips_air(g, phase, (2. - full) * f64::from(ROW), cut as u64)
            && self.shaft_floor().is_some_and(|low| low >= root.low)
        {
            return self.charge_entry(cut, lo, &[], false);
        }
        self.fed(launches)
    }

    // The short whole-probe tests may need a one-beat cone. Other
    // cuts can be priced using the terminal tap closure alone.
    pub(super) fn early_entry(&self, cut: usize) -> Option<bool> {
        (cut > 3 || cut > 1 && super::minimum_probe(self.game.gravity, 0) < 1.)
            .then(|| self.capped_entry(cut))
    }

    pub(in super::super) fn launch_possible(&mut self, cut: usize) -> bool {
        let g = self.game;
        let graph = self.graph;
        if cut == 3 && !graph.boundary && !self.through_shaft(0, super::Body::read(g, true), cut) {
            return false;
        }
        let track = graph.boundary && cut >= 2 && g.total_rotations <= 30;
        if cut > 2
            && (!self.boundary_filter
                || !graph.lowered.is_empty()
                || self.levels[cut - 1].get(0) != Need::NEVER)
        {
            return true;
        }
        let origin = super::super::height_origin(g.game.active().piece) - 1.;
        let base = |i: usize| origin - f64::from(graph.vertices[i].pose.0.y);
        // Between the two adjacent board-wide endpoints, a translation
        // can change which side of the tie wins.
        if graph.boundary && g.falling_y - base(0) < super::Body::DOUBLE_PROBE {
            return true;
        }
        // At the upper endpoint a successful whole probe crosses two
        // rows and enters the next one at .000001. Only a kick can
        // start a higher phase before the first positive segment.
        let settled = upper(if g.total_rotations <= 30 {
            0.1
        } else {
            0.000001
        });
        let root = g.game.active();
        let kick_row = super::kick_row(root, g.falling_y, g.total_rotations);
        let floors = &self.floors.as_ref().unwrap().uncapped;
        let terminal = |i| self.levels[0].get(i) != Need::NEVER;
        let may_slam = |i: usize, j: usize, spare: bool| {
            self.goal[j] || graph.vertices[j].pose.0.y < graph.vertices[i].highest_low || spare
        };
        let spare = |i: usize, from: Launch| {
            floors[i] == 0 && (!graph.boundary || from.resets < MAX_LOCK_RESETS)
        };
        let immune = (g.rotation_resets + 31u64.saturating_sub(g.total_rotations) as u8).min(63);
        let now = g.now.ticks();
        let first_cuts = cut.saturating_sub(10 - (now % 50 / 5) as usize)..cut;
        let first = flight(now, g.gravity, 1);
        let mut gravity = g.gravity;
        if (now + 5).is_multiple_of(50) {
            crate::rules::finish_gravity_frame(&mut gravity, (now + 5) / 50);
        }
        let last = flight(now + 5, gravity, 1);
        let whole = flight(now, g.gravity, 2);
        let spans = [&first, &last, &whole];
        let spans = &spans[..if cut == 1 {
            1
        } else if now % 50 == 45 {
            2
        } else {
            3
        }];
        // A zero-row wait can adjust phase, but the one moving beat
        // must still cover this entire ray. Include the double probe.
        let single = (first(63).max(last(63)) + 0.000003) as usize + 1;
        let mut queue = VecDeque::from([0]);
        let mut via = vec![u8::MAX; graph.len()];
        let empty = Launch {
            height: f64::NEG_INFINITY,
            rounded: f64::NEG_INFINITY,
            turns: u8::MAX,
            intact: u8::MAX,
            regular: u8::MAX,
            resets: u8::MAX,
            regular_resets: u8::MAX,
            kick_phase: false,
            raw: 31,
            moved: 31,
            reset: 31,
        };
        let mut starts = vec![empty; graph.len()];
        starts[0] = Launch {
            height: g.falling_y,
            turns: g.rotation_resets,
            intact: g.rotation_resets,
            resets: g.lock_resets.min(MAX_LOCK_RESETS),
            raw: g.total_rotations.min(31) as u8,
            kick_phase: g.total_rotations <= 30,
            ..empty
        };
        for &i in &graph.lowered {
            let entry = &mut starts[i];
            let speed = (g.rotation_resets + 1).min(63);
            entry.turns = entry.turns.min(speed);
            entry.regular = speed;
            // Only a lowered kick that succeeds from the original pose
            // can be reached with a single tap. Others spend a prior reset.
            let (pose, spin, _) = graph.vertices[i].pose;
            let board = g.game.board();
            let direct = pose.rot != root.rot
                && crate::movement::rotate_with(board, root, pose.rot, kick_row, |p| {
                    board.collides_active(p)
                })
                .is_some_and(|r| r.state == pose && r.spin == spin);
            entry.regular_resets = (g.lock_resets + 1 + u8::from(!direct)).min(MAX_LOCK_RESETS);
            entry.resets = entry.resets.min(entry.regular_resets);
            entry.height = entry.height.max(base(i) + upper(0.1));
            entry.moved = g.total_rotations as u8 + 1;
            entry.kick_phase = true;
            queue.push_back(i);
        }
        let launch_y = |i: usize, from: Launch, cap: u8, intact: bool| {
            // Leaving the starting row without a slam requires a kick.
            // Below the immunity threshold it restarts at .1.
            if graph.boundary && !intact {
                (from.regular <= cap).then(|| {
                    if g.total_rotations <= 30 {
                        base(i) + upper(if from.kick_phase { 0.1 } else { 0.000001 })
                    } else {
                        from.rounded
                    }
                })
            } else if cap < immune
                && g.total_rotations <= 30
                && graph.vertices[i].pose.0.y != g.game.active().y
            {
                Some(from.rounded.max(base(i) + upper(0.1)))
            } else {
                Some(from.height)
            }
        };
        // A whole step rounds away any padding on the start height.
        // Pad the residue too: changing rows can flip a half-microcell tie.
        let reach = |phase: f64, turns| free_fall_y(upper(phase.min(0.999999)), last(turns) + PAD);
        // If even the greatest normalized phase cannot reach an exit
        // from the opening tap closure, the first fall must leave it.
        let farthest = reach(0.999999, 63);
        let mut opening_gap = usize::MAX;
        let mut pairs = Vec::new();
        let minimum = |t: usize| {
            self.min_phase
                .as_ref()
                .map_or(0., |p| f64::from(p[t]) / f64::from(super::ROW))
        };
        let initial = minimum(0);
        let low_launch = !graph.boundary && g.total_rotations <= 30 && initial < 0.1;
        while let Some(i) = queue.pop_front() {
            let v = &graph.vertices[i];
            let from = starts[i];
            // An uncut wait, or a split with one zero-row wait, needs
            // only one ray from the initial tap closure. Grant it here.
            if terminal(i)
                || cut > 2
                    && first_cuts
                        .clone()
                        .any(|left| self.levels[left].get(i) != Need::NEVER)
            {
                return true;
            }
            for (n, &j) in graph.below(v).iter().enumerate() {
                let rows = n + 1;
                if cut > 2 {
                    for left in first_cuts.clone() {
                        let need = self.levels[left].get(j);
                        if need == Need::NEVER {
                            continue;
                        }
                        // A slam or a fresh kick has already normalized
                        // the launch. Contact cannot increase its phase.
                        if rows == v.below.len()
                            && from.height <= base(i) + 0.100001
                            && need.fresh > super::KICK_PHASE
                        {
                            continue;
                        }
                        // After 30 turns, the only tap out spends the
                        // final kick reset. Grant .1 now and use the
                        // immune requirement for the suffix.
                        let cap = self.limit(j, left).unwrap_or(63);
                        if !track
                            || rows != v.below.len()
                            || graph.vertices[j].pose.0.y < v.highest_low
                            || cap >= from.intact
                            || cap >= v.min_inherited_turns
                            || from.reset < 30
                            || need.immune <= super::KICK_PHASE
                            || graph
                                .exits(&graph.vertices[j])
                                .iter()
                                .any(|&(_, e)| !matches!(e, Edge::Turn | Edge::Kick))
                        {
                            return true;
                        }
                    }
                    continue;
                }
                if terminal(j) {
                    // When every airborne wait starts with a whole step,
                    // a zero-row wait cannot change the launch phase or
                    // lower the charge. Test the one moving span directly.
                    let contact = rows == v.below.len();
                    let later = contact && may_slam(i, j, floors[i] <= 1);
                    opening_gap = opening_gap.min(if later { 0 } else { rows });
                    let boost = if v.may_recharge { 0 } else { g.rotation_resets };
                    if cut == 2
                        && (rows <= single || later)
                        && super::minimum_probe(g.gravity, boost) < 1.
                        || contact && may_slam(i, j, spare(i, from))
                    {
                        return true;
                    }
                    let start = from.turns;
                    for step in spans {
                        if !contact
                            && from.skips(rows, initial, low_launch && !v.may_recharge, step)
                        {
                            continue;
                        }
                        let cap = if contact {
                            let Some(limit) = (start..=63).rev().find(|&t| step(t) <= rows as f64)
                            else {
                                continue;
                            };
                            limit
                        } else {
                            63
                        };
                        let intact = graph.boundary && from.retains(cap, rows, contact, step);
                        if let Some(y) = launch_y(i, from, cap, intact)
                            && free_fall_y(y, step(cap)) > base(i) + rows as f64
                        {
                            return true;
                        }
                    }
                }
                if cut == 2 && via[i] == u8::MAX && self.levels[1].get(j) != Need::NEVER {
                    pairs.push((i, j, n + 1));
                }
            }
            via[i] = 0;
            // At a half-microcell tie a translation and a slam need
            // not round alike. Propagate the greatest absolute height
            // at each launch; all three height updates are monotone.
            for &(j, edge) in graph.exits(v) {
                let j = usize::from(j);
                let y = graph.vertices[j].pose.0.y;
                let dy = f64::from(v.pose.0.y - y);
                let drop = matches!(edge, Edge::Slam) && dy > 0.;
                let kick = matches!(edge, Edge::Kick);
                let turn = u8::from(kick || matches!(edge, Edge::Turn));
                let previous = starts[j];
                let to = &mut starts[j];
                // At mandatory 20G a plain shift means the double probe
                // stalled. Away from the starting row a previous kick
                // must have preserved that probe, proving kick immunity.
                to.kick_phase |= from.kick_phase
                    && (g.gravity < 20. || !matches!(edge, Edge::Shift) || y == root.y);
                if drop {
                    let landed = if !graph.boundary {
                        free_fall_y(from.height, dy)
                    } else if g.total_rotations <= 30 {
                        base(j) + settled
                    } else {
                        // After immunity the double step lands at the
                        // integer nudge. Another whole step normalizes
                        // that same microcell by division instead.
                        let h = base(j);
                        (h + 0.000001).max((h * 1e6 + 1.) / 1e6)
                    };
                    to.height = to.height.max(landed);
                    to.rounded = to.rounded.max(landed);
                } else {
                    let move_y = |h: f64| {
                        if kick && g.total_rotations <= 30 && h.is_finite() {
                            (h + dy).max(base(i) + 0.1 + dy)
                        } else {
                            h + dy
                        }
                    };
                    to.height = to.height.max(move_y(from.height));
                    to.rounded = to.rounded.max(move_y(from.rounded));
                }
                let reset = edge.resets(v, y);
                // From an integral launch the fresh kicks have already
                // entered at the lowered seeds. A normal kick must start
                // regular or first earn immunity on the original row.
                let speed = if reset {
                    0
                } else if kick && kick_row != root.y {
                    (from.regular.min(from.turns.max(immune)) + 1).min(63)
                } else {
                    (from.turns + turn).min(63)
                };
                to.turns = to.turns.min(speed);
                // Losing the double probe can cost a detour. The first
                // successful slam needs two clear rows; later ones need one.
                if graph.boundary {
                    let spend = |n: u8| match n {
                        u8::MAX => u8::MAX,
                        _ if reset => 0,
                        _ => (n + 1).min(MAX_LOCK_RESETS),
                    };
                    let forced = drop && dy == 1.;
                    to.resets = to.resets.min(spend(if forced {
                        from.regular_resets
                    } else {
                        from.resets
                    }));
                    if drop && !forced || kick && g.total_rotations <= 30 {
                        to.regular = to.regular.min(speed);
                        to.regular_resets = to.regular_resets.min(spend(from.resets));
                    } else if from.regular != u8::MAX {
                        let next = if reset {
                            0
                        } else {
                            (from.regular + turn).min(63)
                        };
                        to.regular = to.regular.min(next);
                        to.regular_resets = to.regular_resets.min(spend(from.regular_resets));
                    }
                }
                // A whole drop preserves the .1 set by a fresh kick.
                // Before a new low, avoiding it requires immunity at
                // the first kick, including on paths with slams.
                if (low_launch || graph.boundary && (!drop || track)) && from.intact != u8::MAX {
                    let speed = if kick {
                        from.intact.max(immune)
                    } else {
                        from.intact
                    };
                    to.intact = to.intact.min((speed + turn).min(63));
                }
                if track {
                    // Before immunity a kick or a successful slam clears
                    // the double probe. With one free row it stalls.
                    let mut moved = from.moved;
                    if !kick && !drop {
                        to.raw = to.raw.min(from.raw + turn);
                    } else if !drop || dy != 1. {
                        moved = moved.min(from.raw);
                    }
                    to.reset = to.reset.min(from.reset + turn);
                    if drop && y < g.lowest_y {
                        to.reset = to.reset.min(moved);
                    } else {
                        to.moved = to.moved.min(moved + turn);
                    }
                }
                if *to != previous {
                    queue.push_back(j);
                }
            }
        }
        if cut > 2 {
            return false;
        }
        self.two_falls = cut == 2;
        let unspent = std::cell::OnceCell::new();
        // Boost adds multiples of .05. A double probe, a downward
        // slam, and a kick all start within a microcell of that grid.
        // An airborne step adds the full base rate before the next tap.
        let drift = first(0).rem_euclid(0.05);
        let airborne = if graph.boundary && (0.000003..0.05 - 0.000003).contains(&drift) {
            drift - 0.000003
        } else {
            0.
        };
        // At full charge even the slow rate spends a whole step. A
        // double probe then has at most the settled phase plus the
        // one fractional remainder. Overrunning preserves whole steps.
        let charged = if graph.boundary {
            reach(settled + first(63).fract() + 0.000001, 63)
        } else {
            farthest
        };
        for (i, j, rows) in pairs {
            let end = if starts[i].turns == 63 {
                charged
            } else {
                farthest
            };
            let reentry = end > opening_gap as f64;
            if !reentry && starts[j].turns != u8::MAX {
                continue;
            }
            let v = &graph.vertices[i];
            let row = base(i) + rows as f64;
            let record = graph.vertices[j].pose.0.y < v.highest_low;
            let contact = rows == v.below.len();
            // Infinite soft drop reaches support. Without a new low or
            // spare reset, excess distance there forces the wrong lock.
            let from = starts[i];
            // The launch limit grants alternative landings. This pair
            // must also meet the one-wait limit at its actual arrival,
            // unless that descent can erase its charge.
            if !record && self.limit(j, 1).is_none_or(|cap| cap < from.turns) {
                continue;
            }
            if graph.boundary
                && !record
                && !self.goal[j]
                && !self.last_after_fall(j, from.turns, from.resets)
            {
                continue;
            }
            let slam = contact && may_slam(i, j, spare(i, from));
            let start = from.turns;
            if !contact && from.skips(rows, initial, low_launch && !v.may_recharge, &first) {
                continue;
            }
            let Some(mut launch) = self.limit(i, 2) else {
                continue;
            };
            if contact && !slam {
                let Some(limit) = (0..=63).rev().find(|&t| first(t) <= rows as f64) else {
                    continue;
                };
                launch = launch.min(limit);
            }
            if launch < start {
                continue;
            }
            let inherited = from.raw.min(from.moved);
            let keep = |cap| {
                !graph.boundary
                    || inherited < 31
                        && (g.rotation_resets + inherited - g.total_rotations as u8).min(63) <= cap
            };
            // A live non-overshooting fall used its full distance. On
            // a forced overrun only whole probes succeeded, preserving
            // a regular fraction up to a possible kick down to .1.
            let overrun = !graph.boundary
                && contact
                && first(start) > rows as f64
                && g.falling_y.fract() >= 0.1;
            let phase = if overrun {
                0.1
            } else if !slam {
                // In the air the first flight spent its whole distance.
                // Only a fresh kick can cut the residue before the next
                // flight. Allow rounding on both parts of the first step.
                let low = initial + first(start) - rows as f64 - 0.000002;
                // A launch under the inherited speed must have made a
                // record. Its entire local charge then counts against
                // the lifetime budget, even after another record.
                let fresh = g.total_rotations <= 30
                    && (launch >= g.rotation_resets && keep(launch)
                        || g.total_rotations + u64::from(start) <= 30
                            && (!track || from.reset <= 30));
                airborne.max(if fresh { low.min(0.1) } else { low })
            } else {
                0.
            }
            .max(minimum(1));
            let only_kicks = g.total_rotations <= 30
                && !v.may_recharge
                && !record
                && graph
                    .exits(&graph.vertices[j])
                    .iter()
                    .all(|&(_, e)| matches!(e, Edge::Kick));
            // An unavoidable first overrun must reach the shaft before
            // spending the final reset. A kick before immunity would
            // replace the original fraction by .1.
            let lost_phase = overrun
                && g.total_rotations <= 30
                && !record
                && !v.may_recharge
                && !self.goal[j]
                && unspent.get_or_init(|| {
                    let mut best = vec![None; graph.len()];
                    let initial = g.total_rotations as u8;
                    best[0] = Some(initial);
                    let mut path = VecDeque::from([(0usize, initial, g.lock_resets)]);
                    while let Some((k, turns, resets)) = path.pop_front() {
                        if resets + 1 >= MAX_LOCK_RESETS {
                            continue;
                        }
                        for &(q, edge) in graph.exits(&graph.vertices[k]) {
                            if matches!(edge, Edge::Kick) && turns < 31 {
                                continue;
                            }
                            let q = q as usize;
                            let next =
                                (turns + u8::from(matches!(edge, Edge::Turn | Edge::Kick))).min(31);
                            if best[q] < Some(next) {
                                best[q] = Some(next);
                                path.push_back((q, next, resets + 1));
                            }
                        }
                    }
                    best
                })[i]
                    .is_none();
            let fall = |y, t| {
                let step = first(t).min(f64::from(v.controls.clearance));
                free_fall_y(y, step) - row
            };
            let departure = |cap| {
                let intact = graph.boundary
                    && if slam {
                        from.intact <= cap
                    } else {
                        from.retains(cap, rows, contact, &first)
                    };
                launch_y(i, from, cap, intact)
            };
            let Some(highest) = departure(launch) else {
                continue;
            };
            if !slam && fall(highest, launch) <= 0. {
                continue;
            }
            // Zero grants a reset. Otherwise keep one plus the fewest
            // intervening turns; at 63 further turns no longer add speed.
            via.fill(u8::MAX);
            via[j] = u8::from(!record);
            queue.push_back(j);
            while let Some(k) = queue.pop_front() {
                let w = &graph.vertices[k];
                let turns = via[k];
                let ray = graph.below(w);
                for (m, &z) in ray.iter().enumerate() {
                    if !terminal(z) {
                        continue;
                    }
                    let n = m + 1;
                    let least = if turns == 0 {
                        0
                    } else {
                        (start + turns - 1).min(63)
                    };
                    if n < ray.len() {
                        let skips = |t, p| last(t) + p + 0.0000001 >= (n + 1) as f64;
                        if skips(least, phase) {
                            continue;
                        }
                        // An obligatory first kick resets the phase to
                        // .1 unless the first launch already paid for
                        // immunity. Without a record all turns persist.
                        if only_kicks
                            && j != k
                            && turns != 0
                            && skips(least, 0.1)
                            && skips((immune + turns - 1).min(63), 0.)
                        {
                            continue;
                        }
                        if track
                            && turns != 0
                            && !v.may_recharge
                            && contact
                            && first(start) >= rows as f64
                            && skips(least, 0.1)
                            && (from.intact == u8::MAX
                                || skips((from.intact + turns - 1).min(63), 0.))
                        {
                            continue;
                        }
                    }
                    let mut end = 63;
                    if n == ray.len() {
                        if may_slam(k, z, floors[k] <= 1) {
                            return true;
                        }
                        let Some(limit) = (0..=63).rev().find(|&t| last(t) <= n as f64) else {
                            continue;
                        };
                        end = limit;
                    }
                    let cap = if turns == 0 || end == 63 {
                        launch
                    } else if let Some(limit) = end.checked_sub(turns - 1) {
                        launch.min(limit)
                    } else {
                        continue;
                    };
                    if cap < start || end < least {
                        continue;
                    }
                    let Some(y) = departure(cap) else { continue };
                    let mut high = if slam {
                        free_fall_y(y, rows as f64) - row
                    } else {
                        fall(y, cap)
                    };
                    if high <= 0. {
                        continue;
                    }
                    // A later kick can supply .1 only if a fresh flight
                    // also reaches j. Above launch such an approach must
                    // already have kicked, losing any higher start phase.
                    if high < 0.1 && g.total_rotations <= 30 {
                        let keep = keep(cap);
                        let fresh = if !keep || cap < v.min_inherited_turns {
                            30
                        } else {
                            30 + self.excess
                        };
                        let fresh_y = if v.pose.0.y > g.game.active().y {
                            // Above the start the last height change was a
                            // kick or a whole drop after one. While fresh,
                            // every kick starts again at floor(y) + .1.
                            // Keep the order of the integer translations:
                            // one ulp can decide the next row crossing.
                            let h = base(i);
                            (-2..=2).fold(h + 0.1, |best, dy| {
                                let d = f64::from(dy);
                                best.max(h + d + 0.1 - d)
                            })
                        } else {
                            y
                        };
                        if (keep || from.reset < 31) && (slam || fall(fresh_y, cap.min(fresh)) > 0.)
                        {
                            high = 0.1;
                        }
                    }
                    if graph.boundary && contact && (rows > 1 || first(start) >= 1.) {
                        high = high.min(settled);
                    }
                    if lost_phase || only_kicks && j != k && cap < immune {
                        high = high.min(0.1);
                    }
                    // The first moving segment normalized the height.
                    // An excess on a faster approach entered the next
                    // row; it cannot supply a full row of stored phase.
                    if reach(high, end) <= n as f64 {
                        continue;
                    }
                    // With kick resets spent, a component reached only
                    // by horizontal taps preserves the exact first landing.
                    // At a tie the fractional upper bound can add a row.
                    if g.total_rotations <= 30
                        || base(k) != row
                        || free_fall_y(row + high, last(end)) > base(k) + n as f64
                    {
                        return true;
                    }
                    let mut same = vec![k];
                    let mut pos = 0;
                    while pos < same.len() {
                        for &(p, _) in graph.incoming(&graph.vertices[same[pos]]) {
                            let p = usize::from(p);
                            if base(p) != row {
                                return true;
                            }
                            if !same.contains(&p) {
                                same.push(p);
                            }
                        }
                        pos += 1;
                    }
                }
                for &(to, edge) in graph.exits(w) {
                    let to = usize::from(to);
                    let next = if turns == 0 || edge.resets(w, graph.vertices[to].pose.0.y) {
                        0
                    } else {
                        (turns + u8::from(matches!(edge, Edge::Turn | Edge::Kick))).min(64)
                    };
                    if next < via[to] && (reentry || starts[to].turns == u8::MAX) {
                        via[to] = next;
                        queue.push_back(to);
                    }
                }
            }
        }
        false
    }
}
