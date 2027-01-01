use super::*;
use crate::realtime::{free_fall_y, height_origin};
use InputKey::*;

// The oracle accepts physical taps and separate edges for a held soft drop.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Command {
    Tap(InputKey),
    Pairs([InputKey; 2], u8),
    SoftDown,
    SoftUp,
}
use Command::*;

#[cfg(test)]
pub(super) fn export(keys: Keys) -> Vec<(u16, &'static str)> {
    let name = |key| match key {
        MoveLeft => "moveLeft",
        MoveRight => "moveRight",
        RotateCw => "rotateCW",
        RotateCcw => "rotateCCW",
        Rotate180 => "rotate180",
        Hold => "hold",
        HardDrop => "hardDrop",
        SoftDrop => "softDrop",
    };
    let mut expanded = Vec::new();
    for (beat, command) in keys {
        match command {
            Tap(key) => expanded.push((beat, name(key))),
            Pairs(pair, n) => {
                for _ in 0..n {
                    expanded.extend(pair.map(|key| (beat, name(key))));
                }
            }
            SoftDown => expanded.push((beat, "+softDrop")),
            SoftUp => expanded.push((beat, "-softDrop")),
        }
    }
    expanded
}

type Keys = Vec<(u16, Command)>;

mod alternatives;
use alternatives::Alternatives;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Trial {
    Search,
    Greedy,
    Climb,
}

#[derive(Default)]
pub(super) struct Routes {
    failed: Vec<bool>,
    alternatives: Option<Box<Alternatives>>,
}

pub(crate) const fn rotation_key(from: u8, to: u8) -> InputKey {
    match (to + 4 - from) % 4 {
        1 => RotateCw,
        2 => Rotate180,
        _ => RotateCcw,
    }
}

#[derive(Clone, Copy)]
struct Step {
    pose: PieceState,
    beat: u16,
    min_phase: f64,
}

impl Step {
    fn required_y(self, mut clock: Clock, beat: u16, sdf: u8) -> f64 {
        let mut raw_y =
            height_origin(self.pose.piece) - f64::from(self.pose.y) - 1.0 + self.min_phase;
        if u64::from(self.beat - beat) * 5 <= clock.stable_ticks() {
            let step = envelope::max_distance(clock.gravity, sdf);
            for _ in beat..self.beat {
                raw_y -= step;
            }
        } else {
            for _ in beat..self.beat {
                raw_y -= envelope::max_distance(clock.gravity, sdf);
                clock.advance(1);
            }
        }
        raw_y
    }

    // Walk the chosen chain backwards. Even with full boost, the next
    // opening may need some subrow progress from the preceding flight.
    fn required_before(self, input: &Input, from: PieceState, beat: u16) -> f64 {
        if beat == self.beat {
            if from.rot != self.pose.rot
                && (from.x, from.y) != (self.pose.x, self.pose.y)
                && self.min_phase <= 0.1 + ROUNDING
            {
                return 0.0; // A kick can reset the fraction to .1.
            }
            return (self.min_phase - ROUNDING).max(0.0);
        }
        let mut clock = input.clock;
        clock.advance(beat);
        let floor = height_origin(from.piece) - f64::from(from.y) - 1.0;
        let mut needed = self.required_y(clock, beat, input.sdf) - floor;
        if input.sdf == 41 && input.board.collides_active(&self.pose.offset(0, -1)) {
            // Infinity can also reach support without spending phase.
            needed = needed.min(self.min_phase - ROUNDING);
        }
        needed.max(0.0)
    }
}

impl MenuSearch {
    // Recover just the taps on the final cut and the pose they start
    // from. On cut zero this is the entire approach, including Hold.
    pub(super) fn walk_taps(
        &self,
        hold: bool,
        i: usize,
        mut emit: impl FnMut(InputKey, bool),
    ) -> PieceState {
        let mut node = &self.nodes[i];
        while let Parent::From(parent) = node.parent {
            let from = &self.nodes[parent];
            if from.beat != node.beat {
                break;
            }
            if from.pose.rot != node.pose.rot {
                emit(rotation_key(from.pose.rot, node.pose.rot), false);
            } else {
                let key = if from.pose.x < node.pose.x {
                    MoveRight
                } else {
                    MoveLeft
                };
                emit(key, from.pose.y != node.pose.y);
            }
            node = from;
        }
        match node.parent {
            Parent::HoldSlam => emit(Hold, true),
            Parent::Spawn if hold => emit(Hold, false),
            _ => {}
        }
        node.pose
    }

    // Append edges backwards while following the parents on this cut.
    // Leave any initial releases and the preceding flight in place.
    #[inline]
    pub(super) fn append_taps(&self, hold: bool, i: usize, at: Time, inputs: &mut Vec<InputEvent>) {
        use crate::realtime::KeyEdge::*;
        let start = inputs.len();
        let event = |key, edge| InputEvent { at, key, edge };
        self.walk_taps(hold, i, |key, slam| {
            let up = event(key, Up);
            let down = event(key, Down);
            if slam {
                inputs.extend_from_slice(&[event(SoftDrop, Up), up, down, event(SoftDrop, Down)]);
            } else {
                inputs.extend_from_slice(&[up, down]);
            }
        });
        inputs[start..].reverse();
    }

    // The standalone planner has to recover each requested path itself.
    // The first-lock search can instead resolve misses jointly.
    pub(super) fn route(&self, input: &Input, goal: &Landing, routes: &mut Routes) -> Option<Keys> {
        self.candidate(input, goal, &mut routes.failed, Trial::Search)
            .or_else(|| {
                routes
                    .alternatives
                    .get_or_insert_with(|| Box::new(Alternatives::new(self, input)))
                    .route(input, goal)
            })
    }

    pub(super) fn candidate(
        &self,
        input: &Input,
        goal: &Landing,
        failed: &mut Vec<bool>,
        trial: Trial,
    ) -> Option<Keys> {
        if goal.beat == 0 {
            let mut keys = Vec::with_capacity(10);
            self.walk_taps(input.hold, goal.node, |key, slam| {
                if slam {
                    keys.extend([(0, SoftUp), (0, Tap(key)), (0, SoftDown)]);
                } else {
                    keys.push((0, Tap(key)));
                }
            });
            keys.reverse();
            keys.push((0, Tap(HardDrop)));
            return Some(keys);
        }
        let board = &input.board;
        let map = &self.map;
        let deadline = goal.beat + u16::from(trial == Trial::Climb);
        // Taps after the final descent cost no time or phase. If this
        // particular prefix cannot reach the cut, changing those taps
        // cannot repair it. Other entries into the same pose remain live.
        let trace = |mut i: usize, last: Option<PieceState>, failed: &mut Vec<bool>| {
            let mut entry = i;
            let mut steps = Vec::with_capacity(12);
            let mut remaining = deadline;
            let mut air_exit = None;
            // On an uncharged finite flight the first segment already
            // tries the opening pairs. Priming separately can change a
            // phase reset before takeoff or survive a slam as immunity.
            let mut prime = input.sdf == 41 || !input.hold && input.fall.turns != 0;
            if let Some(pose) = last {
                steps.push(Step {
                    pose,
                    beat: goal.beat,
                    min_phase: 0.0,
                });
            }
            loop {
                let node = self.nodes[i];
                if node.beat == goal.beat {
                    if failed.get(i) == Some(&true) {
                        return None;
                    }
                    entry = i;
                }
                match node.parent {
                    Parent::Spawn | Parent::HoldSlam => {
                        let mut keys = compile(input, map, deadline, node, &steps, false, trial);
                        if keys.is_none() && prime {
                            keys = compile(input, map, deadline, node, &steps, true, trial);
                        }
                        if keys.is_none()
                            && let Some(k) = air_exit
                        {
                            keys = slide_in(input, map, deadline, node, &mut steps, k, trial);
                        }
                        if keys.is_none() && trial != Trial::Climb {
                            failed.resize(self.nodes.len(), false);
                            failed[entry] = true;
                        }
                        return keys;
                    }
                    Parent::From(parent) => i = parent,
                    Parent::Air => {
                        // The compressed band has no obstacles. Recover the
                        // matching zero-time pose and descend from there.
                        let top = PieceState {
                            y: input.spawn.y,
                            ..node.pose
                        };
                        i = self
                            .nodes
                            .iter()
                            .position(|n| n.beat == 0 && n.pose == top)?;
                    }
                }
                // Work back one beat per drop. A deferred contact needs
                // its extra time on the approach, before the climb builds
                // too much charge. The spawn layer always stays at zero.
                let beat = if node.beat == 0 { 0 } else { remaining };
                if self.nodes[i].beat < node.beat {
                    remaining -= 1;
                    // A climb may need a better phase *before* its two
                    // elevated contacts. Put a spare beat on the preceding
                    // flight, leaving both final intervals short.
                    if trial == Trial::Climb && node.beat + 2 == goal.beat {
                        remaining -= 1;
                    }
                    // Straight flights choose their own intermediate cuts.
                    if steps.last().is_some_and(|s| s.beat > beat) {
                        continue;
                    }
                }
                let min_phase = steps
                    .last()
                    .map_or(0.0, |s| s.required_before(input, node.pose, beat));
                if min_phase > 0. && input.sdf != 41 && matches!(node.parent, Parent::Air) {
                    air_exit = Some(steps.len());
                }
                steps.push(Step {
                    pose: node.pose,
                    beat,
                    min_phase,
                });
                if beat == 0 {
                    let from = self.nodes[i].pose;
                    let via = PieceState {
                        x: node.pose.x,
                        ..from
                    };
                    // A horizontal kick can erase the fraction needed by
                    // the first flight. Shift first and turn in place if
                    // the intermediate pose fits and the shift won't slam.
                    if min_phase > 0.1 + ROUNDING
                        && from.rot != node.pose.rot
                        && from.y == node.pose.y
                        && from.x.abs_diff(node.pose.x) == 1
                        && input.clock.gravity < 20.
                        && !map.collides(&via)
                    {
                        steps.push(Step {
                            pose: via,
                            beat,
                            min_phase,
                        });
                    } else {
                        prime |= from.y != node.pose.y
                            || from.rot != node.pose.rot && from.x != node.pose.x;
                    }
                }
            }
        };
        let first = trace(goal.node, None, failed);
        if trial != Trial::Search || first.is_some() {
            return first;
        }
        // Later arrivals on the same layer can carry more phase than the
        // first chain. Try those before revisiting the earliest entries.
        for (i, node) in self
            .nodes
            .iter()
            .enumerate()
            .rev()
            .take_while(|(_, n)| n.beat >= goal.beat)
            .filter(|(_, n)| n.beat == goal.beat)
        {
            if !failed.is_empty() {
                if let Parent::From(parent) = node.parent
                    && self.nodes[parent].beat == node.beat
                    && failed[parent]
                {
                    failed[i] = true;
                }
                if failed[i] {
                    continue;
                }
            }
            let shifts = [-1, 1].into_iter().filter_map(|dx| {
                let p = node.pose.offset(dx, 0);
                (goal.key.1 == Spin::None && !map.collides(&p)).then_some((p, Spin::None))
            });
            let rotations = rotation_targets(node.pose.rot)
                .into_iter()
                .filter_map(|to| map.rotate(board, node.pose, to).map(|r| (r.state, r.spin)));
            for (pose, spin) in shifts.chain(rotations) {
                let landed = PieceState {
                    y: map.drop_y(&pose),
                    ..pose
                };
                if output_key(&landed, spin) == goal.key
                    && let Some(keys) = trace(i, Some(pose), failed)
                {
                    return Some(keys);
                }
            }
        }
        None
    }
}

struct Cycle {
    at: usize,
    dx: i8,
    pair: [InputKey; 2],
    split: Option<[InputKey; 2]>,
    raw_y: f64,
    total: u8,
}

// A shaft may allow a kick out and back even when every in-place
// rotation collides. Callers must account for the first phase reset
// or know that the piece has already spent its kick privilege.
pub(crate) fn charge_pair(
    blocked: impl Fn(&PieceState) -> bool,
    pose: PieceState,
    allow_kick: bool,
) -> Option<(u8, [InputKey; 2])> {
    [2, 1, 3].into_iter().find_map(|d| {
        let rot = (pose.rot + d) % 4;
        if blocked(&PieceState { rot, ..pose }) {
            if !allow_kick {
                return None;
            }
            let turn = |state, target| crate::movement::turn_pose(state, target, pose.y, &blocked);
            let (via, _) = turn(pose, rot)?;
            if via.y != pose.y || turn(via, pose.rot)?.0 != pose {
                return None;
            }
        }
        Some((
            rot,
            [rotation_key(pose.rot, rot), rotation_key(rot, pose.rot)],
        ))
    })
}

// A charge can be built one column away if the piece returns before
// the clock advances. The two lateral taps consume resets, not turns.
pub(crate) fn charge_site(
    blocked: impl Fn(&PieceState) -> bool,
    pose: PieceState,
    allow_kick: bool,
) -> Option<(i8, [InputKey; 2])> {
    [0, -1, 1].into_iter().find_map(|dx| {
        let site = pose.offset(dx, 0);
        if dx != 0 && blocked(&site) {
            return None;
        }
        charge_pair(&blocked, site, allow_kick).map(|(_, pair)| (dx, pair))
    })
}

impl FallState {
    pub(crate) fn branch(self, hold: bool, spawn: PieceState) -> Self {
        if hold {
            Self::fresh(
                spawn.y,
                height_origin(spawn.piece) - f64::from(spawn.y) - 0.04,
            )
        } else {
            self
        }
    }

    fn turn(&mut self, pose: PieceState, next: PieceState) {
        if self.total <= 30 && (pose.x, pose.y) != (next.x, next.y) {
            self.raw_y = self.raw_y.floor() + 0.1;
        }
        self.raw_y += f64::from(pose.y - next.y);
        self.rotate(1);
    }

    // Charge is sampled once per segment. Crossing a new low affects the
    // next segment, even when this segment still has whole steps to go.
    fn descend(&mut self, piece: Piece, distance: f64) -> i8 {
        self.raw_y = free_fall_y(self.raw_y, distance);
        let y = (height_origin(piece) - self.raw_y.ceil()) as i8;
        if distance > 0.0 && y < self.low {
            self.low = y;
            self.turns = 0;
            self.resets = 0;
        }
        y
    }
}

// On one fixed predecessor chain each positive-time cut belongs to a
// unique flight. At its exit take the key before any same-beat inputs.
// A later kick observes total rotations, a later landing observes resets.
#[derive(Hash, Eq, PartialEq)]
struct Cut {
    beat: u16,
    raw_y: u64,
    low: i8,
    turns: u8,
    resets: u8,
    total: u8,
}

struct Route<'a> {
    map: &'a CollisionMap,
    sdf: u8,
    deadline: u16,
    climb: bool,
    keys: Keys,
    failed: Option<std::collections::HashSet<Cut>>,
}

struct Descent<'a> {
    exit: Step,
    landing: bool,
    tail: &'a [Step],
    prime: bool,
}

impl Route<'_> {
    fn descend(
        &mut self,
        flight: &Descent<'_>,
        t: u16,
        clock: Clock,
        fall: FallState,
        cycles: &[Cycle],
    ) -> bool {
        let target = flight.exit.pose;
        let end = flight.exit.beat;
        let goal_y = height_origin(target.piece) - f64::from(target.y);
        let rows = goal_y - fall.raw_y.ceil();
        let required = flight.exit.required_y(clock, t, self.sdf);
        let phase = |c: &Cycle| c.raw_y + (fall.raw_y.floor() - c.raw_y.floor());
        let (least_y, best_y) = cycles
            .iter()
            .map(phase)
            .fold((fall.raw_y, fall.raw_y), |(low, high), y| {
                (low.min(y), high.max(y))
            });
        if best_y <= required {
            return false;
        }
        if flight.landing && self.sdf != 41 && flight.exit.min_phase > 0. {
            // Through .25G, even two beats earn only one soft minimum
            // when left uncut. A tight flight must take every soft cut
            // and use the fractional part of the last step before contact.
            let mut last = clock;
            last.advance(end - t - 1);
            let soft = 0.05 * f64::from(self.sdf);
            let fraction = (soft + 1.65).fract();
            let error = f64::from(end - t) * ROUNDING;
            if last.gravity <= 0.25
                && best_y - required < (soft - last.gravity / 10.).min(fraction) - error
            {
                // Every soft cut adds a multiple of .05. The gap to the
                // next grid point bounds how much phase can survive the
                // last crossing, including a possible pre-kick charge.
                let short = |y: f64| {
                    let gap = ((y - error) * 20.).ceil() / 20. - y;
                    fraction - gap + error < flight.exit.min_phase
                };
                if short(fall.raw_y) && cycles.iter().all(|c| short(c.raw_y)) {
                    return false;
                }
            }
        }
        let sub = (clock.now.ticks() % 50 / 5) as u16;
        let limit = (end - t).min(10 - sub);
        let insert = self.keys.len();
        let needs_cut = sub != 0 && t != 0 && self.keys.last().is_none_or(|k| k.0 != t);
        // On a restored piece two charges can give identical speed but
        // leave different answers to whether the next kick resets phase.
        let boosted_kick = fall.turns > 30 && fall.total <= 30;
        let max_reps: u8 = if cycles.is_empty() { 0 } else { 64 };
        let odd_limit = if cycles.iter().any(|c| c.split.is_some()) {
            max_reps
        } else {
            0
        };
        // First try the whole segment up to the next frame boundary.
        'cuts: for dt in (1..=limit).rev() {
            let frames = f64::from(sub + dt) / 10.0 - f64::from(sub) / 10.0;
            let later = end - t - dt;
            let earliest =
                required + f64::from(dt) * envelope::max_distance(clock.gravity, self.sdf);
            // A single long cut loses the finite SDF minimum of the
            // intermediate beats. Reject it before simulating each charge.
            // Only the first whole step and final fraction can round up.
            // Even the last segment of this flight has to leave enough
            // fractional height for the flight after the next set of taps.
            let need = earliest - best_y - 2.0 * ROUNDING;
            let base = clock.gravity * frames;
            let finite = self.sdf != 41;
            let soft = base.max(0.05) * f64::from(self.sdf);
            // Only support can clip a fall. If even the least advanced
            // phase overshoots the exit without boost, try natural fall
            // directly. Allow for rounding just as at the lower bound.
            let try_soft = finite && (flight.landing || least_y + soft <= goal_y + 2.0 * ROUNDING);
            let fast = if try_soft { soft } else { base };
            if fast + 0.5 * frames * 33.0 < need {
                continue;
            }
            let mut after = clock;
            after.advance(dt);
            // Before the deadline prefer fast cuts. At the deadline try
            // the shortest charge first. Beyond turn 30 each extra turn
            // contributes half a row per frame. Truncate the inverse to
            // keep the boundary turn for the exact floating-point check.
            let last = t + dt == self.deadline;
            let min = if fast < need {
                (30 + ((need - fast) / (0.5 * frames)) as u8).saturating_sub(fall.turns)
            } else if fast < earliest - fall.raw_y - 2.0 * ROUNDING {
                // A better pre-kick phase only becomes available once
                // some cycle reaches immunity, or the fall gets boost.
                31u8.saturating_sub(cycles.iter().map(|c| c.total).fold(fall.turns, u8::max))
            } else {
                0
            };
            let (lo, hi) = if last {
                (min, max_reps)
            } else {
                (0, max_reps.saturating_sub(min))
            };
            let counts = (((lo + 1) & !1)..=hi)
                .step_by(2)
                .chain(((lo | 1)..=hi.min(odd_limit)).step_by(2));
            for (soft, n) in [try_soft, false]
                .into_iter()
                .take(if try_soft { 2 } else { 1 })
                .flat_map(|soft| counts.clone().map(move |n| (soft, n)))
            {
                let reps = if last { n } else { max_reps - n };
                let mut charged = fall;
                charged.rotate(reps);
                let distance = if soft { fast } else { base }
                    + 0.5 * frames * f64::from(charged.turns.saturating_sub(30));
                if distance < need {
                    continue;
                }
                // In the air the last step may be fractional. On support
                // that same attempt would force a lock before the next tap.
                let distance = if flight.landing
                    && self.sdf != 41
                    && later == 0
                    && (target.y < charged.low || charged.resets < crate::realtime::MAX_LOCK_RESETS)
                {
                    distance.min(rows)
                } else {
                    if distance > rows + 1.0 || (flight.landing && distance > rows) {
                        continue;
                    }
                    distance
                };
                let mut previous = None;
                let sites = if reps == 0 { &[] } else { cycles };
                let odd = reps % 2 == 1;
                for cycle in sites
                    .iter()
                    .rev()
                    .filter(|c| !odd || c.split.is_some())
                    .map(Some)
                    .chain((reps == 0).then_some(None))
                {
                    let mut next = charged;
                    if let Some(c) = cycle
                        && c.total + reps > 30
                    {
                        // Charging before a kick can preserve the earlier phase.
                        next.raw_y = phase(c);
                    }
                    if previous == Some(next.raw_y) {
                        continue;
                    }
                    previous = Some(next.raw_y);
                    if cycle.is_some_and(|c| c.dx != 0) {
                        next.resets = (next.resets + 2).min(31);
                    }
                    let y = next.descend(target.piece, distance);
                    if next.raw_y <= earliest
                        || (later == 0 && y != target.y)
                        || (later != 0 && y <= target.y)
                    {
                        continue;
                    }
                    // Append in-place charges and soft edges in order. A
                    // soft release also creates the next integration cut.
                    let pending = match cycle {
                        Some(c) if c.at == insert && c.dx == 0 => {
                            self.keys.push((t, Pairs(c.pair, reps / 2)));
                            None
                        }
                        _ => cycle,
                    };
                    if soft {
                        self.keys.extend([(t, SoftDown), (t + dt, SoftUp)]);
                    } else if needs_cut && cycle.is_none() {
                        self.keys.extend([(t, SoftDown), (t, SoftUp)]);
                    }
                    if !self.resume(flight, t + dt, after, next, y) {
                        self.keys.truncate(insert);
                        if self.failed.is_none() {
                            // Above the record low, the climb's rotations
                            // add to this charge. Try a lighter approach to
                            // avoid locking before the final taps.
                            if self.climb && t + dt + 1 == self.deadline && y > next.low {
                                continue;
                            }
                            return false;
                        }
                        // Keep alternative phases for setting up the last
                        // tap and fall. Earlier in a finite flight, try one
                        // charge per cut length and leave other phases to
                        // the joint search for the unresolved exits.
                        if finite && !boosted_kick && self.deadline - (t + dt) > 2 {
                            continue 'cuts;
                        }
                        continue;
                    }
                    if let Some(c) = pending {
                        let split = if odd { c.split } else { None };
                        let replace = usize::from(odd);
                        let shift =
                            |dx| (dx != 0).then_some(if dx < 0 { MoveLeft } else { MoveRight });
                        self.keys.splice(
                            c.at..c.at + replace,
                            shift(c.dx)
                                .map(Tap)
                                .into_iter()
                                .chain((reps >= 2).then_some(Pairs(c.pair, reps / 2)))
                                .chain(shift(-c.dx).map(Tap))
                                .chain(split.into_iter().flatten().map(Tap))
                                .map(|command| (t, command)),
                        );
                    }
                    return true;
                }
            }
        }
        false
    }

    // A cut works only when its entire suffix works. This includes the
    // shifts, slams and kicks between this flight and the next one.
    fn resume(
        &mut self,
        flight: &Descent<'_>,
        t: u16,
        clock: Clock,
        fall: FallState,
        y: i8,
    ) -> bool {
        let state = Cut {
            beat: t,
            raw_y: fall.raw_y.to_bits(),
            low: fall.low,
            turns: fall.turns,
            resets: fall.resets,
            total: fall.total,
        };
        if self
            .failed
            .as_ref()
            .is_some_and(|failed| failed.contains(&state))
        {
            return false;
        }
        let mark = self.keys.len();
        let ok = if t == flight.exit.beat {
            self.follow(flight.tail, flight.exit.pose, t, clock, fall, flight.prime)
        } else {
            let local = charge_site(
                |p| self.map.collides(p),
                PieceState {
                    y,
                    ..flight.exit.pose
                },
                fall.total > 30,
            )
            .map(|(dx, pair)| Cycle {
                at: mark,
                dx,
                pair,
                split: None,
                raw_y: fall.raw_y,
                total: fall.total,
            });
            self.descend(flight, t, clock, fall, local.as_slice())
        };
        if !ok {
            self.keys.truncate(mark);
            if let Some(failed) = &mut self.failed {
                failed.insert(state);
            }
        }
        ok
    }

    fn follow(
        &mut self,
        mut steps: &[Step],
        mut pose: PieceState,
        t: u16,
        clock: Clock,
        mut fall: FallState,
        mut prime: bool,
    ) -> bool {
        let mut cycles = smallvec::SmallVec::<[Cycle; 6]>::new();
        while let Some((&exit, tail)) = steps.split_last() {
            steps = tail;
            let Step {
                pose: next,
                beat: end,
                ..
            } = exit;
            if self.deadline > t
                && let Some((_, pair)) =
                    charge_pair(|p| self.map.collides(p), pose, fall.total > 30)
            {
                if prime {
                    self.keys.push((t, Pairs(pair, 16)));
                    fall.rotate(32);
                    prime = false;
                }
                // Going via a third orientation adds one turn without a
                // kick. A pair alone can overshoot the next lock threshold.
                let split = if pose.rot != next.rot && (pose.x, pose.y) == (next.x, next.y) {
                    rotation_targets(pose.rot)
                        .into_iter()
                        .find(|&rot| {
                            rot != next.rot && !self.map.collides(&PieceState { rot, ..pose })
                        })
                        .map(|rot| [rotation_key(pose.rot, rot), rotation_key(rot, next.rot)])
                } else {
                    None
                };
                cycles.push(Cycle {
                    at: self.keys.len(),
                    dx: 0,
                    pair,
                    split,
                    raw_y: fall.raw_y,
                    total: fall.total,
                });
            }
            if pose.rot != next.rot {
                self.keys.push((t, Tap(rotation_key(pose.rot, next.rot))));
                fall.turn(pose, next);
            } else if pose.x != next.x {
                fall.resets = (fall.resets + 1).min(31);
                let key = if pose.x < next.x { MoveRight } else { MoveLeft };
                if pose.y != next.y {
                    self.keys
                        .extend([(t, SoftDown), (t, Tap(key)), (t, SoftUp)]);
                    if next.y < fall.low {
                        cycles.clear();
                    }
                    fall.descend(pose.piece, f64::from(pose.y - next.y));
                } else {
                    self.keys.push((t, Tap(key)));
                }
            } else {
                // At 51 turns even one beat travels more than a row.
                // Until a new low, no choice of cuts on this flight
                // can prevent a forced lock one row into the next.
                if self.sdf != 41
                    && fall.turns > 50
                    && fall.resets >= crate::realtime::MAX_LOCK_RESETS
                    && next.y >= fall.low
                {
                    let mut from = next;
                    for step in steps.iter().rev() {
                        let to = step.pose;
                        if to.y < fall.low {
                            break;
                        }
                        if step.beat != end {
                            if to == from.offset(0, -1) && self.map.collides(&to.offset(0, -1)) {
                                return false;
                            }
                            break;
                        }
                        from = to;
                    }
                }
                let landing = self.map.collides(&next.offset(0, -1));
                let flight = Descent {
                    exit,
                    landing,
                    tail: steps,
                    prime,
                };
                if self.sdf == 41
                    && landing
                    && (next.y < fall.low || fall.resets < crate::realtime::MAX_LOCK_RESETS)
                {
                    let mark = self.keys.len();
                    self.keys.extend([(t, SoftDown), (end, SoftUp)]);
                    let mut slam = fall;
                    slam.descend(pose.piece, f64::from(pose.y - next.y));
                    let mut finish = clock;
                    finish.advance(end - t);
                    if self.resume(&flight, end, finish, slam, next.y) {
                        return true;
                    }
                    self.keys.truncate(mark);
                }
                return self.descend(&flight, t, clock, fall, &cycles);
            }
            pose = next;
        }
        assert_eq!(t, self.deadline);
        true
    }
}

// Contact can clip the phase needed after the next kick. In the open
// band, fall beside the support instead and slide back on the same cut.
fn slide_in(
    input: &Input,
    map: &CollisionMap,
    deadline: u16,
    root: Node,
    steps: &mut Vec<Step>,
    k: usize,
    trial: Trial,
) -> Option<Keys> {
    let exit = steps[k];
    if !map.collides(&exit.pose.offset(0, -1)) {
        return None;
    }
    for dx in [-1, 1] {
        let side = exit.pose.offset(dx, 0);
        let top = PieceState {
            y: input.spawn.y,
            ..side
        };
        if map.collides(&top) || map.drop_y(&top) >= side.y {
            continue;
        }
        steps.insert(k + 1, Step { pose: side, ..exit });
        steps.insert(
            k + 2,
            Step {
                pose: top,
                beat: 0,
                min_phase: 0.,
            },
        );
        if let Some(keys) = compile(input, map, deadline, root, steps, false, trial) {
            return Some(keys);
        }
        steps.drain(k + 1..k + 3);
    }
    None
}

fn compile(
    input: &Input,
    map: &CollisionMap,
    deadline: u16,
    root: Node,
    steps: &[Step],
    prime: bool,
    trial: Trial,
) -> Option<Keys> {
    let mut route = Route {
        map,
        sdf: input.sdf,
        deadline,
        climb: trial == Trial::Climb,
        keys: Vec::with_capacity(steps.len() + 3 * usize::from(deadline) + 2),
        failed: (trial == Trial::Search).then(Default::default),
    };
    let mut fall = input.fall.branch(input.hold, input.spawn);
    if input.hold {
        if matches!(root.parent, Parent::HoldSlam) {
            route
                .keys
                .extend([(0, SoftDown), (0, Tap(Hold)), (0, SoftUp)]);
            fall.descend(root.pose.piece, f64::from(input.spawn.y - root.pose.y));
        } else {
            route.keys.push((0, Tap(Hold)));
        }
    }
    if !route.follow(steps, root.pose, 0, input.clock, fall, prime) {
        return None;
    }
    route.keys.push((deadline, Tap(HardDrop)));
    Some(route.keys)
}
