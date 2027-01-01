use super::*;
use crate::realtime::{free_fall_y, height_origin};
use InputKey::*;

// The oracle accepts physical taps and separate edges for a held soft drop.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Command {
    Tap(InputKey),
    SoftDown,
    SoftUp,
}
use Command::*;

#[cfg(test)]
impl Serialize for Command {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(match self {
            Tap(MoveLeft) => "moveLeft",
            Tap(MoveRight) => "moveRight",
            Tap(RotateCw) => "rotateCW",
            Tap(RotateCcw) => "rotateCCW",
            Tap(Rotate180) => "rotate180",
            Tap(Hold) => "hold",
            Tap(HardDrop) => "hardDrop",
            Tap(SoftDrop) => "softDrop",
            SoftDown => "+softDrop",
            SoftUp => "-softDrop",
        })
    }
}

type Keys = Vec<(u16, Command)>;

mod alternatives;
pub(super) use alternatives::Alternatives;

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
        for _ in beat..self.beat {
            raw_y -= envelope::max_distance(clock.gravity, sdf);
            clock.advance(1);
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
    // On the first cut there is no flight to schedule. A change of
    // height without a turn is a slam on a shift or on Hold.
    pub(super) fn taps(&self, hold: bool, mut i: usize, keys: &mut Keys) {
        keys.clear();
        keys.push((0, Tap(HardDrop)));
        loop {
            let node = self.nodes[i];
            let (key, slam) = match node.parent {
                Parent::From(parent) => {
                    i = parent;
                    let from = self.nodes[i].pose;
                    if from.rot != node.pose.rot {
                        (rotation_key(from.rot, node.pose.rot), false)
                    } else {
                        let key = if from.x < node.pose.x {
                            MoveRight
                        } else {
                            MoveLeft
                        };
                        (key, from.y != node.pose.y)
                    }
                }
                Parent::HoldSlam => (Hold, true),
                Parent::Spawn if hold => (Hold, false),
                Parent::Spawn => break,
                Parent::Air => unreachable!(),
            };
            if slam {
                keys.extend([(0, SoftUp), (0, Tap(key)), (0, SoftDown)]);
            } else {
                keys.push((0, Tap(key)));
            }
            if key == Hold {
                break;
            }
        }
        keys.reverse();
    }

    // The first geometric predecessor may require a rotation in a narrow
    // shaft. Try other final edges before opening up the whole prefix.
    pub(super) fn route(
        &self,
        input: &Input,
        goal: &Landing,
        alternatives: &mut Option<Box<Alternatives>>,
    ) -> Option<Keys> {
        if goal.beat == 0 {
            let mut keys = Vec::with_capacity(10);
            self.taps(input.hold, goal.node, &mut keys);
            return Some(keys);
        }
        let board = &input.board;
        let trace = |mut i: usize, last: Option<PieceState>| {
            let mut steps = Vec::new();
            let mut remaining = goal.beat;
            if let Some(pose) = last {
                steps.push(Step {
                    pose,
                    beat: goal.beat,
                    min_phase: 0.0,
                });
            }
            loop {
                let node = self.nodes[i];
                match node.parent {
                    Parent::Spawn | Parent::HoldSlam => {
                        return compile(input, goal, node, &steps, false)
                            .or_else(|| compile(input, goal, node, &steps, true));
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
                    // Straight flights choose their own intermediate cuts.
                    if steps.last().is_some_and(|s| s.beat > beat) {
                        continue;
                    }
                }
                let min_phase = steps
                    .last()
                    .map_or(0.0, |s| s.required_before(input, node.pose, beat));
                steps.push(Step {
                    pose: node.pose,
                    beat,
                    min_phase,
                });
            }
        };
        if let Some(keys) = trace(goal.node, None) {
            return Some(keys);
        }
        for (i, node) in self
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.beat == goal.beat)
        {
            let shifts = [-1, 1]
                .into_iter()
                .filter_map(|dx| shift(board, node.pose, dx).map(|p| (p, Spin::None)));
            let rotations = rotation_targets(node.pose.rot)
                .into_iter()
                .filter_map(|to| rotate(board, node.pose, to).map(|r| (r.state, r.spin)));
            for (pose, spin) in shifts.chain(rotations) {
                let landed = PieceState {
                    y: drop_y(board, &pose),
                    ..pose
                };
                if output_key(&landed, spin) == goal.key
                    && let Some(keys) = trace(i, Some(pose))
                {
                    return Some(keys);
                }
            }
        }
        if input.sdf != 41 {
            return None;
        }
        alternatives
            .get_or_insert_with(|| Box::new(Alternatives::new(self, input)))
            .route(input, goal)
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
    board: &Board,
    pose: PieceState,
    allow_kick: bool,
) -> Option<(u8, [InputKey; 2])> {
    [2, 1, 3].into_iter().find_map(|d| {
        let rot = (pose.rot + d) % 4;
        if board.collides_active(&PieceState { rot, ..pose }) {
            if !allow_kick {
                return None;
            }
            let via = rotate(board, pose, rot)?.state;
            if via.y != pose.y || rotate(board, via, pose.rot)?.state != pose {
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
    board: &Board,
    pose: PieceState,
    allow_kick: bool,
) -> Option<(i8, u8, [InputKey; 2])> {
    [0, -1, 1].into_iter().find_map(|dx| {
        let site = pose.offset(dx, 0);
        if dx != 0 && board.collides_active(&site) {
            return None;
        }
        charge_pair(board, site, allow_kick).map(|(rot, pair)| (dx, rot, pair))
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
    board: &'a Board,
    sdf: u8,
    deadline: u16,
    keys: Keys,
    failed: std::collections::HashSet<Cut>,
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
        let required = flight.exit.required_y(clock, t, self.sdf);
        let best_y = cycles.iter().fold(fall.raw_y, |y, c| {
            y.max(c.raw_y + (fall.raw_y.floor() - c.raw_y.floor()))
        });
        if best_y <= required {
            return false;
        }
        let sub = (clock.now.ticks() % 50 / 5) as u16;
        let limit = (end - t).min(10 - sub);
        let insert = self.keys.len();
        let needs_cut = sub != 0 && t != 0 && self.keys.last().is_none_or(|k| k.0 != t);
        // On a restored piece two charges can give identical speed but
        // leave different answers to whether the next kick resets phase.
        let boosted_kick = fall.turns > 30 && fall.total <= 30;
        let max_reps = if cycles.is_empty() { 0 } else { 64 };
        let odd_limit = if cycles.iter().any(|c| c.split.is_some()) {
            max_reps
        } else {
            0
        };
        // First try the whole segment up to the next frame boundary.
        'cuts: for dt in (1..=limit).rev() {
            let frames = f64::from(sub + dt) / 10.0 - f64::from(sub) / 10.0;
            let later = end - t - dt;
            let mut after = clock;
            after.advance(dt);
            let earliest =
                required + f64::from(dt) * envelope::max_distance(clock.gravity, self.sdf);
            // A single long cut loses the finite SDF minimum of the
            // intermediate beats. Reject it before simulating each charge.
            // Only the first whole step and final fraction can round up.
            let need = if later == 0 { goal_y - 1.0 } else { earliest } - best_y - 2.0 * ROUNDING;
            let base = clock.gravity * frames;
            let finite = self.sdf != 41;
            let fast = if finite {
                base.max(0.05) * f64::from(self.sdf)
            } else {
                base
            };
            if fast + 0.5 * frames * 33.0 < need {
                continue;
            }
            let counts = (0..=max_reps).step_by(2).chain((1..odd_limit).step_by(2));
            for (soft, n) in [finite, false]
                .into_iter()
                .take(if self.sdf == 41 { 1 } else { 2 })
                .flat_map(|soft| counts.clone().map(move |n| (soft, n)))
            {
                let reps = if t + dt == self.deadline {
                    n
                } else {
                    max_reps - n
                };
                let mut charged = fall;
                charged.rotate(reps);
                let distance = if soft { fast } else { base }
                    + 0.5 * frames * f64::from(charged.turns.saturating_sub(30));
                if distance < need {
                    continue;
                }
                // In the air the last step may be fractional. On support
                // that same attempt would force a lock before the next tap.
                let rows = goal_y - fall.raw_y.ceil();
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
                        next.raw_y = c.raw_y + (fall.raw_y.floor() - c.raw_y.floor());
                    }
                    if previous == Some(next.raw_y) {
                        continue;
                    }
                    previous = Some(next.raw_y);
                    if cycle.is_some_and(|c| c.dx != 0) {
                        next.resets = (next.resets + 2).min(31);
                    }
                    let y = next.descend(target.piece, distance);
                    if (later == 0 && y != target.y)
                        || (later != 0 && (y <= target.y || next.raw_y <= earliest))
                    {
                        continue;
                    }
                    if !self.resume(flight, t + dt, after, next, y) {
                        // Keep alternative phases for setting up the last
                        // tap and fall. Earlier in a finite flight, try one
                        // charge per cut length and leave other phases to
                        // the joint search for the unresolved exits.
                        if finite && !boosted_kick && self.deadline - (t + dt) > 2 {
                            continue 'cuts;
                        }
                        continue;
                    }
                    // Insert on unwind so failed cuts never alter the tape.
                    if soft {
                        self.keys
                            .splice(insert..insert, [(t, SoftDown), (t + dt, SoftUp)]);
                    }
                    if let Some(c) = cycle {
                        let split = if odd { c.split } else { None };
                        let replace = usize::from(odd);
                        let shift =
                            |dx| (dx != 0).then_some(if dx < 0 { MoveLeft } else { MoveRight });
                        let turns = c.pair.into_iter().cycle().take(usize::from(reps) - replace);
                        self.keys.splice(
                            c.at..c.at + replace,
                            shift(c.dx)
                                .into_iter()
                                .chain(turns)
                                .chain(shift(-c.dx))
                                .chain(split.into_iter().flatten())
                                .map(|key| (t, Tap(key))),
                        );
                    } else if needs_cut && !soft {
                        // A zero-duration tap creates an integration boundary
                        // without holding soft drop during the fall.
                        self.keys
                            .splice(insert..insert, [(t, SoftDown), (t, SoftUp)]);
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
        if self.failed.contains(&state) {
            return false;
        }
        let mark = self.keys.len();
        let ok = if t == flight.exit.beat {
            self.follow(flight.tail, flight.exit.pose, t, clock, fall, flight.prime)
        } else {
            let local = charge_site(
                self.board,
                PieceState {
                    y,
                    ..flight.exit.pose
                },
                fall.total > 30,
            )
            .map(|(dx, _, pair)| Cycle {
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
            self.failed.insert(state);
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
        let mut cycles = Vec::new();
        while let Some((&exit, tail)) = steps.split_last() {
            steps = tail;
            let Step {
                pose: next,
                beat: end,
                ..
            } = exit;
            if self.deadline > t
                && let Some((_, pair)) = charge_pair(self.board, pose, fall.total > 30)
            {
                if prime {
                    self.keys
                        .extend(pair.into_iter().cycle().take(32).map(|key| (t, Tap(key))));
                    fall.rotate(32);
                    prime = false;
                }
                // Going via a third orientation adds one turn without a
                // kick. A pair alone can overshoot the next lock threshold.
                let split = if pose.rot != next.rot && (pose.x, pose.y) == (next.x, next.y) {
                    rotation_targets(pose.rot)
                        .into_iter()
                        .find(|&rot| {
                            rot != next.rot
                                && !self.board.collides_active(&PieceState { rot, ..pose })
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
                let landing = self.board.collides_active(&next.offset(0, -1));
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

fn compile(input: &Input, goal: &Landing, root: Node, steps: &[Step], prime: bool) -> Option<Keys> {
    let mut route = Route {
        board: &input.board,
        sdf: input.sdf,
        deadline: goal.beat,
        keys: Vec::with_capacity(steps.len() + 4),
        failed: Default::default(),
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
    route.keys.push((goal.beat, Tap(HardDrop)));
    Some(route.keys)
}
