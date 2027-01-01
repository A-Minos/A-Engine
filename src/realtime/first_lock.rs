//! First lock on the replay grid, with no intervening external events.
//! See experiments/first-lock: horizontal repeats can be moved to the
//! start of their gravity segment, so input charge need not be a vertex.
use super::{HorizontalDirection, InputEvent, InputKey, KeyEdge, RealtimeGame, height_origin};
use crate::movegen::timed::Envelope;
use crate::movegen::{CollisionMap, OutputKey, output_key};
use crate::{PieceState, Spin, Time, landings};
use std::collections::{BTreeMap, HashMap, HashSet};

mod reverse;

/// One earliest first lock, including its actual final orientation. Distinct
/// outputs are identified by cells, piece, Spin, and whether Hold was used.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct FirstLock {
    pub at: Time,
    pub state: PieceState,
    pub spin: Spin,
    pub used_hold: bool,
    /// Absolute timestamps. Apply in order to the original snapshot.
    pub inputs: Vec<InputEvent>,
}

// Time and gravity are common to the whole layer. Soft drop can be toggled
// before every tap or interval. Preserve every bit of each accumulator.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Body {
    pose: PieceState,
    spin: Spin,
    y: u64,
    locking: u64,
    low: i8,
    turns: u8,
    total: u8,
    resets: u8,
    safe: u8,
    held: bool,
}

impl Body {
    fn read(g: &RealtimeGame, held: bool) -> Self {
        Self {
            pose: g.game.active(),
            spin: g.spin,
            y: g.falling_y.to_bits(),
            locking: g.locking.to_bits(),
            low: g.lowest_y,
            turns: g.rotation_resets,
            total: g.total_rotations.min(31) as u8,
            // At and above the cap all future lock tests agree until a new low.
            resets: g.lock_resets.min(super::MAX_LOCK_RESETS),
            safe: g.safe_lock_steps,
            held,
        }
    }

    // Only near a whole number can the client's six-digit nudge skip an
    // integer origin. After a kick from an integer the raw projection can
    // also differ from the SRS pose until the next successful fall.
    fn regular(self) -> bool {
        let raw = f64::from_bits(self.y);
        let margin = 0.0000005 + 64.0 * f64::EPSILON;
        raw.ceil() == height_origin(self.pose.piece) - f64::from(self.pose.y)
            && (margin..=1.0 - margin).contains(&(raw - raw.floor()))
    }

    fn projection(self) -> (PieceState, Spin, bool, Option<(u64, u8)>) {
        (
            self.pose,
            self.spin,
            self.held,
            (!self.regular()).then_some((self.y, self.total)),
        )
    }

    fn load(self, g: &mut RealtimeGame, now: Time, soft: bool) {
        g.game.active = self.pose;
        g.spin = self.spin;
        g.falling_y = f64::from_bits(self.y);
        g.locking = f64::from_bits(self.locking);
        g.lowest_y = self.low;
        g.rotation_resets = self.turns;
        g.total_rotations = self.total.into();
        g.lock_resets = self.resets;
        g.safe_lock_steps = self.safe;
        g.soft_drop_held = soft;
        g.now = now;
    }
}

#[derive(Clone, Copy)]
enum Action {
    Start,
    Tap(InputKey),
    Slam(InputKey),
    Charge([InputKey; 2], u8),
    Wait { soft: bool },
}

#[derive(Clone, Copy)]
struct Link {
    parent: usize,
    at: Time,
    action: Action,
}

#[derive(Clone, Copy)]
struct Node {
    body: Body,
    link: usize,
}

#[derive(Default)]
struct Layer {
    queue: Vec<Node>,
    seen: HashSet<Body>,
    sample: bool,
}

impl Layer {
    fn insert(&mut self, body: Body, via: Link, links: &mut Vec<Link>) {
        // The sample pass tries actual witnesses using one representative
        // per regime. Its misses must go through the lossless pass.
        let key = if self.sample {
            Body {
                y: u64::from(f64::from_bits(body.y).fract() > 0.1),
                locking: 0,
                turns: match body.turns {
                    0..=30 => 0,
                    31..=49 => 31,
                    50..=62 => 50,
                    _ => 63,
                },
                total: body.total / 31,
                resets: body.resets / super::MAX_LOCK_RESETS,
                ..body
            }
        } else {
            body
        };
        if self.seen.insert(key) {
            self.queue.push(Node {
                body,
                link: links.len(),
            });
            links.push(via);
        }
    }
}

type Target = (bool, OutputKey);

struct Search<'a> {
    initial: &'a RealtimeGame,
    scratch: RealtimeGame,
    swap: Option<PieceState>,
    deadline: Time,
    links: Vec<Link>,
    layers: BTreeMap<Time, Layer>,
    locks: HashMap<Target, FirstLock>,
    possible: HashSet<Target>,
}

// One cut can end at any remaining subframe up to the frame boundary.
// Do not manufacture cuts on a long wait: they change rounding and gravity.
fn cuts(now: Time, deadline: Time) -> impl Iterator<Item = Time> {
    let t = now.ticks();
    let last = deadline.ticks().min(t.saturating_add(50 - t % 50));
    (t / 5 + 1..=last / 5).map(|beat| Time::from_ticks(beat * 5))
}

impl RealtimeGame {
    /// Enumerate every reachable first lock at its earliest replay cut.
    /// A long search can be restricted with [`Self::first_locks_until`].
    pub fn first_locks(&self) -> Vec<FirstLock> {
        self.first_locks_until(Time::from_ticks(u64::MAX))
    }

    /// Earliest first locks through an inclusive absolute deadline. Inputs
    /// are allowed at multiples of five ticks. A non-aligned snapshot keeps
    /// its original held keys until the first input or frame boundary.
    pub fn first_locks_until(&self, deadline: Time) -> Vec<FirstLock> {
        if self.game.is_dead() || deadline < self.now {
            return Vec::new();
        }
        let swap = self.game.branch_start(true);
        if let Some(locks) = self.direct_locks(swap, deadline) {
            return locks;
        }
        let mut scratch = self.clone();
        scratch.last_horizontal = None;
        let mut search = Search {
            initial: self,
            scratch,
            swap,
            deadline,
            links: Vec::new(),
            layers: BTreeMap::new(),
            locks: HashMap::new(),
            possible: HashSet::new(),
        };
        search.start();
        search.run();
        let mut result = search.locks.into_values().collect::<Vec<_>>();
        result.sort_unstable_by_key(|l| (l.at, l.used_hold, output_key(&l.state, l.spin)));
        result
    }

    // All wall-legal columns can be reached by rotating in the middle
    // and then shifting. When they exhaust the geometric set there are
    // no tucks left to time. The same argument covers a safe-lock wait
    // if even maximum boost cannot touch the stack before it expires.
    fn direct_locks(&self, swap: Option<PieceState>, deadline: Time) -> Option<Vec<FirstLock>> {
        use InputKey::*;
        let active = self.game.active();
        if self.spin != Spin::None
            || active != active.piece.spawn()
            || !self.now.ticks().is_multiple_of(5)
            || !Body::read(self, self.game.hold_used()).regular()
            || self.gravity >= 20.0
        {
            return None;
        }
        let board = self.game.board();
        let terrain = board
            .cols
            .iter()
            .fold(board.unknown_garbage_rows, |a, b| a | b);
        let top = (64 - terrain.leading_zeros()) as i8;
        if top >= active.y || swap.is_some_and(|p| p != p.piece.spawn() || top >= p.y) {
            return None;
        }
        let at = Time::from_ticks(
            self.now
                .ticks()
                .checked_add(u64::from(self.safe_lock_steps) * 5)?,
        );
        let mut prefix = Vec::new();
        for (held, key) in [
            (self.left.held, MoveLeft),
            (self.right.held, MoveRight),
            (self.soft_drop_held, SoftDrop),
        ] {
            if held {
                prefix.push(InputEvent {
                    at: self.now,
                    key,
                    edge: KeyEdge::Up,
                });
            }
        }
        if self.safe_lock_steps != 0 {
            let mut gravity = self.gravity;
            if self.now.logic_frame_floor() != at.logic_frame_floor() {
                crate::rules::finish_gravity_frame(&mut gravity, at.logic_frame_floor());
            }
            let sdf = self.handling.sdf as f64;
            let gap = active.y.min(swap.map_or(active.y, |p| p.y)) - top;
            if self.timing.sdf == 41
                || gravity >= 20.0
                || self.handling.may_20g && gravity * sdf >= 20.0
                || (1.650002 + (gravity / 10.0).max(0.05) * sdf) * f64::from(self.safe_lock_steps)
                    + 1.0
                    >= f64::from(gap)
            {
                return None;
            }
            // Every positive segment, including a frame end, consumes
            // one step. At most one such segment fits between grid cuts.
            if at > deadline {
                return Some(Vec::new());
            }
            for t in 1..self.safe_lock_steps {
                prefix.push(InputEvent {
                    at: Time::from_ticks(self.now.ticks() + 5 * u64::from(t)),
                    key: SoftDrop,
                    edge: KeyEdge::Up,
                });
            }
        }
        let mut locks = Vec::with_capacity(68);
        for (hold, pose) in [(false, Some(active)), (true, swap)] {
            let Some(pose) = pose else { continue };
            let map = CollisionMap::new(board, pose.piece);
            for (state, spin) in landings(board, pose).iter() {
                if spin != Spin::None || map.drop_y(&PieceState { y: pose.y, ..state }) != state.y {
                    return None;
                }
                let dx = state.x - pose.x;
                let mut inputs = Vec::with_capacity(
                    prefix.len()
                        + 2 * (usize::from(dx.unsigned_abs())
                            + usize::from(hold)
                            + usize::from(state.rot != 0)
                            + 1),
                );
                inputs.extend_from_slice(&prefix);
                let mut tap = |key| {
                    inputs.push(InputEvent {
                        at,
                        key,
                        edge: KeyEdge::Down,
                    });
                    inputs.push(InputEvent {
                        at,
                        key,
                        edge: KeyEdge::Up,
                    });
                };
                if hold {
                    tap(Hold);
                }
                if state.rot != 0 {
                    tap(match state.rot {
                        1 => RotateCw,
                        2 => Rotate180,
                        _ => RotateCcw,
                    });
                }
                for _ in 0..dx.unsigned_abs() {
                    tap(if dx < 0 { MoveLeft } else { MoveRight });
                }
                tap(HardDrop);
                locks.push(FirstLock {
                    at,
                    state,
                    spin,
                    used_hold: hold || self.game.hold_used(),
                    inputs,
                });
            }
        }
        Some(locks)
    }
}

impl Search<'_> {
    fn start(&mut self) {
        let g = self.initial;
        let held = g.game.hold_used();
        if g.now.ticks().is_multiple_of(5) {
            let root = Link {
                parent: 0,
                at: g.now,
                action: Action::Start,
            };
            self.layers.entry(g.now).or_default().insert(
                Body::read(g, held),
                root,
                &mut self.links,
            );
        } else {
            for at in cuts(g.now, self.deadline) {
                let mut original = g.clone();
                let locked = original.advance_motion(at);
                let via = Link {
                    parent: 0,
                    at,
                    action: Action::Start,
                };
                if locked {
                    while original.internal_fall(1.0) {}
                    let link = self.links.len();
                    self.links.push(via);
                    self.record(original.game.active(), original.spin, held, link, false);
                } else {
                    self.layers.entry(at).or_default().insert(
                        Body::read(&original, held),
                        via,
                        &mut self.links,
                    );
                }
            }
        }
        // The ordinary geometric set allows arbitrary clear descents.
        // After an off-grid advance, start from each possible first cut.
        let mut starts = HashSet::new();
        for layer in self.layers.values() {
            for node in &layer.queue {
                starts.insert(node.body);
            }
        }
        for body in starts {
            self.include_landings(body.pose, body.held);
            if body.spin != Spin::None {
                let rest = crate::movement::hard_drop(g.game.board(), body.pose);
                self.possible
                    .insert((body.held, output_key(&rest, body.spin)));
            }
            if !body.regular() {
                self.boundary_landings(body);
            }
        }
        if let Some(p) = self.swap {
            self.include_landings(p, true);
        }
    }

    fn include_landings(&mut self, pose: PieceState, held: bool) {
        for (s, spin) in landings(self.initial.game.board(), pose).iter() {
            self.possible.insert((held, output_key(&s, spin)));
        }
    }

    // A whole-step probe starting on a rounding boundary may stop one
    // row early, or skip an obstruction after a phase-resetting kick.
    // Project those terminals explicitly up to the first successful fall;
    // subsequent heights are inside their rows again.
    fn boundary_landings(&mut self, start: Body) {
        let mut queue = vec![start];
        let mut seen = HashSet::new();
        let mut extra = HashSet::new();
        let mut i = 0;
        while i < queue.len() {
            let b = queue[i];
            i += 1;
            if !seen.insert(b.projection()) {
                continue;
            }
            let g = &mut self.scratch;
            b.load(g, self.initial.now, false);
            while g.internal_fall(1.0) {}
            let end = g.game.active();
            self.possible.insert((b.held, output_key(&end, b.spin)));
            let below = b.pose.offset(0, -1);
            let skip = b.pose.offset(0, -2);
            if g.game.board().collides_active(&below)
                && !g.game.board().collides_active(&skip)
                && f64::from_bits(b.y).ceil() > height_origin(b.pose.piece) - f64::from(b.pose.y)
            {
                extra.insert(skip);
            }
            immediate(g, self.initial.now, b, None, |next, _| {
                if !next.regular() {
                    queue.push(next);
                }
            });
        }
        for pose in extra {
            self.include_landings(pose, start.held);
        }
    }

    fn record(&mut self, state: PieceState, spin: Spin, used_hold: bool, link: usize, hard: bool) {
        let at = self.links[link].at;
        let key = (used_hold, output_key(&state, spin));
        if self.locks.get(&key).is_some_and(|l| l.at <= at) {
            return;
        }
        let inputs = self.tape(link, hard);
        self.locks.insert(
            key,
            FirstLock {
                at,
                state,
                spin,
                used_hold,
                inputs,
            },
        );
    }

    fn tape(&self, mut link: usize, hard: bool) -> Vec<InputEvent> {
        use InputKey::*;
        use KeyEdge::*;
        let mut reversed = Vec::new();
        let mut emit = |at, key, edge| reversed.push(InputEvent { at, key, edge });
        let at = self.links[link].at;
        if hard {
            emit(at, HardDrop, Up);
            emit(at, HardDrop, Down);
        }
        loop {
            let Link { parent, at, action } = self.links[link];
            match action {
                Action::Start => {
                    let g = self.initial;
                    if g.left.held {
                        emit(at, MoveLeft, Up);
                    }
                    if g.right.held {
                        emit(at, MoveRight, Up);
                    }
                    if g.soft_drop_held || at != g.now {
                        emit(at, SoftDrop, Up);
                    }
                    break;
                }
                Action::Tap(k) => {
                    emit(at, k, Up);
                    emit(at, k, Down);
                }
                Action::Slam(k) => {
                    emit(at, SoftDrop, Up);
                    emit(at, k, Up);
                    emit(at, k, Down);
                    emit(at, SoftDrop, Down);
                }
                Action::Charge(pair, n) => {
                    for key in pair.into_iter().rev().cycle().take(n.into()) {
                        emit(at, key, Up);
                        emit(at, key, Down);
                    }
                }
                Action::Wait { soft } => {
                    emit(at, SoftDrop, Up);
                    if soft {
                        emit(self.links[parent].at, SoftDrop, Down);
                    }
                }
            }
            link = parent;
        }
        reversed.reverse();
        reversed
    }

    fn complete(&self, now: Time) -> bool {
        self.locks.len() >= self.possible.len()
            && self
                .possible
                .iter()
                .all(|k| self.locks.get(k).is_some_and(|l| l.at <= now))
    }

    // A matching lower bound and a real first-lock witness settle a goal
    // without enumerating the counter combinations that lead to it.
    fn forecast(&mut self) -> BTreeMap<u16, Vec<Target>> {
        let g = self.initial;
        let mut releases = Vec::new();
        for (held, key) in [
            (g.left.held, InputKey::MoveLeft),
            (g.right.held, InputKey::MoveRight),
            (g.soft_drop_held, InputKey::SoftDrop),
        ] {
            if held {
                releases.push(InputEvent {
                    at: g.now,
                    key,
                    edge: KeyEdge::Up,
                });
            }
        }
        let mut pending = BTreeMap::<u16, Vec<Target>>::new();
        for hold in [false, true] {
            let used = hold || g.game.hold_used();
            if !self
                .possible
                .iter()
                .any(|k| k.0 == used && !self.locks.contains_key(k))
            {
                continue;
            }
            let Some(mut envelope) = Envelope::new(
                &g.game,
                g.clock(),
                g.fall_state(),
                g.spin,
                g.handling,
                hold,
                self.deadline,
            ) else {
                continue;
            };
            let goals = envelope.goals().collect::<Vec<_>>();
            for (key, beat) in goals {
                let target = (used, key);
                if self.locks.contains_key(&target) {
                    continue;
                }
                let delay = crate::Duration::from_subframes(beat.into());
                if delay > self.deadline - g.now {
                    continue;
                }
                pending.entry(beat.max(1)).or_default().push(target);
                if beat == 0 {
                    continue;
                }
                let Some(inputs) = envelope.witness(key, &releases) else {
                    continue;
                };
                let at = g.now + delay;
                let mut trial = g.clone();
                'tape: for &event in &inputs {
                    let Ok(events) = trial.input(event) else {
                        break;
                    };
                    for ev in events {
                        if let super::RuntimeEvent::Locked {
                            at: stamp,
                            placement,
                            used_hold,
                            ..
                        } = ev
                        {
                            if stamp == at
                                && used_hold == used
                                && output_key(&placement.state, placement.spin) == key
                            {
                                self.locks.insert(
                                    target,
                                    FirstLock {
                                        at,
                                        state: placement.state,
                                        spin: placement.spin,
                                        used_hold,
                                        inputs,
                                    },
                                );
                            }
                            break 'tape;
                        }
                    }
                }
            }
        }
        pending
    }

    fn run(&mut self) {
        let now = self.initial.now;
        if now.ticks().is_multiple_of(5) {
            let root = self.layers[&now].queue[0];
            if root.body.regular() {
                self.instant(now, &[root]);
                if self.complete(now) || cuts(now, self.deadline).next().is_none() {
                    return;
                }
                let mut pending = self.forecast();
                for goals in pending.values_mut() {
                    goals.retain(|k| !self.locks.contains_key(k));
                }
                if pending.values().all(Vec::is_empty) {
                    return;
                }
                let mut graph = reverse::Graph::new(self.initial);
                let reachable = graph.reachable(self.initial);
                self.possible.clear();
                // Unsettled signatures have no earlier witness. Search
                // successive cuts, so the first match is optimal even if
                // the work within a single deadline runs in depth order.
                let mark = self.links.len();
                pending.retain(|_, keys| {
                    keys.retain(|k| reachable.contains(k));
                    !keys.is_empty()
                });
                let at = |beats: u64| Time::from_ticks(now.ticks() + beats * 5);
                let deadline = (self.deadline - now).ticks() / 5;
                let mut beats = 1;
                while beats <= deadline {
                    if self.possible.is_empty() {
                        let Some((&next, _)) = pending.first_key_value() else {
                            return;
                        };
                        beats = u64::from(next);
                    }
                    if let Ok(t) = u16::try_from(beats)
                        && let Some(targets) = pending.remove(&t)
                    {
                        self.possible.extend(targets);
                    }
                    // Reuse the reverse labels across a window. A later
                    // peak gravity may admit extra paths but cannot rule
                    // out a path at an earlier cut.
                    let mut window = deadline.min(beats * 2);
                    if let Some((&next, _)) = pending.first_key_value() {
                        window = window.min(u64::from(next) - 1);
                    }
                    if beats < u64::from(root.body.safe) {
                        window = window.min(u64::from(root.body.safe) - 1);
                    }
                    let slice = graph.slice(self.initial, &self.possible, at(window));
                    while beats <= window && !slice.allows(root.body, beats as usize) {
                        beats += 1;
                    }
                    if beats > window {
                        continue;
                    }
                    let end = at(beats);
                    self.until(root, end, &slice, true);
                    self.possible.retain(|key| !self.locks.contains_key(key));
                    self.links.truncate(mark);
                    if !self.possible.is_empty() {
                        let exact = graph.slice(self.initial, &self.possible, end);
                        if exact.allows(root.body, beats as usize) {
                            self.until(root, end, &exact, false);
                            self.possible.retain(|key| !self.locks.contains_key(key));
                            self.links.truncate(mark);
                        }
                    }
                    beats += 1;
                }
                return;
            }
        }
        let mut prev = self.initial.now;
        while let Some((now, mut layer)) = self.layers.pop_first() {
            if prev.logic_frame_floor() != now.logic_frame_floor() {
                crate::rules::finish_gravity_frame(
                    &mut self.scratch.gravity,
                    now.logic_frame_floor(),
                );
            }
            prev = now;
            let last = cuts(now, self.deadline).next().is_none();
            self.instant(now, &layer.queue);
            if last || self.complete(now) {
                break;
            }
            let mut i = 0;
            while i < layer.queue.len() {
                let node = layer.queue[i];
                i += 1;
                let mut push = |body, action| {
                    layer.insert(
                        body,
                        Link {
                            at: now,
                            parent: node.link,
                            action,
                        },
                        &mut self.links,
                    )
                };
                immediate(&mut self.scratch, now, node.body, self.swap, &mut push);
                for end in cuts(now, self.deadline) {
                    for soft in [false, true] {
                        let g = &mut self.scratch;
                        node.body.load(g, now, soft);
                        let via = Link {
                            parent: node.link,
                            at: end,
                            action: Action::Wait { soft },
                        };
                        if g.advance_motion(end) {
                            while g.internal_fall(1.0) {}
                            let (p, s) = (g.game.active(), g.spin);
                            let link = self.links.len();
                            self.links.push(via);
                            self.record(p, s, node.body.held, link, false);
                        } else {
                            let body = Body::read(g, node.body.held);
                            self.layers
                                .entry(end)
                                .or_default()
                                .insert(body, via, &mut self.links);
                        }
                    }
                }
            }
        }
    }

    fn until(&mut self, root: Node, end: Time, slice: &reverse::Slice, sample: bool) {
        let start = self.initial.now;
        let last = ((end - start).ticks() / 5) as usize;
        let mut layers = Vec::with_capacity(last + 1);
        let mut gravity = self.initial.gravity;
        for i in 0..=last {
            let t = Time::from_ticks(start.ticks() + 5 * i as u64);
            if i != 0 && t.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut gravity, t.logic_frame_floor());
            }
            layers.push((
                t,
                gravity,
                Layer {
                    sample,
                    ..Layer::default()
                },
            ));
        }
        layers[0].2.queue.push(root);
        layers[0].2.seen.insert(root.body);
        let mut terminal = HashSet::new();
        let mut cursor = 0;
        loop {
            let (now, gravity, layer) = &mut layers[cursor];
            let Some(node) = layer.queue.pop() else {
                if cursor == 0 {
                    break;
                }
                cursor -= 1;
                continue;
            };
            let now = *now;
            self.scratch.gravity = *gravity;
            if now == end {
                self.drop(now, node);
                if self.complete(now) {
                    return;
                }
            }
            let here = cursor;
            let mut push = |body: Body, action| {
                if !slice.allows(body, last - here) {
                    return;
                }
                if here == last && !terminal.insert(body.projection()) {
                    return;
                }
                layer.insert(
                    body,
                    Link {
                        at: now,
                        parent: node.link,
                        action,
                    },
                    &mut self.links,
                );
            };
            immediate(&mut self.scratch, now, node.body, self.swap, &mut push);
            if sample && here != last && node.body.turns < 63 {
                charge(&mut self.scratch, now, node.body, &mut push);
            }
            for t in cuts(now, end) {
                let next = ((t - start).ticks() / 5) as usize;
                for soft in [false, true] {
                    let g = &mut self.scratch;
                    node.body.load(g, now, soft);
                    let via = Link {
                        parent: node.link,
                        at: t,
                        action: Action::Wait { soft },
                    };
                    if g.advance_motion(t) {
                        while g.internal_fall(1.0) {}
                        let p = g.game.active();
                        let s = g.spin;
                        let key = (node.body.held, output_key(&p, s));
                        if self.possible.contains(&key) && !self.locks.contains_key(&key) {
                            self.links.push(via);
                            self.record(p, s, node.body.held, self.links.len() - 1, false);
                            if self.complete(end) {
                                return;
                            }
                        }
                    } else {
                        let b = Body::read(g, node.body.held);
                        if !slice.allows(b, last - next) {
                            continue;
                        }
                        if next == last && (b.safe != 0 || !terminal.insert(b.projection())) {
                            continue;
                        }
                        layers[next].2.insert(b, via, &mut self.links);
                        cursor = next;
                    }
                }
            }
        }
    }

    fn drop(&mut self, now: Time, node: Node) {
        let g = &mut self.scratch;
        node.body.load(g, now, false);
        while g.internal_fall(1.0) {}
        let pose = g.game.active();
        self.record(pose, node.body.spin, node.body.held, node.link, true);
    }

    // For a hard drop at the current cut, counters are unobservable. Only
    // this terminal projection merges different physical approaches.
    fn instant(&mut self, now: Time, seeds: &[Node]) {
        let mut seen = HashSet::new();
        let mut queue = Vec::new();
        for &node in seeds {
            let b = node.body;
            if b.safe == 0 && seen.insert(b.projection()) {
                queue.push(node);
            }
        }
        let mark = self.links.len();
        let mut i = 0;
        while i < queue.len() {
            let node = queue[i];
            i += 1;
            self.drop(now, node);
            immediate(
                &mut self.scratch,
                now,
                node.body,
                self.swap,
                |body, action| {
                    if seen.insert(body.projection()) {
                        queue.push(Node {
                            body,
                            link: self.links.len(),
                        });
                        self.links.push(Link {
                            parent: node.link,
                            at: now,
                            action,
                        });
                    }
                },
            );
        }
        self.links.truncate(mark);
    }
}

// One in-place pair demonstrates every even charge at this site. Its
// first two rotations already account for Spin and the lock delay.
fn charge(g: &mut RealtimeGame, now: Time, b: Body, mut emit: impl FnMut(Body, Action)) {
    use InputKey::*;
    for (delta, pair) in [
        (2, [Rotate180, Rotate180]),
        (1, [RotateCw, RotateCcw]),
        (3, [RotateCcw, RotateCw]),
    ] {
        let rot = (b.pose.rot + delta) % 4;
        if g.game
            .board()
            .collides_active(&PieceState { rot, ..b.pose })
        {
            continue;
        }
        b.load(g, now, false);
        g.rotate_to(rot);
        g.rotate_to(b.pose.rot);
        let after = Body::read(g, b.held);
        for n in [16u8, 32, 48, 64] {
            let mut next = after;
            next.turns = (b.turns + n).min(63);
            next.total = (b.total + n).min(31);
            next.resets = super::MAX_LOCK_RESETS;
            emit(next, Action::Charge(pair, n));
        }
        break;
    }
}

fn immediate(
    g: &mut RealtimeGame,
    now: Time,
    b: Body,
    swap: Option<PieceState>,
    mut emit: impl FnMut(Body, Action),
) {
    use InputKey::*;
    for (delta, key) in [(1, RotateCw), (3, RotateCcw), (2, Rotate180)] {
        b.load(g, now, false);
        if g.rotate_to((b.pose.rot + delta) % 4) {
            emit(Body::read(g, b.held), Action::Tap(key));
        }
    }
    for soft in [false, true] {
        b.load(g, now, soft);
        if soft && (!g.is_20g() || g.gravity >= 20.) {
            break;
        }
        let action = if soft { Action::Slam } else { Action::Tap };
        for (dir, key) in [
            (HorizontalDirection::Left, MoveLeft),
            (HorizontalDirection::Right, MoveRight),
        ] {
            b.load(g, now, soft);
            if g.shift_once(dir) {
                emit(Body::read(g, b.held), action(key));
            }
        }
        if !b.held
            && let Some(pose) = swap
        {
            b.load(g, now, soft);
            g.game.active = pose;
            g.spin = Spin::None;
            g.reset_piece_timing();
            emit(Body::read(g, true), action(Hold));
        }
    }
}
