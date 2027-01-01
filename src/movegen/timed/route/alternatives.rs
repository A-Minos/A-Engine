//! Revisit competing entries that the optimistic phase search merged. Only
//! expand poses on their earliest layer and retain representatives of each
//! charge regime. A miss is inconclusive; successful tapes still go through
//! the runtime's first-lock verification.
use super::*;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
enum Action {
    Start,
    Tap(InputKey),
    Slam(InputKey),
    Pump([InputKey; 2], u8),
    Fall,
    Soft,
}

#[derive(Clone, Copy)]
struct Entry {
    pose: PieceState,
    fall: FallState,
    parent: usize,
    action: Action,
    beat: u16,
}

// The actual counters live on Entry. These flags separate the thresholds
// at which kicks preserve phase, gravity accelerates, or contact locks.
#[derive(Hash, Eq, PartialEq)]
struct Label {
    pose: PieceState,
    raw_y: u64,
    kick_immune: bool,
    boosted: bool,
    saturated: bool,
    capped: bool,
}

fn index(p: PieceState) -> usize {
    node_index(p.rot, p.x, p.y, Spin::None) / VERDICT_N
}

pub(in crate::movegen::timed) struct Alternatives {
    map: CollisionMap,
    earliest: Vec<u16>,
    nodes: Vec<Entry>,
    next: Vec<Entry>,
    projected: NodeSet,
    goals: HashMap<OutputKey, usize>,
    clock: Clock,
    beat: u16,
    last: u16,
}

impl Alternatives {
    pub(in crate::movegen::timed) fn new(menu: &MenuSearch, input: &Input) -> Self {
        let mut earliest = vec![u16::MAX; NODE_COUNT / VERDICT_N];
        for node in &menu.nodes {
            let at = &mut earliest[index(node.pose)];
            *at = (*at).min(node.beat);
        }
        let pose = input.spawn;
        let map = CollisionMap::new(&input.board, pose.piece);
        let root = Entry {
            pose,
            fall: input.start_fall(),
            parent: 0,
            action: Action::Start,
            beat: 0,
        };
        let mut next = vec![root];
        let mut nodes = Vec::new();
        if input.hold {
            nodes.push(root);
            next[0].action = Action::Tap(Hold);
            if input.may20g || input.clock.gravity >= 20.0 {
                let mut slam = root;
                slam.pose.y = map.drop_y(&pose);
                slam.fall
                    .descend(pose.piece, f64::from(pose.y - slam.pose.y));
                slam.action = Action::Slam(Hold);
                next.push(slam);
            }
        }
        Self {
            map,
            earliest,
            nodes,
            next,
            projected: NodeSet::new(),
            goals: HashMap::new(),
            clock: input.clock,
            beat: 0,
            last: menu.goals.iter().map(|g| g.beat).max().unwrap(),
        }
    }

    pub(in crate::movegen::timed) fn route(
        &mut self,
        input: &Input,
        goal: &Landing,
    ) -> Option<Keys> {
        while self.beat <= goal.beat && !self.next.is_empty() {
            self.expand(input);
        }
        let mut i = *self.goals.get(&goal.key)?;
        if self.nodes[i].beat != goal.beat {
            return None;
        }
        let mut keys = vec![(goal.beat, Tap(HardDrop))];
        loop {
            let node = self.nodes[i];
            i = node.parent;
            let t = node.beat;
            match node.action {
                Action::Start => break,
                Action::Tap(k) => keys.push((t, Tap(k))),
                Action::Slam(k) => keys.extend([(t, SoftUp), (t, Tap(k)), (t, SoftDown)]),
                Action::Pump(pair, count) => keys.extend(
                    pair.into_iter()
                        .rev()
                        .cycle()
                        .take(count.into())
                        .map(|k| (t, Tap(k))),
                ),
                Action::Soft => keys.extend([(t, SoftUp), (t - 1, SoftDown)]),
                Action::Fall => {
                    // Make a cut explicit if no other event lands on this beat.
                    if keys.last().unwrap().0 != t {
                        keys.extend([(t, SoftUp), (t, SoftDown)]);
                    }
                }
            }
        }
        keys.reverse();
        Some(keys)
    }

    fn expand(&mut self, input: &Input) {
        let beat = self.beat;
        // After the last timed transition, a hard drop only observes the
        // pose and the final spin. No need to charge or branch on phase.
        let terminal = beat == self.last;
        let map = &self.map;
        let rest = |p: PieceState| PieceState {
            y: map.drop_y(&p),
            ..p
        };
        let mut seen = HashSet::new();
        let mut poses = NodeSet::new();
        let mut insert = |nodes: &mut Vec<Entry>, node: Entry, spin: Spin| {
            let p = node.pose;
            if self.earliest[index(p)] != beat {
                return;
            }
            let f = node.fall;
            let fresh = if terminal {
                poses.insert(index(p))
            } else {
                seen.insert(Label {
                    pose: p,
                    raw_y: f.raw_y.to_bits(),
                    kick_immune: f.total > 30,
                    boosted: f.turns > 30,
                    saturated: f.turns == 63,
                    capped: f.resets >= crate::realtime::MAX_LOCK_RESETS,
                })
            };
            // Spin affects the terminal hard drop but is cleared or replaced
            // on the next successful move. Don't lose a distinct last edge.
            let landing = rest(p);
            let new_goal =
                self.projected
                    .insert(node_index(landing.rot, landing.x, landing.y, spin));
            if new_goal {
                self.goals
                    .entry(output_key(&landing, spin))
                    .or_insert(nodes.len());
            }
            if fresh || new_goal {
                nodes.push(node);
            }
        };
        let mut head = self.nodes.len();
        for start in self.next.drain(..) {
            insert(&mut self.nodes, start, Spin::None);
        }
        let sub = self.clock.now.ticks() % 50;
        let frames = (sub + 5) as f64 / 50.0 - sub as f64 / 50.0;
        while head < self.nodes.len() {
            let parent = head;
            let Entry { pose: p, fall, .. } = self.nodes[head];
            head += 1;
            let mut emit = |pose, fall, action, spin| {
                insert(
                    &mut self.nodes,
                    Entry {
                        pose,
                        fall,
                        action,
                        beat,
                        parent,
                    },
                    spin,
                )
            };
            for (dx, key) in [(-1, MoveLeft), (1, MoveRight)] {
                let side = p.offset(dx, 0);
                if map.collides(&side) {
                    continue;
                }
                let mut shifted = fall;
                shifted.resets = (shifted.resets + 1).min(31);
                let bottom = rest(side);
                if self.clock.gravity < 20.0 || bottom == side {
                    emit(side, shifted, Action::Tap(key), Spin::None);
                }
                if bottom != side && (input.may20g || self.clock.gravity >= 20.0) {
                    shifted.descend(p.piece, f64::from(side.y - bottom.y));
                    emit(bottom, shifted, Action::Slam(key), Spin::None);
                }
            }
            for to in rotation_targets(p.rot) {
                let Some((turned, test)) = map.rotate(p, to) else {
                    continue;
                };
                let mut next = fall;
                next.turn(p, turned);
                let key = rotation_key(p.rot, to);
                let spin = rotation_verdict(&input.board, &turned, test);
                emit(turned, next, Action::Tap(key), spin);
                // A reversible kick pair can build charge in a shaft where
                // every in-place turn collides. The first pair determines
                // whether the fraction resets; subsequent pairs repeat it.
                if terminal || fall.turns == 63 {
                    continue;
                }
                let Some((back, back_test)) = map.rotate(turned, p.rot) else {
                    continue;
                };
                if back != p {
                    continue;
                }
                next.turn(turned, p);
                let pair = [key, rotation_key(to, p.rot)];
                let spin = rotation_verdict(&input.board, &p, back_test);
                for count in [32, 64] {
                    let mut charged = next;
                    charged.rotate(count - 2);
                    emit(p, charged, Action::Pump(pair, count), spin);
                }
            }
            if terminal {
                continue;
            }
            let bottom = rest(p);
            if bottom == p {
                continue;
            }
            let gap = f64::from(p.y - bottom.y);
            let distance = self.clock.gravity * frames
                + 0.5 * frames * f64::from(fall.turns.saturating_sub(30));
            for (amount, action) in [(distance, Action::Fall), (gap, Action::Soft)] {
                if (amount > gap || matches!(action, Action::Soft))
                    && bottom.y >= fall.low
                    && fall.resets >= crate::realtime::MAX_LOCK_RESETS
                {
                    continue;
                }
                let mut next = fall;
                let y = next.descend(p.piece, amount.min(gap));
                let pose = PieceState { y, ..p };
                if self.earliest[index(pose)] == beat + 1 {
                    self.next.push(Entry {
                        pose,
                        fall: next,
                        parent,
                        action,
                        beat: beat + 1,
                    });
                }
            }
        }
        self.clock.advance(1);
        self.beat += 1;
    }
}
