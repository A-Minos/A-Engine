//! Work backwards from a buried lock to an open column. After the last
//! tap is fixed, its incoming Spin is irrelevant. All legal orientations at
//! one origin are connected by in-place turns, so queue the origin once.
use super::{
    InputEvent, InputKey, KeyEdge, OpenBranch, PieceState, Spin, Time, rotation_key, shift_taps,
    tap,
};
use crate::{Piece, movegen::timed::charge_pair, movement::turn_spin};
use smallvec::SmallVec;

pub(super) struct Entry {
    pub from: PieceState,
    via: PieceState,
    pub end: PieceState,
}

impl Entry {
    pub fn emit(&self, inputs: &mut Vec<InputEvent>, at: Time) {
        for (from, to) in [(self.from, self.via), (self.via, self.end)] {
            if from.rot == to.rot {
                shift_taps(inputs, at, to.x - from.x);
            } else {
                inputs.extend_from_slice(&tap(at, rotation_key(from.rot, to.rot)));
            }
        }
    }
}

impl OpenBranch<'_> {
    // Plain locks admit a final tap anywhere on the ray. Spin is set on
    // support. A launch above a gap must reach its exact row instead.
    fn last_taps<R>(
        &self,
        goal: PieceState,
        spin: Spin,
        mut visit: impl FnMut(PieceState, PieceState) -> Option<R>,
    ) -> Option<R> {
        let map = self.map();
        let supported = spin != Spin::None || map.collides(&goal.offset(0, -1));
        let other =
            (supported && matches!(goal.piece, Piece::I | Piece::S | Piece::Z)).then(|| {
                let alt = if goal.rot == 0 {
                    goal.offset(0, 1)
                } else {
                    goal.offset(1, 0)
                };
                PieceState {
                    rot: goal.rot + 2,
                    ..alt
                }
            });
        for end in std::iter::once(goal).chain(other) {
            let high = if spin == Spin::None && supported {
                map.highest_entry(end)
            } else {
                end.y
            };
            for y in (end.y..=high).rev() {
                let p = PieceState { y, ..end };
                if spin == Spin::None {
                    for dx in [-1, 1] {
                        let from = p.offset(dx, 0);
                        if !map.collides(&from)
                            && let Some(hit) = visit(from, end)
                        {
                            return Some(hit);
                        }
                    }
                }
                let verdict = |test| turn_spin(self.board, p, test, |q| map.collides(q));
                if verdict(1) == spin {
                    for d in [3, 1, 2] {
                        let from = PieceState {
                            rot: (p.rot + d) % 4,
                            ..p
                        };
                        if !map.collides(&from)
                            && let Some(hit) = visit(from, end)
                        {
                            return Some(hit);
                        }
                    }
                }
                for (from, test) in map.kick_sources(p) {
                    if verdict(test) == spin
                        && let Some(hit) = visit(from, end)
                    {
                        return Some(hit);
                    }
                }
            }
        }
        None
    }

    // At an eligible height, the entire column up to spawn must fit.
    // An instant drop can only join the path on support.
    fn direct(&self, p: PieceState, airborne: bool) -> bool {
        self.map().highest_entry(p) >= self.spawn.y
            && (airborne || self.map().collides(&p.offset(0, -1)))
    }

    // Try a single slide or turn before allocating a longer suffix.
    pub(super) fn last_entry(
        &self,
        goal: PieceState,
        spin: Spin,
        lowest: Option<i8>,
    ) -> Option<Entry> {
        if self.vertical_minis {
            // The corner masks already checked the horizontal kick and
            // the direct column it leaves.
            let from = PieceState {
                rot: 0,
                x: if goal.rot == 1 {
                    goal.x + 1
                } else {
                    goal.x - 1
                },
                ..goal
            };
            return Some(Entry {
                from,
                via: from,
                end: goal,
            });
        }
        self.last_taps(goal, spin, |via, end| {
            if via.y > self.spawn.y || lowest.is_some_and(|lo| via.y < lo) {
                return None;
            }
            let entry = |from| Entry { from, via, end };
            for d in [0, 1, 3, 2] {
                let start = PieceState {
                    rot: (via.rot + d) % 4,
                    ..via
                };
                if self.direct(start, lowest.is_some()) {
                    return Some(entry(start));
                }
            }
            // On an instant opening soft drop has already been released.
            // For a later cut keep slides on support even at natural 20G.
            for dx in [-1, 1] {
                let mut p = via;
                while self.instant || self.map().collides(&p.offset(0, -1)) {
                    p = p.offset(dx, 0);
                    if self.map().collides(&p) {
                        break;
                    }
                    if self.direct(p, lowest.is_some()) {
                        return Some(entry(p));
                    }
                }
            }
            None
        })
    }
}

#[derive(Clone, Copy)]
struct Step {
    from: PieceState,
    to: PieceState,
    next: u16,
}

const LOCK: u16 = u16::MAX;

pub(super) struct Exits<'a> {
    branch: &'a OpenBranch<'a>,
    pub seen: [u64; 12],
    steps: SmallVec<[Step; 8]>,
}

#[derive(Clone, Copy)]
pub(super) struct Path {
    index: usize,
    rot: u8,
}

pub(super) enum Access {
    Via(Path),
    NeedsFall,
    Unresolved,
}

impl<'a> Exits<'a> {
    pub fn new(branch: &'a OpenBranch<'a>, goal: PieceState, spin: Spin) -> Self {
        let mut exits = Self {
            branch,
            seen: [0; 12],
            steps: SmallVec::new(),
        };
        branch.last_taps(goal, spin, |from, to| {
            exits.add(from, to, LOCK);
            None::<()>
        });
        exits
    }

    fn add(&mut self, from: PieceState, to: PieceState, next: u16) {
        let column = &mut self.seen[(from.x + 2) as usize];
        let bit = 1u64 << (from.y + 2);
        if *column & bit == 0 {
            *column |= bit;
            self.steps.push(Step { from, to, next });
        }
    }

    fn expand(&mut self, to: PieceState, next: u16) {
        let map = self.branch.map();
        let high = if self.branch.instant && map.collides(&to.offset(0, -1)) {
            // A slam from above spawn also crosses the open spawn row.
            map.highest_entry(to).min(self.branch.spawn.y)
        } else {
            to.y
        };
        for dx in [-1, 1] {
            for y in to.y..=high {
                let from = PieceState {
                    y,
                    ..to.offset(dx, 0)
                };
                if !map.collides(&from) {
                    self.add(from, to, next);
                }
            }
        }
        for (from, _) in map.kick_sources(to) {
            self.add(from, to, next);
        }
    }

    fn expand_origin(&mut self, i: usize) {
        let p = self.steps[i].from;
        for rot in 0..4 {
            let to = PieceState { rot, ..p };
            if !self.branch.map().collides(&to) {
                self.expand(to, i as u16);
            }
        }
    }

    // For a different goal only the last tap changes. If all its
    // predecessors belong to this same closed set, the delay proof
    // still applies. Stop as soon as the verified flight joins it.
    pub fn rejoin(&mut self, closed: &[u64; 12], entry: PieceState) -> Option<Path> {
        if self.seen.iter().zip(closed).any(|(a, b)| a & !b != 0) {
            return None;
        }
        self.connect(entry)
    }

    pub fn connect(&mut self, entry: PieceState) -> Option<Path> {
        let x = (entry.x + 2) as usize;
        let bit = 1u64 << (entry.y + 2);
        let mut i = 0;
        while i < self.steps.len() && self.seen[x] & bit == 0 {
            self.expand_origin(i);
            i += 1;
        }
        self.at(entry)
    }

    pub fn find(
        &mut self,
        lowest: Option<i8>,
        mut arrive: impl FnMut(PieceState) -> bool,
    ) -> Access {
        let mut i = 0;
        let mut checked = 0;
        let mut reached_ray = false;
        while i < self.steps.len() {
            // Try each newly discovered entrance before expanding
            // unrelated origins still waiting in the queue.
            for index in checked..self.steps.len() {
                let p = self.steps[index].from;
                if p.y >= self.branch.spawn.y {
                    return Access::Unresolved;
                }
                if lowest.is_some_and(|lo| p.y < lo) {
                    continue;
                }
                for d in 0..4 {
                    let rot = (p.rot + d) % 4;
                    let from = PieceState { rot, ..p };
                    if self.branch.direct(from, lowest.is_some()) {
                        reached_ray = true;
                        if arrive(from) {
                            return Access::Via(Path { index, rot });
                        }
                    }
                }
            }
            checked = self.steps.len();
            self.expand_origin(i);
            i += 1;
        }
        // A missing flight is not a lower bound. On an instant opening
        // the entire reverse closure must miss both spawn and every slam.
        if self.branch.instant && !reached_ray {
            Access::NeedsFall
        } else {
            Access::Unresolved
        }
    }

    // After find has exhausted the same-cut predecessors, even an
    // entrance on a buried ray must reach one of these origins.
    pub fn below(&self, low: i8) -> bool {
        self.steps.iter().all(|step| step.from.y < low)
    }

    pub fn at(&self, p: PieceState) -> Option<Path> {
        let index = self
            .steps
            .iter()
            .position(|s| s.from.x == p.x && s.from.y == p.y)?;
        Some(Path { index, rot: p.rot })
    }

    // Work back one fall. The terminal of each new route is the pose
    // just above the exit, before the clock advances.
    pub fn before_fall(&self, support: i8, air: i8) -> Self {
        let mut prior = Self {
            branch: self.branch,
            seen: self.seen,
            steps: SmallVec::new(),
        };
        let map = self.branch.map();
        for s in &self.steps {
            for rot in 0..4 {
                let p = PieceState { rot, ..s.from };
                if map.collides(&p) {
                    continue;
                }
                let rise = if map.collides(&p.offset(0, -1)) {
                    support
                } else {
                    air
                };
                let high = map.highest_entry(p).min(p.y + rise);
                for y in p.y + 1..=high {
                    let above = PieceState { y, ..p };
                    prior.add(above, above, LOCK);
                }
            }
        }
        prior
    }

    // In 0.1 frame at <= 3G even 63 turns travel < 1.96 cells. SDF ∞
    // reaches support, so include the whole ray there. The original
    // closure covers zero motion. Only a second full miss proves delay.
    pub fn needs_two(&self) -> bool {
        let mut prior = self.before_fall(40, 2);
        matches!(prior.find(None, |_| true), Access::NeedsFall)
    }

    // Charge on a ledge, leave it, then fall into the suffix. A full
    // charge or the first accelerating pair may reach a different row.
    pub fn launch(
        &self,
        gravity: f64,
        second: bool,
        mut try_path: impl FnMut(&Entry, [InputKey; 2], usize, Path) -> bool,
    ) -> bool {
        // The two-cut exclusion has already ruled out every launch
        // within two rows. Longer flights can start at spawn itself.
        let (start, span) = if second {
            (3, 4)
        } else {
            (1, (1.65 + gravity / 10.).ceil() as i8)
        };
        let b = self.branch;
        for (index, s) in self.steps.iter().enumerate() {
            for d in 0..4 {
                let rot = (s.from.rot + d) % 4;
                let p = PieceState { rot, ..s.from };
                if b.map().collides(&p) {
                    continue;
                }
                let height = b.map().highest_entry(p).min(b.spawn.y);
                for dy in start..=span.min(height - p.y) {
                    let above = p.offset(0, dy);
                    let entry = if second && above.y == b.spawn.y {
                        Some(Entry {
                            from: above,
                            via: above,
                            end: above,
                        })
                    } else {
                        b.last_entry(above, Spin::None, None)
                    };
                    if let Some(entry) = entry
                        && let Some((_, pair)) =
                            charge_pair(|p| b.map().collides(p), entry.from, true)
                    {
                        let counts = if dy == 1 { [16, 32] } else { [32, 16] };
                        for count in counts {
                            if try_path(&entry, pair, count, Path { index, rot }) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    pub fn emit(&self, mut path: Path, inputs: &mut Vec<InputEvent>, at: Time) -> PieceState {
        loop {
            let Step { from, to, next } = self.steps[path.index];
            let slam = next != LOCK && from.rot == to.rot && from.y != to.y;
            let soft = |edge| InputEvent {
                at,
                key: InputKey::SoftDrop,
                edge,
            };
            if slam {
                inputs.push(soft(KeyEdge::Down));
            }
            Entry {
                from: PieceState {
                    rot: path.rot,
                    ..from
                },
                via: from,
                end: to,
            }
            .emit(inputs, at);
            if slam {
                inputs.push(soft(KeyEdge::Up));
            }
            if next == LOCK {
                return to;
            }
            path = Path {
                index: usize::from(next),
                rot: to.rot,
            };
        }
    }
}
