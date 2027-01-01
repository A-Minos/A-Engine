use super::*;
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

impl MenuSearch {
    // The first geometric predecessor may require a rotation in a narrow
    // shaft. Try other final edges from this same layer before giving up.
    pub(super) fn route(&self, input: &Input, goal: &Landing) -> Option<Keys> {
        let board = &input.board;
        let trace = |mut i: usize, last: Option<PieceState>| {
            let mut steps = Vec::new();
            if let Some(pose) = last {
                steps.push((pose, goal.beat));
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
                steps.push((node.pose, node.beat));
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
        None
    }
}

struct Cycle {
    at: usize,
    pair: [InputKey; 2],
    phase: f64,
    total: u32,
}

fn compile(
    input: &Input,
    goal: &Landing,
    root: Node,
    steps: &[(PieceState, u16)],
    mut prime: bool,
) -> Option<Keys> {
    let board = &input.board;
    let mut pose = root.pose;
    let mut keys = Vec::with_capacity(steps.len() + 4);
    if input.hold {
        if matches!(root.parent, Parent::HoldSlam) {
            keys.extend([(0, SoftDown), (0, Tap(Hold)), (0, SoftUp)]);
        } else {
            keys.push((0, Tap(Hold)));
        }
    }
    let mut t = 0;
    let mut frac = input.phase;
    let mut total = 0u32;
    let mut turns = 0u8;
    let mut low = pose.y;
    let mut cycles = Vec::new();
    let mut iter = steps.iter().rev().copied().peekable();
    while let Some((mut next, mut end)) = iter.next() {
        // Intermediate heights in a straight descent are free to change.
        // Rebuild charge at frame boundaries, not after each crossed row.
        if end > t {
            while let Some(&(after, beat)) = iter.peek() {
                if beat == end {
                    break;
                }
                next = after;
                end = beat;
                iter.next();
            }
        }
        loop {
            if goal.beat > t
                && let Some((_, pair)) = [
                    (2, [Rotate180, Rotate180]),
                    (1, [RotateCw, RotateCcw]),
                    (3, [RotateCcw, RotateCw]),
                ]
                .into_iter()
                .find(|(d, _)| {
                    !board.collides_active(&PieceState {
                        rot: (pose.rot + d) % 4,
                        ..pose
                    })
                })
            {
                // After 30 rotations kicks stop resetting the fractional height.
                // This counter survives a new low, unlike the speed boost.
                if prime {
                    keys.extend(pair.into_iter().cycle().take(32).map(|key| (t, Tap(key))));
                    turns = (turns + 32).min(63);
                    total += 32;
                    prime = false;
                }
                cycles.push(Cycle {
                    at: keys.len(),
                    pair,
                    phase: frac,
                    total,
                });
            }
            if pose.rot != next.rot {
                let key = match (next.rot + 4 - pose.rot) % 4 {
                    1 => RotateCw,
                    2 => Rotate180,
                    _ => RotateCcw,
                };
                keys.push((t, Tap(key)));
                if total <= 30 && (pose.x, pose.y) != (next.x, next.y) {
                    frac = 0.1;
                }
                total += 1;
                turns = (turns + 1).min(63);
                pose = next;
                break;
            }
            let old_y = pose.y;
            let waiting = end > t;
            if pose.x != next.x {
                let key = if pose.x < next.x { MoveRight } else { MoveLeft };
                if pose.y != next.y {
                    keys.extend([(t, SoftDown), (t, Tap(key)), (t, SoftUp)]);
                } else {
                    keys.push((t, Tap(key)));
                }
                pose = next;
            } else if board.collides_active(&next.offset(0, -1)) {
                keys.extend([(t, SoftDown), (end, SoftUp)]);
                t = end;
                pose = next;
            } else {
                let dt = (end - t).min(10 - (input.subframe + t) % 10);
                let remaining = pose.y - next.y;
                let last = t + dt == goal.beat;
                // Preserve vertical progress on intermediate cuts; on the last
                // cut take the fewest turns that still cross the target row.
                let (reps, cycle, rows, phase) = (0..=64u8).step_by(2).find_map(|n| {
                    let reps = if last { n } else { 64 - n };
                    let charge = (turns + reps).min(63);
                    let distance = (input.gravity + f64::from(charge.saturating_sub(30)) * 0.5)
                        * f64::from(dt)
                        / 10.0;
                    let try_phase = |cycle: Option<&Cycle>| {
                        let start = match cycle {
                            Some(c) if c.total + u32::from(reps) > 30 => c.phase,
                            _ => frac,
                        };
                        let pos = ((start + distance) * 1e6).round() / 1e6;
                        let rows = pos.floor() as i8;
                        (rows > 0
                            && if t + dt == end {
                                rows == remaining
                            } else {
                                rows < remaining
                            })
                        .then_some((rows, pos.fract().max(0.000001)))
                    };
                    if reps == 0 {
                        return try_phase(None).map(|(r, p)| (0, None, r, p));
                    }
                    cycles
                        .iter()
                        .rev()
                        .find_map(|c| try_phase(Some(c)).map(|(r, p)| (reps, Some(c), r, p)))
                })?;
                if let Some(c) = cycle {
                    // A narrow shaft may require pumping before the last
                    // horizontal move. Both rotations must work without kicks.
                    keys.splice(
                        c.at..c.at,
                        c.pair
                            .into_iter()
                            .cycle()
                            .take(reps.into())
                            .map(|key| (t, Tap(key))),
                    );
                }
                turns = (turns + reps).min(63);
                total += u32::from(reps);
                frac = phase;
                pose.y -= rows;
                t += dt;
            }
            let new_low = pose.y != old_y && pose.y < low;
            if new_low {
                low = pose.y;
                turns = 0;
            }
            if waiting || new_low {
                cycles.clear();
            }
            if t == end {
                break;
            }
        }
    }
    assert_eq!(t, goal.beat);
    keys.push((t, Tap(HardDrop)));
    Some(keys)
}
