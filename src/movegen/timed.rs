//! Lower bounds and candidate paths. One beat = 0.1 frame. SDF ∞,
//! safelock off, Tetra League gravity.
//! The relaxation grants maximum rotation boost even when no key sequence
//! can build it. A positive lower bound still needs an executable witness.
use crate::realtime::InputEvent;
use crate::{Duration, Time, rules};

use super::*;
#[cfg(test)]
use serde::Serialize;
#[cfg(test)]
use {
    crate::rules::{Spawn, resolve_spawn},
    serde::Deserialize,
    std::{
        hint::black_box,
        io::{BufRead, BufReader, BufWriter, Write},
        time::Instant,
    },
};

// Use the same millionths of a row as the client's height accumulator.
pub(crate) const ROW: u32 = 1_000_000;
const KICK_PHASE: u32 = 100_000;
pub(crate) const TURN_STEP: u32 = ROW / 20;
pub(crate) const ROUNDING: f64 = 0.000002;

// Allow for rounding and the integer nudge even at the end of a slam.
// Whole steps preserve an already rounded fraction.
fn max_fall(gravity: f64) -> f64 {
    1.65 + gravity / 10.0 + ROUNDING
}

#[derive(Clone, Copy)]
pub(crate) struct Start {
    pub(super) clock: Clock,
    pub(super) phase: u32,
    kick_resets_phase: bool,
    low: Option<i8>,
    turns: u8,
}

impl Start {
    // A new piece starts .04 rows short of the next boundary, including
    // after Hold or a Clutch displacement by whole rows.
    pub(crate) fn fresh(clock: Clock) -> Self {
        Self {
            clock,
            phase: 960_000,
            kick_resets_phase: true,
            low: None,
            turns: 0,
        }
    }

    pub(crate) fn live(clock: Clock, fall: FallState) -> Self {
        let raw_y = fall.raw_y;
        // The client projects with ceil: an exact integer ends its row.
        // Round progress up so the bound remains optimistic.
        let scale = f64::from(ROW);
        let phase = ROW - (raw_y.ceil() * scale - (raw_y * scale).ceil()) as u32;
        Self {
            clock,
            phase,
            kick_resets_phase: fall.total <= 30,
            low: Some(fall.low),
            turns: fall.turns,
        }
    }

    pub(super) fn branch(self, hold: bool) -> Self {
        if hold { Self::fresh(self.clock) } else { self }
    }

    // First possible crossing and remaining subrow budget. Until a kick
    // can lower the origin, the only other gain is a reset to phase .1.
    // A split every beat grants the finite soft drop minimum each time.
    pub(crate) fn air_entry(self, from: i8, rows: i8, sdf: u8, beats: u16) -> Option<(u16, u32)> {
        let mut flight = self.clock;
        let mut progress = self.phase.max(KICK_PHASE);
        let goal = rows as u32 * ROW;
        let boosted_kick = self.kick_resets_phase && self.turns > 30;
        // With a nonzero residue on the .05 grid no cut can hit an
        // integer. Jump through as many constant-gravity frames as fit.
        if !boosted_kick
            && sdf != 41
            && flight.gravity <= 0.5
            && !progress.is_multiple_of(TURN_STEP)
        {
            let step = (33 + u32::from(sdf)) * TURN_STEP;
            let arrival = (goal - progress) / step + 1;
            if u64::from(arrival) * 5 <= flight.stable_ticks() {
                return (arrival <= u32::from(beats))
                    .then_some((arrival as u16, progress + arrival * step - goal));
            }
        }
        // A restored piece may have boost left while its lifetime count
        // is still low enough to reset phase. Only a descent launched
        // above the first record low can retain that combination.
        let before_record = self.low.map_or(0, |low| {
            (i16::from(from) - i16::from(low) + 1).max(1) as u32 * ROW
        });
        let mut uncut = 0;
        for beat in 1..=beats {
            // Below .5G both finite soft drop and the largest boost are
            // exact multiples of .05 at a replay cut. The rounded maximum
            // can only gain a millionth at an integer, not at every cut.
            let grid = sdf != 41 && flight.gravity <= 0.5;
            let step = if grid {
                (33 + u32::from(sdf)) * TURN_STEP
            } else {
                flight.fall_bound(sdf)
            };
            let advance = |y: u32| y + u32::from(grid && y.is_multiple_of(ROW));
            if boosted_kick {
                // Inside one unbroken segment the rotation rate persists,
                // but the soft-drop minimum is granted only once.
                let launch = advance(progress.min(before_record) + step);
                uncut = if beat == 1 || flight.now.ticks().is_multiple_of(50) {
                    launch
                } else {
                    let extra = if grid {
                        33 * TURN_STEP + (flight.gravity * f64::from(sdf) * 100_000.).ceil() as u32
                    } else {
                        step
                    };
                    launch.max(advance(uncut + extra))
                };
                let kick = uncut + KICK_PHASE.saturating_sub(uncut % ROW);
                progress = advance(progress + step).max(kick);
            } else {
                progress = advance(progress + step);
            }
            if progress > goal {
                return Some((beat, progress - goal));
            }
            flight.advance(1);
        }
        None
    }

    // A turn above 30 adds exactly .05 rows per beat. Whole-row slams
    // preserve the residue modulo .05, and a kick can restart it at .1.
    // Only base gravity and rounding move this grid. Bound that drift
    // using the first and last gravity, including any skipped air layers.
    fn phase_limit(self, beats: u16, gravity: f64, sdf: u8) -> u32 {
        if sdf != 41 || !self.clock.now.ticks().is_multiple_of(5) {
            return ROW;
        }
        let residue = (self.phase - 1) % TURN_STEP + 1;
        let base = self.clock.gravity / 10.0;
        let drift = (base - ROUNDING).rem_euclid(0.05) + (gravity / 10.0 - base) + 2.0 * ROUNDING;
        let progress = drift * f64::from(beats) * f64::from(ROW);
        let room = TURN_STEP - residue;
        ROW - room + progress.min(f64::from(room)).ceil() as u32
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Clock {
    pub(crate) now: Time,
    pub(crate) gravity: f64,
}

impl Clock {
    // The board-only opening API promises a bound up to 0.080025G.
    pub(super) const OPENING: Self = Self {
        now: Time::ZERO,
        gravity: 0.080025,
    };

    // Board-only queries use the round clock for a speed bound. Realtime
    // queries start with the actual accumulator, including restored games.
    pub(crate) fn league(now: Time) -> Self {
        let frames = now
            .logic_frame_floor()
            .saturating_sub(rules::GRAVITY_MARGIN);
        Self {
            now,
            gravity: rules::INITIAL_GRAVITY + frames as f64 * rules::GRAVITY_STEP,
        }
    }

    // The fall ending at the next gravity change still uses this rate.
    // Only taps at that boundary see the updated gravity.
    pub(crate) fn stable_ticks(self) -> u64 {
        let t = self.now.ticks();
        ((rules::GRAVITY_MARGIN + 1) * 50)
            .saturating_sub(t)
            .max(50 - t % 50)
    }

    pub(crate) fn advance(&mut self, beats: u16) {
        let end = self.now + Duration::from_subframes(beats.into());
        for frame in self.now.logic_frame_floor() + 1..=end.logic_frame_floor() {
            rules::finish_gravity_frame(&mut self.gravity, frame);
        }
        self.now = end;
    }

    pub(super) fn fall_bound(self, sdf: u8) -> u32 {
        // At the soft minimum, SDF 7 and 27 give exactly two and
        // three rows per fully charged beat. Whole steps preserve an
        // interior phase. Adding drift here would invent an extra row
        // from a phase that the projection already rounded up to ROW.
        if sdf != 41 && self.gravity <= 0.5 {
            let step = (33 + u32::from(sdf)) * TURN_STEP;
            if step.is_multiple_of(ROW) {
                return step;
            }
        }
        // No legal flight spans more than the whole playfield.
        (envelope::max_distance(self.gravity, sdf).min(40.0) * f64::from(ROW)).ceil() as u32
    }
}

mod envelope;
mod route;
pub(crate) use envelope::{Envelope, OpenBand};
pub(crate) use route::{charge_pair, charge_site, rotation_key};

#[derive(Clone, Copy)]
enum Parent {
    Spawn,
    HoldSlam,
    Air,
    From(usize),
}

#[derive(Clone, Copy)]
struct Node {
    pose: PieceState,
    spin: Spin,
    phase: u32,
    parent: Parent,
    beat: u16,
}

struct Landing {
    key: OutputKey,
    rest: PieceState,
    beat: u16,
    node: usize,
}

struct MenuSearch {
    goals: Vec<Landing>,
    nodes: Vec<Node>,
    map: CollisionMap,
}

// Only legal poses reach the queue. A 4×4 origin can extend three cells
// left or below the board. Keep the per-search phase table within 27 KiB.
pub(crate) const POSE_SLOTS: usize = 4 * 13 * 43;
pub(crate) const PHASE_SLOTS: usize = POSE_SLOTS * VERDICT_N;

pub(crate) fn pose_index(pose: PieceState) -> usize {
    let x = (pose.x + 3) as usize;
    let y = (pose.y + 3) as usize;
    (pose.rot as usize * 13 + x) * 43 + y
}

pub(crate) fn phase_index(pose: PieceState, spin: Spin) -> usize {
    pose_index(pose) * VERDICT_N + spin as usize
}

// Keep both optimistic extremes: a faster approach can be worse if it
// forces an early lock. Below the historical low grant a free reset.
struct Layer<const CHECK_LOCK: bool, const N: usize> {
    // Zero is unseen. A closed label stores MAX - beat, above any phase.
    best: [u32; N],
    // Before the first fall count lock resets. After it count the fewest
    // new rotations still carried into a possible second landing.
    cheapest: [u8; N],
    low: i8,
    queue: Vec<Node>,
    beat: u16,
}

// Keep the three in-place turn probes adjacent to the source label.
fn label<const N: usize>(pose: PieceState, spin: Spin) -> usize {
    let cell = (pose.y + 3) as usize * 13 + (pose.x + 3) as usize;
    let slot = cell * 4 + pose.rot as usize;
    if N == POSE_SLOTS {
        slot
    } else {
        slot * VERDICT_N + spin as usize
    }
}

impl<const CHECK_LOCK: bool, const N: usize> Layer<CHECK_LOCK, N> {
    fn cost(&self, pose: PieceState, spin: Spin) -> u8 {
        if CHECK_LOCK {
            self.cheapest[label::<N>(pose, spin)]
        } else {
            0
        }
    }

    fn push(&mut self, pose: PieceState, spin: Spin, phase: u32, parent: Parent, cost: u8) {
        let index = label::<N>(pose, spin);
        let slot = &mut self.best[index];
        let cost = if !CHECK_LOCK || pose.y < self.low || self.beat > 1 {
            0
        } else {
            cost
        };
        if *slot < phase || (CHECK_LOCK && *slot <= ROW && cost < self.cheapest[index]) {
            *slot = (*slot).max(phase);
            if CHECK_LOCK {
                self.cheapest[index] = self.cheapest[index].min(cost);
            }
            self.queue.push(Node {
                pose,
                spin,
                phase,
                parent,
                beat: self.beat,
            });
        }
    }
}

fn search(board: &Board, spawn: PieceState, hold: bool, may20g: bool, start: Start) -> MenuSearch {
    search_layers::<false>(board, spawn, hold, may20g, start.branch(hold), None)
}

fn search_layers<const CHECK_LOCK: bool>(
    board: &Board,
    spawn: PieceState,
    hold: bool,
    may20g: bool,
    start: Start,
    envelope: Option<envelope::Limits>,
) -> MenuSearch {
    let map = CollisionMap::new(board, spawn.piece);
    if envelope.is_none() && map.collides(&spawn) {
        return MenuSearch {
            goals: Vec::new(),
            nodes: Vec::new(),
            map,
        };
    }
    // A non-T turn yields Mini exactly when all four neighbours collide.
    // A shift or descent always leaves a legal neighbour behind. Thus Spin
    // is a function of pose if the branch starts mobile with no saved Spin.
    // A Hold slam either keeps that spawn or comes from the row above.
    if !CHECK_LOCK
        && spawn.piece != Piece::T
        && envelope.is_some_and(|e| e.spin == Spin::None)
        && [(0, -1), (0, 1), (-1, 0), (1, 0)]
            .into_iter()
            .any(|(dx, dy)| !map.collides(&spawn.offset(dx, dy)))
    {
        run_layers::<false, POSE_SLOTS>(board, spawn, hold, may20g, start, envelope, map)
    } else {
        run_layers::<CHECK_LOCK, PHASE_SLOTS>(board, spawn, hold, may20g, start, envelope, map)
    }
}

fn run_layers<const CHECK_LOCK: bool, const N: usize>(
    board: &Board,
    spawn: PieceState,
    hold: bool,
    may20g: bool,
    start: Start,
    envelope: Option<envelope::Limits>,
    map: CollisionMap,
) -> MenuSearch {
    let mut clock = start.clock;
    // A trapped piece must kick before it can fall, shift, or build up
    // enough turns to preserve its starting phase. A direct lock costs zero.
    let start_phase = if start.kick_resets_phase
        && map.collides(&spawn.offset(0, -1))
        && map.collides(&spawn.offset(-1, 0))
        && map.collides(&spawn.offset(1, 0))
        && rotation_targets(spawn.rot)
            .into_iter()
            .all(|rot| map.collides(&PieceState { rot, ..spawn }))
    {
        KICK_PHASE
    } else {
        start.phase
    };
    let land = |s: PieceState| PieceState {
        y: map.drop_y(&s),
        ..s
    };
    let mut layer = Layer::<CHECK_LOCK, N> {
        best: [0; N],
        cheapest: [u8::MAX; N],
        low: start.low.unwrap_or(spawn.y),
        queue: Vec::with_capacity(512),
        beat: 0,
    };
    let mut projected = [[[0u64; MAP_WIDTH]; 4]; VERDICT_N];
    // Offsets to canonical cells; retain the real orientation on the route.
    let projection: [(u8, i8, i8); 4] = match spawn.piece {
        Piece::O => [(0, 0, 0); 4],
        Piece::I | Piece::S | Piece::Z => [(0, 0, 0), (1, 0, 0), (0, 0, -1), (1, -1, 0)],
        _ => [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)],
    };
    let open = envelope.and_then(|e| e.open);
    let extras = open.map(|e| e.count);
    // A restored Spin may give the initial hard drop a verdict that
    // cannot be earned by rotating here. Otherwise the spatial set
    // bounds the number of distinct terminals on every layer.
    let count = extras.or_else(|| {
        envelope
            .filter(|e| e.spin == Spin::None && e.beats != 0)
            .map(|_| {
                if N == POSE_SLOTS {
                    geometry(board, spawn).len()
                } else {
                    landings(board, spawn).len()
                }
            })
    });
    let mut goals = Vec::<Landing>::with_capacity(count.unwrap_or(48));
    let mandatory = envelope.is_some() && clock.gravity >= 20.0;
    if !hold || !mandatory {
        layer.push(
            spawn,
            envelope.map_or(Spin::None, |e| e.spin),
            start_phase,
            Parent::Spawn,
            0,
        );
    }

    // Above the stack all wall-legal poses at a given height communicate
    // by taps through the middle columns. The first layer already includes
    // their hard drops and slams. Jump to the first beat that can reach
    // the stack and seed every row that can be crossed on that beat.
    let sdf = envelope.map_or(41, |e| e.sdf);
    let terrain = board
        .cols
        .iter()
        .fold(board.unknown_garbage_rows, |a, b| a | b);
    let top = open.map_or((64 - terrain.leading_zeros()) as i8, |e| e.top);
    let gap = spawn.y - top;
    // With infinite soft drop each soft segment from open air goes
    // straight to support, already seeded below. The band then covers
    // natural flight. With finite SDF it covers both kinds of flight.
    // A wall kick can improve a low starting phase. A restored piece
    // can even carry boost into that kick. Keep the actual airborne
    // predecessors when a witness may need to schedule the reset.
    let air_kick = start.kick_resets_phase && (start.phase < KICK_PHASE || start.turns > 30);
    // A lowered active piece and its replacement can have very different
    // clearances. A finite flight can skip the sky on either branch.
    let compress = envelope.is_none()
        || if sdf == 41 {
            open.is_some()
        } else {
            !may20g && !air_kick
        };
    let mut entry = if compress && gap >= 3 && spawn.y <= 35 {
        start.air_entry(spawn.y, gap, sdf, envelope.map_or(u16::MAX, |e| e.beats))
    } else {
        None
    };
    // With no initial charge or slam, a flight through this band has
    // to earn its own boost. The first possible kick down is at the stack.
    let air_rows = if entry.is_some() && sdf != 41 && start.turns == 0 {
        gap as u16
    } else {
        0
    };
    let mut head = 0;
    let slam = may20g && sdf == 41 && gap >= 3;
    let fly = !may20g && sdf != 41 && entry.is_some();
    if extras.is_some() && (slam || fly) && spawn == spawn.piece.spawn() {
        // Keep direct alignments for route recovery. Search from support
        // on an instant slam, or from the first air layer on a finite flight.
        let phase = start_phase.max(KICK_PHASE);
        for rot in 0..4 {
            let center = PieceState { rot, ..spawn };
            if rot != 0 {
                layer.push(center, Spin::None, phase, Parent::From(0), 0);
            }
            let middle = layer.queue.len() - 1;
            for dx in [-1, 1] {
                let mut p = center.offset(dx, 0);
                let mut parent = middle;
                while !map.collides(&p) {
                    layer.push(p, Spin::None, phase, Parent::From(parent), 0);
                    parent = layer.queue.len() - 1;
                    p.x += dx;
                }
            }
        }
        head = layer.queue.len();
        for i in 0..head {
            let n = layer.queue[i];
            layer.best[label::<N>(n.pose, Spin::None)] = u32::MAX;
            if slam {
                // Every wall-legal pose has an adjacent launch column.
                let from = if n.pose.x == spawn.x {
                    i + 1
                } else if let Parent::From(parent) = n.parent {
                    parent
                } else {
                    unreachable!()
                };
                layer.push(land(n.pose), Spin::None, phase, Parent::From(from), 0);
            }
        }
    } else if hold && (may20g || clock.gravity >= 20.0) {
        layer.push(land(spawn), Spin::None, start_phase, Parent::HoldSlam, 0);
    }
    // From a mobile start O cannot enter an immobile pose. Its turns
    // change neither geometry nor phase; fall_bound grants full charge.
    let turns = N != POSE_SLOTS || spawn.piece != Piece::O;
    let mut in_place = [0; POSE_SLOTS];
    let mut deferred = Vec::new();
    'layers: while head < layer.queue.len() || entry.is_some() || !deferred.is_empty() {
        if head == layer.queue.len() && deferred.is_empty() {
            let (arrival, _) = entry.unwrap();
            clock.advance(arrival - layer.beat);
            layer.beat = arrival;
        }
        let beat = layer.beat;
        if let Some((arrival, phase)) = entry
            && arrival == beat
        {
            entry = None;
            let phase_limit = start.phase_limit(beat, clock.gravity, sdf);
            // A flight through the sky must enter from above and stay
            // inside the first contiguous run of legal origins.
            let first = 1u64 << (top + NODE_Y_OFF);
            for (rot, columns) in map.legal.iter().enumerate() {
                for (column, &legal) in columns.iter().enumerate() {
                    if legal & (first << 1) == 0 {
                        continue;
                    }
                    let mut pose = PieceState {
                        x: column as i8 - MAP_X_OFF,
                        y: top,
                        rot: rot as u8,
                        ..spawn
                    };
                    let mut bit = first;
                    let mut remaining = phase;
                    while legal & bit != 0 {
                        layer.push(pose, Spin::None, remaining.min(phase_limit), Parent::Air, 0);
                        if remaining <= ROW {
                            break;
                        }
                        remaining -= ROW;
                        pose.y -= 1;
                        bit >>= 1;
                    }
                }
            }
        }
        // A fall stays on the same hard-drop ray. Its lock was already
        // projected at launch unless the snapshot carried a Spin.
        let mut project_from = if beat > 0 && envelope.is_some_and(|e| e.spin == Spin::None) {
            layer.queue.len()
        } else {
            head
        };
        let first = head;
        let fall = clock.fall_bound(sdf);
        // If unboosted fall is at most one row per beat, arriving sooner
        // than that proves the piece has already spent over 30 turns.
        // Its later kicks preserve the phase, even after a new low.
        let boosted = beat > 0 && beat < air_rows && fall <= ROW + 33 * TURN_STEP;
        // Close same-timestamp moves before committing a positive-time edge.
        while head < layer.queue.len() {
            // Project newly discovered poses before expanding another
            // predecessor. The final goal can retire the pending queue.
            for parent in project_from..layer.queue.len() {
                let Node { pose, spin, .. } = layer.queue[parent];
                if extras.is_some() && spin == Spin::None && map.highest_entry(pose) >= spawn.y {
                    continue;
                }
                let rest = land(pose);
                let (rot, dx, dy) = projection[rest.rot as usize];
                let ray =
                    &mut projected[spin as usize][rot as usize][(rest.x + dx + MAP_X_OFF) as usize];
                let bit = 1 << (rest.y + dy + NODE_Y_OFF);
                if *ray & bit == 0 {
                    *ray |= bit;
                    // In the pose-only graph the four cells determine Spin.
                    // The row below a hard drop is already blocked.
                    let spin = if N == POSE_SLOTS {
                        let x = (rest.x + MAP_X_OFF) as usize;
                        let columns = &map.legal[rest.rot as usize];
                        let mobile = columns[x - 1] | columns[x + 1] | (columns[x] >> 1);
                        if mobile & (1 << (rest.y + NODE_Y_OFF)) == 0 {
                            Spin::Mini
                        } else {
                            Spin::None
                        }
                    } else {
                        spin
                    };
                    goals.push(Landing {
                        key: output_key(&rest, spin),
                        rest,
                        beat,
                        node: parent,
                    });
                    if count == Some(goals.len()) {
                        break 'layers;
                    }
                }
            }
            project_from = layer.queue.len();
            let parent = Parent::From(head);
            let Node {
                pose, spin, phase, ..
            } = layer.queue[head];
            let cost = layer.cost(pose, spin);
            head += 1;
            // From a legal pose the map padding covers shifts and every
            // SRS test. Spin probes start from the legal turn destination.
            let bit = 1u64 << (pose.y + NODE_Y_OFF);
            for dx in [-1, 1] {
                let next = pose.offset(dx, 0);
                let legal = map.legal[pose.rot as usize][(next.x + MAP_X_OFF) as usize];
                if legal & bit != 0 {
                    let moved = if beat == 0 {
                        (cost + 1).min(crate::realtime::MAX_LOCK_RESETS)
                    } else {
                        cost
                    };
                    if !mandatory {
                        layer.push(next, Spin::None, phase, parent, moved);
                    }
                    if may20g || clock.gravity >= 20.0 {
                        // A slam takes whole steps, preserving subrow progress.
                        layer.push(land(next), Spin::None, phase, parent, moved);
                    }
                }
            }
            if !turns {
                continue;
            }
            for to in rotation_targets(pose.rot) {
                let slot = label::<POSE_SLOTS>(PieceState { rot: to, ..pose }, Spin::None);
                // Only a legal destination can have a label, so a blocked
                // first test still tries all kicks. With multiple possible
                // Spins, only another in-place turn guarantees the same one.
                let seen = if N == POSE_SLOTS {
                    layer.best[slot]
                } else {
                    in_place[slot]
                };
                if !CHECK_LOCK && seen >= phase {
                    continue;
                }
                // All tests and neighbour probes use the target orientation.
                let columns = &map.legal[to as usize];
                let blocked = |p: &PieceState| {
                    columns[(p.x + MAP_X_OFF) as usize] & (1 << (p.y + NODE_Y_OFF)) == 0
                };
                if let Some((dest, test)) = crate::movement::turn_pose(pose, to, pose.y, blocked) {
                    // Above the open band there are no buried exits or
                    // downward kicks. A return must fall through a ray
                    // already seeded at the first possible crossing.
                    if fly && open.is_some() && beat != 0 && dest.y > top {
                        continue;
                    }
                    if N != POSE_SLOTS && !CHECK_LOCK && test == 1 {
                        in_place[slot] = phase;
                    }
                    // A kick can reset the fraction to 0.1 or leave it unchanged.
                    let p = if test > 1 && !boosted {
                        phase.max(KICK_PHASE)
                    } else {
                        phase
                    };
                    let spin = if N == POSE_SLOTS {
                        Spin::None
                    } else {
                        crate::movement::turn_spin(board, dest, test, blocked)
                    };
                    layer.push(dest, spin, p, parent, (cost + 1).min(63));
                }
            }
        }
        if envelope.is_some_and(|e| beat >= e.beats) {
            break;
        }
        let closed = u32::MAX - u32::from(beat);
        for n in &layer.queue[first..head] {
            layer.best[label::<N>(n.pose, n.spin)] = closed;
        }
        let gravity = clock.gravity;
        let phase_limit = start.phase_limit(beat + 1, gravity, sdf);
        // The first crossing needs at least this many new turns even
        // granting the best phase and all charge already on the piece.
        let min_turns = |rows: i8| {
            let base = fall - 33 * TURN_STEP;
            let boost = (rows as u32 * ROW).saturating_sub(start_phase.max(KICK_PHASE) + base);
            if boost == 0 {
                0
            } else {
                let turns = (30 + boost.div_ceil(TURN_STEP)).min(63) as u8;
                turns.saturating_sub(start.turns)
            }
        };
        clock.advance(1);
        layer.beat += 1;
        for i in first..head {
            let Node {
                pose, spin, phase, ..
            } = layer.queue[i];
            let rest = land(pose);
            if rest == pose {
                continue;
            }
            // A neighbour one row lower on this beat is ahead even
            // with the smallest phase. Descend only from the bottom
            // of the run, except for phase-preserving slams and while
            // compressed launches skip their own fall edges.
            if sdf != 41
                && entry.is_none()
                && layer.best[label::<N>(pose.offset(0, -1), Spin::None)] == closed
            {
                continue;
            }
            let parent = Parent::From(i);
            // The most advanced phase and the smallest counter can come
            // from different parents. Grant both before ruling out an exit.
            let cost = layer.cost(pose, spin);
            let capped = cost >= crate::realtime::MAX_LOCK_RESETS && rest.y >= layer.low;
            if sdf == 41
                && beat == 1
                && rest.y >= layer.low
                && pose.y - rest.y == 1
                && start.clock.now.ticks().is_multiple_of(5)
            {
                // Track counters only if an elevated second contact can
                // open a new pose. Direct locks were already projected.
                if layer.best[label::<N>(rest, Spin::None)] > ROW {
                    continue;
                }
                if !CHECK_LOCK {
                    return search_layers::<true>(board, spawn, hold, may20g, start, envelope);
                }
                // Any excess after the whole step locks before the next
                // tap. Grant another beat for a slower approach, leaving
                // other entries free to reach the same pose sooner.
                let distance = gravity / 10.0 + 0.05 * f64::from(cost.saturating_sub(30));
                if capped && distance > 1.0 + ROUNDING {
                    deferred.push((rest, parent));
                    continue;
                }
            }
            // Infinity can bypass the turn requirement unless hitting
            // support would itself force a lock.
            if sdf == 41 {
                layer.push(
                    rest,
                    Spin::None,
                    phase,
                    parent,
                    if beat == 0 && capped {
                        min_turns(pose.y - rest.y)
                    } else {
                        0
                    },
                );
            }
            if entry.is_some() && pose.y == spawn.y {
                continue;
            }
            // At higher gravity a beat may cross more than two rows.
            // Retain subrow progress across successive natural falls.
            let mut remaining = phase + fall;
            for rows in 1..=pose.y - rest.y {
                if remaining <= ROW {
                    break;
                }
                remaining -= ROW;
                layer.push(
                    pose.offset(0, -rows),
                    Spin::None,
                    remaining.min(phase_limit),
                    parent,
                    if CHECK_LOCK && beat == 0 {
                        min_turns(rows)
                    } else {
                        0
                    },
                );
            }
        }
        if layer.beat == 3 {
            for (rest, parent) in deferred.drain(..) {
                layer.push(rest, Spin::None, phase_limit, parent, 0);
            }
        }
    }
    goals.sort_unstable_by_key(|g| g.key);
    MenuSearch {
        goals,
        nodes: layer.queue,
        map,
    }
}

// Share both the optimistic graph and any extra entry labels explored
// on a miss. Each candidate still gets its own verified input tape.
pub(crate) fn planner(
    game: &Game,
    clock: Clock,
    fall: FallState,
    may20g: bool,
) -> impl FnMut(LegalMove, &[InputEvent]) -> Option<(Vec<InputEvent>, Charges)> {
    let mut branches = [None, None];
    move |mv, releases| {
        game.validate_move(mv, clock.now).ok()?;
        let hold = mv.uses_hold();
        let spawn = game.branch_start(hold)?;
        let p = mv.placement();
        if spawn.piece != p.state.piece {
            return None;
        }
        let (input, menu, routes) = branches[usize::from(hold)].get_or_insert_with(|| {
            let input = Input {
                board: Board {
                    cols: game.board().cols,
                    unknown_garbage_rows: game.board().unknown_garbage_rows,
                    ..Board::default()
                },
                clock,
                fall,
                hold,
                spawn,
                may20g,
                sdf: 41,
            };
            let menu = input.search();
            (input, menu, route::Routes::default())
        });
        let target = output_key(&p.state, p.spin);
        let goal = menu.goals.iter().find(|g| g.key == target)?;
        let keys = menu.route(input, goal, routes)?;
        let mut inputs = Vec::new();
        let charges = append_events(clock.now, releases, &keys, &mut inputs);
        Some((inputs, charges))
    }
}

// Edge offset and inverse pairs in each repeated run. Keep the common
// case of one charge per subframe within one frame inline.
type Charges = smallvec::SmallVec<[(usize, u8); 10]>;

fn append_events(
    now: crate::Time,
    releases: &[InputEvent],
    keys: &[(u16, route::Command)],
    events: &mut Vec<InputEvent>,
) -> Charges {
    use crate::realtime::KeyEdge;
    use route::Command;
    let mut charges = Charges::new();
    let start = events.len();
    events.reserve(releases.len() + keys.len() * 2);
    events.extend_from_slice(releases);
    for &(beat, command) in keys {
        let at = now + crate::Duration::from_subframes(beat.into());
        let (key, edge) = match command {
            Command::Tap(key) => {
                events.push(InputEvent {
                    at,
                    key,
                    edge: KeyEdge::Down,
                });
                (key, KeyEdge::Up)
            }
            Command::Pairs(pair, n) => {
                if n > 1 {
                    charges.push((events.len() - start, n));
                }
                crate::realtime::turn_pairs(events, at, pair, usize::from(n));
                continue;
            }
            Command::SoftDown => (InputKey::SoftDrop, KeyEdge::Down),
            Command::SoftUp => (InputKey::SoftDrop, KeyEdge::Up),
        };
        events.push(InputEvent { at, key, edge });
    }
    charges
}

#[cfg(test)]
fn check_hold_lock(
    mut game: crate::realtime::RealtimeGame,
    swap: bool,
    target: ([(i8, i8); 4], Spin),
    delay: crate::Duration,
) {
    let candidate = game
        .timed_moves()
        .into_iter()
        .find(|m| {
            let p = m.action.placement();
            m.action.uses_hold() == swap && (cells_key(p.state.cells()), p.spin) == target
        })
        .unwrap();
    assert_eq!(candidate.lower_bound, delay);
    let deadline = game.now() + delay;
    let events = game.timed_input_path(candidate.action).unwrap_or_else(|| {
        panic!(
            "missing route from {:?} to {target:?}",
            game.game().active()
        )
    });
    let mut locks = Vec::new();
    for input in events {
        for event in game.input(input).unwrap() {
            if let crate::realtime::RuntimeEvent::Locked {
                at,
                placement,
                used_hold,
                ..
            } = event
            {
                locks.push((
                    at,
                    (cells_key(placement.state.cells()), placement.spin),
                    used_hold,
                ));
            }
        }
    }
    assert_eq!(locks, [(deadline, target, true)]);
    assert!(game.timed_input_path(candidate.action).is_none());
}

#[test]
fn cross_the_last_gap_before_the_mini() {
    use crate::realtime::{Handling, RealtimeGame};
    use crate::{Duration, Time};

    // Seed 29781 in lock-frontier: the held S can cross the last gap
    // and rotate once more. Resume the same replay at the lip as well.
    let board = Board {
        cols: [
            137438953471,
            252188033023,
            49512447,
            44040191,
            45366640639,
            135560953855,
            94403264767,
            6710886144,
            209715199,
            942735359,
        ],
        ..Board::default()
    };
    let target = ([(7, 29), (7, 30), (8, 28), (8, 29)], Spin::Mini);
    let gate = Piece::S.spawn().offset(4, 9);
    for (active, turns, falling_y) in [(Piece::Z.spawn(), 0, 17.96), (gate, 48, 8.1)] {
        let hold = active.piece == Piece::Z;
        let mut snapshot = RealtimeGame::new(
            29_781,
            Handling {
                sdf: 41.,
                may_20g: true,
                safelock: false,
                ..Handling::default()
            },
        )
        .unwrap()
        .snapshot();
        let state = &mut snapshot.game.observable;
        state.board = board.cols;
        state.active = active;
        state.queue[0] = active.piece;
        state.hold = Some(if hold { Piece::S } else { Piece::Z });
        state.hold_used = !hold;
        snapshot.now = Time::from_ticks(4290);
        snapshot.falling_y = Some(falling_y);
        snapshot.lowest_y = 20;
        snapshot.grounded = board.collides_active(&active.offset(0, -1));
        snapshot.rotation_resets = turns;
        snapshot.total_rotations = turns.into();
        snapshot.lock_resets = turns.min(31);
        check_hold_lock(
            RealtimeGame::restore(snapshot).unwrap(),
            hold,
            target,
            Duration::from_subframes(1),
        );
    }
}

#[test]
fn clutch_well_needs_seventeen_beats() {
    // Independently certified by experiments/o-frontier/Frontier.lean and witness.mjs.
    let b = Board {
        cols: [
            1964574, 2883571, 66978496, 248531455, 517996409, 0, 0, 2143022592, 3238002623, 1638391,
        ],
        ..Board::default()
    };
    let target = ([(4, 1), (4, 2), (5, 1), (5, 2)], Spin::None);
    let input = Input {
        board: b,
        spawn: Piece::O.spawn().offset(0, 8),
        hold: true,
        may20g: true,
        sdf: 41,
        fall: FallState::fresh(28, 9.96),
        clock: Clock::league(Time::ZERO),
    };
    let menu = input.search();
    let goal = menu
        .goals
        .iter()
        .find(|g| (cells_key(g.rest.cells()), g.key.1) == target)
        .unwrap();
    assert_eq!(goal.beat, 17);
    use crate::realtime::{Handling, RealtimeGame};
    let mut snapshot = RealtimeGame::new(
        67972583,
        Handling {
            sdf: 41.0,
            safelock: false,
            may_20g: true,
            ..Handling::default()
        },
    )
    .unwrap()
    .snapshot();
    let state = &mut snapshot.game.observable;
    state.board = input.board.cols;
    state.hold = Some(Piece::O);
    state.last_was_clear = true;
    state.active = Piece::S.spawn().offset(0, 8);
    state.queue[0] = Piece::S;
    snapshot.lowest_y = state.active.y;
    snapshot.falling_y = Some(9.96);
    snapshot.grounded = true;
    check_hold_lock(
        RealtimeGame::restore(snapshot).unwrap(),
        true,
        target,
        crate::Duration::from_subframes(17),
    );
    if let Some(dir) = std::env::var_os("TIMING_OUTPUT") {
        let path = menu
            .route(&input, goal, &mut route::Routes::default())
            .unwrap();
        let file = std::fs::File::create(std::path::PathBuf::from(dir).join("well.json")).unwrap();
        serde_json::to_writer(file, &route::export(path)).unwrap();
    }
}

#[cfg(test)]
#[derive(Deserialize)]
struct Branch {
    case: String,
    player: u8,
    n: u32,
    cols: [u64; 10],
    piece: Piece,
    last_clear: bool,
    fy: f64,
    clock: f64,
    g: f64,
    hold: bool,
    may20g: bool,
    soft: bool,
    start: Pose,
}

#[cfg(test)]
#[derive(Deserialize)]
struct Pose {
    x: i8,
    y: i8,
    rot: u8,
}

#[cfg(test)]
type Target = (i8, i8, u8, Spin, u16, Option<u16>);

#[cfg(test)]
#[derive(Deserialize, Serialize)]
struct Menu<T> {
    case: String,
    player: u8,
    n: u32,
    hold: bool,
    piece: Piece,
    may20g: bool,
    blocked: Option<bool>,
    targets: Option<Vec<T>>,
}

#[derive(Clone, Copy)]
pub(crate) struct FallState {
    pub(crate) raw_y: f64,
    pub(crate) low: i8,
    // All counts above 30 preserve phase on a kick.
    pub(crate) total: u8,
    pub(crate) turns: u8,
    pub(crate) resets: u8,
}

impl FallState {
    fn fresh(low: i8, raw_y: f64) -> Self {
        Self {
            low,
            raw_y,
            total: 0,
            turns: 0,
            resets: 0,
        }
    }

    fn rotate(&mut self, count: u8) {
        self.total = (self.total + count).min(31);
        self.turns = (self.turns + count).min(63);
        self.resets = (self.resets + count).min(31);
    }
}

struct Input {
    board: Board,
    spawn: PieceState,
    hold: bool,
    may20g: bool,
    sdf: u8,
    fall: FallState,
    clock: Clock,
}

impl Input {
    fn search(&self) -> MenuSearch {
        search(
            &self.board,
            self.spawn,
            self.hold,
            self.may20g,
            Start::live(self.clock, self.fall),
        )
    }
}

pub(super) fn slow_bounds(
    board: &Board,
    spawn: PieceState,
    hold: bool,
    instant: bool,
    start: Start,
    late: &mut Vec<(OutputKey, u16)>,
) {
    late.clear();
    for g in search(board, spawn, hold, instant, start).goals {
        if g.beat != 0 {
            late.push((g.key, g.beat));
        }
    }
}

#[cfg(test)]
pub(super) fn check_masks(cols: [u32; 10], piece: Piece, hold: bool, may20g: bool) -> usize {
    let board = Board {
        cols: cols.map(u64::from),
        ..Board::default()
    };
    let spawn = piece.spawn();
    let count = compare_public(&board, spawn);
    let timed = timed_landings(&board, spawn, hold, may20g);
    let mut actual = timed
        .iter()
        .map(|(p, spin, delay)| (output_key(&p, spin), delay))
        .collect::<Vec<_>>();
    actual.sort_unstable();
    let reference = search(&board, spawn, hold, may20g, Start::fresh(Clock::OPENING))
        .goals
        .into_iter()
        .map(|g| (g.key, crate::Duration::from_subframes(g.beat.into())))
        .collect::<Vec<_>>();
    assert_eq!(actual, reference, "{piece:?} {cols:?}, may20g={may20g}");
    count
}

#[cfg(test)]
pub(super) fn compare_public(board: &Board, spawn: PieceState) -> usize {
    let expected = if board.collides_active(&spawn) {
        Vec::new()
    } else {
        shortest_placements(board, spawn, &CollisionMap::new(board, spawn.piece), None)
    };
    let actual = landings(board, spawn);
    let mut keys = actual
        .iter()
        .map(|(s, spin)| (cells_key(s.cells()), spin))
        .collect::<Vec<_>>();
    keys.sort_unstable();
    assert_eq!(
        keys,
        expected
            .iter()
            .map(|p| (cells_key(p.state.cells()), p.spin))
            .collect::<Vec<_>>(),
        "spin {spawn:?} {:?}",
        board.cols
    );
    keys.dedup_by_key(|k| k.0);
    let mut cells = geometry(board, spawn)
        .iter()
        .map(|s| cells_key(s.cells()))
        .collect::<Vec<_>>();
    cells.sort_unstable();
    assert_eq!(
        cells,
        keys.into_iter().map(|p| p.0).collect::<Vec<_>>(),
        "geometry {spawn:?} {:?}",
        board.cols
    );
    assert_eq!(
        placements_from(board, spawn),
        expected,
        "steps {spawn:?} {:?}",
        board.cols
    );
    cells.len()
}

#[test]
#[cfg(feature = "slow-movegen-regression")]
fn compare_arbitrary_starts() {
    let mut seed = 0x99bfe1fefd25cd78u64;
    for i in 0..3000 {
        let mut board = Board::default();
        for col in &mut board.cols {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *col = if i % 2 == 0 {
                seed & (seed >> 12)
            } else {
                seed
            };
            *col &= (1u64 << 40) - 1;
        }
        for piece in crate::PIECES {
            let spawn = PieceState {
                piece,
                x: (seed % 7) as i8,
                y: (i % 36) as i8,
                rot: (i % 4) as u8,
            };
            let mut b = board.clone();
            for (x, y) in spawn.cells() {
                b.cols[x as usize] &= !(1 << y);
            }
            compare_public(&b, spawn);
        }
    }
}

#[test]
#[cfg(feature = "slow-movegen-regression")]
fn compare_overhangs() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..3000 {
        let cols = std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let v = seed as u32;
            (if i % 3 == 0 {
                v & (v >> 16)
            } else if i % 3 == 1 {
                v | (v >> 16)
            } else {
                v
            }) & 65535
        });
        for piece in crate::PIECES {
            for instant in [false, true] {
                check_masks(cols, piece, i % 2 == 0, instant);
            }
        }
    }
}

#[test]
#[ignore = "TIMING_CORPUS: same low-stack branches as the native C++ comparison"]
fn bench_masks() {
    let dir = std::path::PathBuf::from(std::env::var_os("TIMING_CORPUS").unwrap());
    let mut cases = Vec::new();
    let mut total = 0;
    for line in BufReader::new(std::fs::File::open(dir.join("branches.jsonl")).unwrap()).lines() {
        let b: Branch = serde_json::from_str(&line.unwrap()).unwrap();
        let s = b.piece.spawn();
        if b.cols.iter().any(|&m| m >= 65536)
            || (!b.hold && (b.start.x, b.start.y, b.start.rot) != (s.x, s.y, s.rot))
        {
            continue;
        }
        let cols = b.cols.map(|v| v as u32);
        total += check_masks(cols, b.piece, b.hold, b.may20g);
        cases.push((
            Board {
                cols: b.cols,
                ..Board::default()
            },
            s,
            b.hold,
            b.may20g,
        ));
    }
    println!("{} cases, {} landings", cases.len(), total);
    assert_eq!((cases.len(), total), (21294, 512913));
    let mut packed = Vec::with_capacity(4 * 10 * 32);
    let measure = |name: &str, run: &mut dyn FnMut(&Board, PieceState, bool, bool)| {
        let start = Instant::now();
        for _ in 0..25 {
            for (board, spawn, hold, instant) in black_box(&cases) {
                run(board, *spawn, *hold, *instant);
            }
        }
        let ns = start.elapsed().as_nanos() as f64 / 25. / cases.len() as f64;
        print!("{name}={ns:.2} ");
    };
    for _ in 0..7 {
        measure("geometry", &mut |c, p, _, _| {
            black_box(geometry(c, p));
        });
        measure("classified", &mut |c, p, _, _| {
            black_box(landings(c, p));
        });
        measure("timed", &mut |c, p, hold, instant| {
            black_box(timed_landings(c, p, hold, instant));
        });
        measure("geometry+emit", &mut |c, p, _, _| {
            packed.clear();
            for s in geometry(c, p).iter() {
                packed.push(u16::from(s.rot) << 12 | ((s.x + 2) as u16) << 7 | (s.y + 2) as u16)
            }
            black_box(&packed);
        });
        println!("ns/branch");
    }
}

// External files from Teronya experiments/sdf-timing/worst-menu. The fifth
// column is the lower bound matched by the frozen client's first-lock check;
// the sixth is only the time of the no-natural-fall route, if one exists.
#[test]
#[ignore = "set TIMING_CORPUS to the verified worst-menu output directory"]
fn compare_menus() {
    let dir = std::path::PathBuf::from(std::env::var_os("TIMING_CORPUS").unwrap());
    let lines = |name| BufReader::new(std::fs::File::open(dir.join(name)).unwrap()).lines();
    let mut menus = lines("menus.jsonl");
    let mut cases = Vec::new();
    let mut births = Vec::new();
    let mut expected = Vec::new();
    let mut counts = [0; 3];
    let mut blocked = 0;
    let mut current = None;
    let mut export = std::env::var_os("TIMING_OUTPUT").map(|dir| {
        BufWriter::new(
            std::fs::File::create(std::path::PathBuf::from(dir).join("witness-menus.jsonl"))
                .unwrap(),
        )
    });
    for row in lines("branches.jsonl") {
        let b: Branch = serde_json::from_str(&row.unwrap()).unwrap();
        let m: Menu<Target> = serde_json::from_str(&menus.next().unwrap().unwrap()).unwrap();
        assert_eq!(
            (&b.case, b.player, b.n, b.hold, b.piece, b.may20g),
            (&m.case, m.player, m.n, m.hold, m.piece, m.may20g)
        );
        let board = Board {
            cols: b.cols,
            ..Board::default()
        };
        use crate::realtime::{Handling, RealtimeGame};
        let mut snapshot = RealtimeGame::new(
            42,
            Handling {
                sdf: 41.0,
                safelock: false,
                may_20g: b.may20g,
                ..Handling::default()
            },
        )
        .unwrap()
        .snapshot();
        if !b.hold {
            current = Some((
                PieceState {
                    piece: b.piece,
                    x: b.start.x,
                    y: b.start.y,
                    rot: b.start.rot,
                },
                b.fy,
            ));
        }
        let (active, fy) = current.unwrap();
        let obs = &mut snapshot.game.observable;
        obs.board = b.cols;
        obs.active = active;
        obs.queue[0] = active.piece;
        obs.hold = b.hold.then_some(b.piece);
        obs.last_was_clear = b.last_clear;
        snapshot.gravity = b.g;
        snapshot.falling_y = Some(fy);
        snapshot.lowest_y = active.y;
        snapshot.grounded = board.collides_active(&active.offset(0, -1));
        snapshot.now = crate::Time::from_ticks((b.clock * 10.).round() as u64 * 5);
        // Both records describe the same pre-Hold root. Keep the actual
        // incoming key and the replacement even on a blocked swap.
        if let Some(targets) = &m.targets {
            for &(x, y, rot, spin, beat, _) in targets {
                let p = PieceState {
                    piece: b.piece,
                    x,
                    y,
                    rot,
                };
                expected.push(((b.hold, b.piece.index(), cells_key(p.cells()), spin), beat));
            }
        }
        if b.hold {
            let mut birth = snapshot.clone();
            birth.soft_drop_held = b.soft;
            expected.sort_unstable();
            births.push((birth, std::mem::take(&mut expected)));
        }
        let runtime = RealtimeGame::restore(snapshot).unwrap();
        let mut actions = runtime
            .timed_moves()
            .into_iter()
            .filter(|m| m.action.uses_hold() == b.hold);
        let piece = b.piece;
        let spawn = if b.hold {
            match resolve_spawn(&board, piece, b.last_clear, true) {
                Spawn::Clear => piece.spawn(),
                Spawn::Clutched(d) => piece.spawn().offset(0, d as i8),
                Spawn::BlockedOut => {
                    assert_eq!(m.blocked, Some(true));
                    assert!(actions.next().is_none());
                    blocked += 1;
                    continue;
                }
            }
        } else {
            PieceState {
                piece,
                x: b.start.x,
                y: b.start.y,
                rot: b.start.rot,
            }
        };
        let input = Input {
            board,
            spawn,
            hold: b.hold,
            may20g: b.may20g,
            sdf: 41,
            clock: Clock {
                now: runtime.now(),
                gravity: b.g,
            },
            fall: FallState::fresh(active.y, b.fy),
        };
        compare_public(&input.board, spawn);
        let menu = input.search();
        let targets = m.targets.unwrap();
        assert_eq!(menu.goals.len(), targets.len());
        let mut results = Vec::new();
        let mut routes = route::Routes::default();
        for (goal, (x, y, rot, spin, time, _)) in menu.goals.iter().zip(targets) {
            counts[time as usize] += 1;
            let cells = cells_key(goal.rest.cells());
            assert_eq!(
                (cells, goal.key.1, goal.beat),
                (
                    cells_key(PieceState { piece, x, y, rot }.cells()),
                    spin,
                    time
                ),
                "{} {} {} {}",
                b.case,
                b.player,
                b.n,
                b.hold
            );
            let candidate = actions.next().unwrap();
            let placement = candidate.action.placement();
            assert_eq!(
                (cells_key(placement.state.cells()), placement.spin),
                (cells, spin)
            );
            assert_eq!(
                candidate.lower_bound,
                crate::Duration::from_subframes(time.into())
            );
            let path = runtime
                .timed_input_path(candidate.action)
                .unwrap_or_else(|| {
                    panic!(
                        "unresolved {} {} {} {} {piece:?} {x} {y} {rot} {spin:?} {time}",
                        b.case, b.player, b.n, b.hold
                    )
                });
            assert_eq!(
                path.last().unwrap().at,
                runtime.now() + candidate.lower_bound
            );
            if export.is_some() {
                let keys = menu.route(&input, goal, &mut routes).unwrap();
                results.push((x, y, rot, spin, time, time, cells, route::export(keys)));
            }
        }
        if let Some(output) = &mut export {
            serde_json::to_writer(
                &mut *output,
                &Menu {
                    case: b.case,
                    player: b.player,
                    n: b.n,
                    hold: b.hold,
                    piece,
                    may20g: b.may20g,
                    blocked: None,
                    targets: Some(results),
                },
            )
            .unwrap();
            writeln!(output).unwrap();
        }
        assert!(actions.next().is_none());
        cases.push(input);
    }
    if let Some(mut out) = export {
        out.flush().unwrap();
    }
    assert!(menus.next().is_none());
    assert_eq!(
        (cases.len(), blocked, counts),
        (23150, 2, [559168, 1676, 46])
    );
    assert_eq!(births.len(), 11576);
    let mut samples = Vec::with_capacity(births.len() * 37);
    let mut slowest = (0, 0, 0);
    for sdf in (5u8..=41).rev() {
        use crate::realtime::{FirstLockTable, RealtimeGame, RuntimeEvent};
        let mut games = Vec::with_capacity(births.len());
        let mut buffer = FirstLockTable::default();
        let end = Time::from_ticks(u64::MAX);
        let mut paths = 0;
        let mut edges = 0;
        for (snapshot, expected) in &mut births {
            snapshot.handling.sdf = f32::from(sdf);
            let game = RealtimeGame::restore(snapshot.clone()).unwrap();
            game.first_locks_into(end, &mut buffer);
            let mut actual = Vec::with_capacity(expected.len());
            for lock in buffer.iter() {
                let mut trial = game.clone();
                let mut seen = None;
                for &input in lock.inputs {
                    for event in trial.input(input).unwrap() {
                        if let RuntimeEvent::Locked {
                            at,
                            placement,
                            used_hold,
                            ..
                        } = event
                        {
                            assert!(
                                seen.replace((at, placement.state, placement.spin, used_hold))
                                    .is_none()
                            );
                        }
                    }
                }
                assert_eq!(seen, Some((lock.at, lock.state, lock.spin, lock.used_hold)));
                let key = (
                    lock.used_hold,
                    lock.state.piece.index(),
                    cells_key(lock.state.cells()),
                    lock.spin,
                );
                actual.push((key, lock.at));
                edges += lock.inputs.len();
            }
            actual.sort_unstable();
            // The frozen times belong to SDF infinity. The geometric
            // signatures and the input replay apply to all 37 rates.
            assert_eq!(actual.len(), expected.len());
            for (&(key, at), &(want, beat)) in actual.iter().zip(expected.iter()) {
                assert_eq!(key, want);
                if sdf == 41 {
                    assert_eq!(at, game.now() + Duration::from_subframes(beat.into()));
                }
            }
            paths += actual.len();
            games.push(game);
        }
        let mut times = [0; 21];
        for ns in &mut times {
            let start = Instant::now();
            let mut buffer = FirstLockTable::default();
            for game in &games {
                black_box(game).first_locks_into(end, &mut buffer);
                black_box(&buffer);
            }
            drop(buffer);
            *ns = start.elapsed().as_nanos();
        }
        times.sort_unstable();
        println!(
            "SDF {sdf} {} births, {paths} locks, {edges} edges, median {:.1} ns/board",
            games.len(),
            times[10] as f64 / games.len() as f64
        );

        // Time each call separately from the throughput run. Keep all
        // observations for percentiles, but rank boards by their median.
        let first = samples.len();
        samples.resize(first + games.len(), [0u64; 11]);
        let group = &mut samples[first..];
        for round in 0..11 {
            for (game, ns) in games.iter().zip(&mut *group) {
                let start = Instant::now();
                black_box(game).first_locks_into(end, &mut buffer);
                black_box(&buffer);
                ns[round] = start.elapsed().as_nanos() as u64;
            }
        }
        for (id, ns) in group.iter_mut().enumerate() {
            ns.sort_unstable();
            slowest = slowest.max((ns[5], sdf, id));
        }
    }
    let ns = samples.as_flattened_mut();
    ns.sort_unstable();
    let (median, sdf, id) = slowest;
    println!(
        "{} calls: P99 {} ns, P99.9 {} ns; slowest median {median} ns at SDF {sdf} birth {id}",
        ns.len(),
        ns[(ns.len() * 99).div_ceil(100) - 1],
        ns[(ns.len() * 999).div_ceil(1000) - 1]
    );
    for high in [false, true] {
        let group = cases
            .iter()
            .filter(|c| bits::low(&c.board, c.spawn).is_none() == high)
            .collect::<Vec<_>>();
        let measure = |f: fn(&Input)| {
            let start = Instant::now();
            for _ in 0..8 {
                for c in &group {
                    f(c);
                }
            }
            start.elapsed().as_nanos() as f64 / 8. / group.len() as f64
        };
        let geom = measure(|c| {
            black_box(geometry(&c.board, c.spawn));
        });
        let spin = measure(|c| {
            black_box(landings(&c.board, c.spawn));
        });
        let timing = measure(|c| {
            black_box(timed_landings(&c.board, c.spawn, c.hold, c.may20g));
        });
        println!(
            "high={high} n={} geometry={geom:.1} spin={spin:.1} timing={timing:.1} ns",
            group.len()
        );
    }
    let base = |c: &Input| {
        black_box(placements_from(&c.board, c.spawn));
    };
    let timed = |c: &Input| {
        black_box(c.search());
    };
    let all_routes = |c: &Input| {
        let menu = c.search();
        let mut routes = route::Routes::default();
        for goal in &menu.goals {
            black_box(menu.route(c, goal, &mut routes).unwrap());
        }
    };
    type Run = fn(&Input);
    let mut runs: [(&str, Run); 3] = [
        ("base", base),
        ("timed", timed),
        ("timed+all_routes", all_routes),
    ];
    for _ in 0..6 {
        for (name, run) in runs {
            let start = Instant::now();
            cases.iter().for_each(run);
            let us = start.elapsed().as_secs_f64() * 1e6 / cases.len() as f64;
            print!("{name}={us:.3} ");
        }
        println!("µs/branch");
        runs.rotate_left(1);
    }
}
