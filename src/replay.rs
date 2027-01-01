use crate::attack::Spin;
pub use crate::bag::ReplayPieceStream;
use crate::board::Board;
use crate::kicks::kick_offsets;
use crate::movegen::{placements_from, rotation_verdict};
use crate::piece::{Piece, PieceState};
use crate::rules::{Spawn, resolve_spawn};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ReplayHandling {
    pub das: f64,
    pub arr: f64,
    pub sdf: f64,
    /// Starting gravity, before the Tetra League frame increases.
    pub gravity: f64,
}

impl Default for ReplayHandling {
    fn default() -> Self {
        Self {
            das: 10.0,
            arr: 2.0,
            sdf: 6.0,
            gravity: crate::rules::INITIAL_GRAVITY,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayKey {
    MoveLeft,
    MoveRight,
    SoftDrop,
    RotateClockwise,
    RotateCounterClockwise,
    Rotate180,
    Hold,
    HardDrop,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayPlacement {
    pub state: PieceState,
    pub spin: Spin,
    pub hold: bool,
    pub frame: u32,
}

#[derive(Clone, Copy, Debug)]
struct HeldHorizontal {
    pressed_at: f64,
    order: u64,
    last_repeat: i64,
}

#[derive(Clone, Debug)]
pub struct ReplayInput {
    board: Board,
    pieces: ReplayPieceStream,
    spawn: PieceState,
    pose: PieceState,
    verdict: Spin,
    last_was_clear: bool,
    clutch: bool,
    spawn_failures: u32,
    handling: ReplayHandling,
    gravity_accumulator: f64,
    clock: f64,
    next_tick: u64,
    press_order: u64,
    horizontal: [Option<HeldHorizontal>; 2],
    soft_drop_held: bool,
    placements: Vec<ReplayPlacement>,
}

impl ReplayInput {
    pub fn new(
        seed: u64,
        no_szo: bool,
        rows: [u16; 40],
        handling: ReplayHandling,
        clutch: bool,
    ) -> Self {
        let board = board_from_rows(rows);
        let pieces = ReplayPieceStream::new(seed, no_szo);
        let spawn = pieces.current().spawn();
        let mut replay = Self {
            board,
            pieces,
            spawn,
            pose: spawn,
            verdict: Spin::None,
            last_was_clear: false,
            clutch,
            spawn_failures: 0,
            handling,
            gravity_accumulator: 0.0,
            clock: 0.0,
            next_tick: 1,
            press_order: 0,
            horizontal: [None, None],
            soft_drop_held: false,
            placements: Vec::new(),
        };
        replay.spawn_current();
        replay
    }

    pub fn advance_to(&mut self, target: f64) {
        if !target.is_finite() || target < self.clock {
            return;
        }
        while self.next_tick as f64 <= target {
            self.tick(self.next_tick as f64);
            crate::rules::finish_gravity_frame(&mut self.handling.gravity, self.next_tick);
            self.next_tick += 1;
        }
        self.clock = target;
    }

    pub fn key_down(&mut self, key: ReplayKey, frame: u32) -> Option<ReplayPlacement> {
        match key {
            ReplayKey::MoveLeft => self.press_horizontal(0, -1),
            ReplayKey::MoveRight => self.press_horizontal(1, 1),
            ReplayKey::SoftDrop => self.soft_drop_held = true,
            ReplayKey::RotateClockwise => self.rotate(1),
            ReplayKey::RotateCounterClockwise => self.rotate(3),
            ReplayKey::Rotate180 => self.rotate(2),
            ReplayKey::Hold => {
                if self.pieces.hold() {
                    self.gravity_accumulator = 0.0;
                    self.spawn_current();
                }
            }
            ReplayKey::HardDrop => return Some(self.hard_drop(frame)),
        }
        None
    }

    pub fn key_up(&mut self, key: ReplayKey) {
        match key {
            ReplayKey::MoveLeft => self.horizontal[0] = None,
            ReplayKey::MoveRight => self.horizontal[1] = None,
            ReplayKey::SoftDrop => self.soft_drop_held = false,
            _ => {}
        }
    }

    pub fn placements(&self) -> &[ReplayPlacement] {
        &self.placements
    }

    pub fn spawn_failures(&self) -> u32 {
        self.spawn_failures
    }

    fn tick(&mut self, tick_time: f64) {
        self.repeat_horizontal(tick_time);
        if self.soft_drop_held {
            if self.handling.sdf >= 40.0 {
                self.drop_to_floor();
            } else {
                let steps = self.handling.sdf.floor().max(1.0) as u32;
                for _ in 0..steps {
                    if !self.move_by(0, -1) {
                        break;
                    }
                }
            }
        }
        self.gravity_accumulator += self.handling.gravity.max(0.0);
        while self.gravity_accumulator >= 1.0 {
            self.gravity_accumulator -= 1.0;
            if !self.move_by(0, -1) {
                self.gravity_accumulator = 0.0;
                break;
            }
        }
    }

    fn press_horizontal(&mut self, slot: usize, direction: i8) {
        self.press_order += 1;
        self.horizontal[slot] = Some(HeldHorizontal {
            pressed_at: self.clock,
            order: self.press_order,
            last_repeat: -1,
        });
        self.move_by(direction, 0);
        if self.handling.das <= 0.0 && self.handling.arr <= 0.0 {
            self.move_to_wall(direction);
        }
    }

    fn repeat_horizontal(&mut self, tick_time: f64) {
        let selected = self
            .horizontal
            .iter()
            .enumerate()
            .filter_map(|(index, held)| held.map(|held| (index, held)))
            .max_by_key(|(_, held)| held.order);
        let Some((slot, mut held)) = selected else {
            return;
        };
        let elapsed = tick_time - held.pressed_at;
        if elapsed + 1e-9 < self.handling.das {
            return;
        }
        let direction = if slot == 0 { -1 } else { 1 };
        if self.handling.arr <= 0.0 {
            self.move_to_wall(direction);
            return;
        }
        let repeat = ((elapsed - self.handling.das + 1e-9) / self.handling.arr).floor() as i64;
        if repeat <= held.last_repeat {
            return;
        }
        for _ in 0..(repeat - held.last_repeat) {
            self.move_by(direction, 0);
        }
        held.last_repeat = repeat;
        self.horizontal[slot] = Some(held);
    }

    fn move_by(&mut self, dx: i8, dy: i8) -> bool {
        let moved = PieceState {
            x: self.pose.x + dx,
            y: self.pose.y + dy,
            ..self.pose
        };
        if self.board.collides_active(&moved) {
            return false;
        }
        self.pose = moved;
        self.verdict = Spin::None;
        true
    }

    fn move_to_wall(&mut self, direction: i8) {
        while self.move_by(direction, 0) {}
    }

    fn rotate(&mut self, delta: u8) {
        let from = self.pose.rot;
        let to = (from + delta) % 4;
        let in_place = PieceState {
            rot: to,
            ..self.pose
        };
        let mut placed = None;
        if !self.board.collides_active(&in_place) {
            placed = Some((in_place, 1));
        } else {
            for (index, (dx, dy)) in kick_offsets(self.pose.piece, from, to).enumerate() {
                let kicked = PieceState {
                    x: self.pose.x + dx,
                    y: self.pose.y + dy,
                    rot: to,
                    ..self.pose
                };
                if !self.board.collides_active(&kicked) {
                    placed = Some((kicked, index as u8 + 2));
                    break;
                }
            }
        }
        if let Some((pose, test)) = placed {
            self.pose = pose;
            self.verdict = rotation_verdict(&self.board, &pose, test);
        }
    }

    fn hard_drop(&mut self, frame: u32) -> ReplayPlacement {
        let verdict = self.verdict;
        self.drop_to_floor();
        self.verdict = verdict;
        let (state, spin) = canonical_placement(&self.board, self.spawn, self.pose, verdict)
            .unwrap_or((self.pose, verdict));
        let placement = ReplayPlacement {
            state,
            spin,
            hold: self.pieces.placement_used_hold(),
            frame,
        };
        self.placements.push(placement);
        self.board.lock(&state);
        let (cleared, _) = self.board.clear_lines();
        self.last_was_clear = cleared > 0;
        self.pieces.lock();
        self.gravity_accumulator = 0.0;
        self.spawn_current();
        placement
    }

    fn drop_to_floor(&mut self) {
        while self.move_by(0, -1) {}
    }

    fn spawn_current(&mut self) {
        let piece = self.pieces.current();
        self.verdict = Spin::None;
        self.pose = piece.spawn();
        match resolve_spawn(&self.board, piece, self.last_was_clear, self.clutch) {
            Spawn::Clear => {}
            Spawn::Clutched(lift) => self.pose = self.pose.offset(0, lift as i8),
            Spawn::BlockedOut => self.spawn_failures += 1,
        }
        self.spawn = self.pose;
    }
}

fn canonical_placement(
    board: &Board,
    spawn: PieceState,
    rested: PieceState,
    verdict: Spin,
) -> Option<(PieceState, Spin)> {
    let mut expected = rested.cells();
    expected.sort_unstable();
    placements_from(board, spawn)
        .into_iter()
        .find(|placement| {
            let mut actual = placement.state.cells();
            actual.sort_unstable();
            actual == expected && placement.spin == verdict
        })
        .map(|placement| (placement.state, placement.spin))
}

fn board_from_rows(rows: [u16; 40]) -> Board {
    let mut board = Board::default();
    for (y, row) in rows.into_iter().enumerate() {
        for x in 0..10 {
            if row >> x & 1 == 1 {
                board.cols[x] |= 1 << y;
            }
        }
    }
    board
}

pub fn replay_bag_codes(seed: u64, no_szo: bool, count: usize) -> Vec<Piece> {
    crate::bag::replay_bag(seed, no_szo, count)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_replay_uses_accumulated_gravity_for_the_next_piece() {
        let mut replay = ReplayInput::new(7, false, [0; 40], ReplayHandling::default(), true);
        replay.advance_to(14400.);
        replay.key_down(ReplayKey::HardDrop, 14400).unwrap();
        let y = replay.pose.y;
        replay.advance_to(14403.);
        assert_eq!(replay.pose.y, y - 1);
    }

    #[test]
    fn hard_drop_preserves_rotation_verdict_and_translation_clears_it() {
        let mut hard_drop = ReplayInput::new(7, false, [0; 40], ReplayHandling::default(), true);
        hard_drop.verdict = Spin::Mini;
        assert_eq!(hard_drop.hard_drop(1).spin, Spin::Mini);

        let mut translated = ReplayInput::new(7, false, [0; 40], ReplayHandling::default(), true);
        translated.verdict = Spin::Mini;
        assert!(translated.move_by(-1, 0));
        assert_eq!(translated.verdict, Spin::None);
    }
}
