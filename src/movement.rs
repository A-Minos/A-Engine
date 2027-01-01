use crate::attack::Spin;
use crate::board::Board;
use crate::kicks::kick_offsets;
use crate::piece::{Piece, PieceState};

const FULL_OVERRIDE_TEST: u8 = 5;

// The last quarter-turn kick is test 5. A half turn also has a test
// 6, which does not promote a Mini even though it is the last test.
pub(crate) const fn grants_full_override(test: u8) -> bool {
    test == FULL_OVERRIDE_TEST
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Rotation {
    pub state: PieceState,
    pub test: u8,
    pub spin: Spin,
}

pub(crate) fn shift(board: &Board, state: PieceState, dx: i8) -> Option<PieceState> {
    let shifted = state.offset(dx, 0);
    (!board.collides_active(&shifted)).then_some(shifted)
}

pub(crate) fn fall(board: &Board, state: PieceState) -> Option<PieceState> {
    let fallen = state.offset(0, -1);
    (!board.collides_active(&fallen)).then_some(fallen)
}

pub(crate) fn hard_drop(board: &Board, state: PieceState) -> PieceState {
    let mut dropped = state;
    while let Some(next) = fall(board, dropped) {
        dropped = next;
    }
    dropped
}

pub(crate) fn rotate(board: &Board, state: PieceState, to: u8) -> Option<Rotation> {
    rotate_with(board, state, to, state.y, |p| board.collides_active(p))
}

// Searches can supply the precomputed collision columns. T corners
// always probe terrain directly, including the buffer row.
#[inline(always)]
pub(crate) fn rotate_with(
    board: &Board,
    state: PieceState,
    to: u8,
    kick_y: i8,
    blocked: impl Fn(&PieceState) -> bool,
) -> Option<Rotation> {
    let (state, test) = turn_pose(state, to, kick_y, &blocked)?;
    let spin = turn_spin(board, state, test, blocked);
    Some(Rotation { state, test, spin })
}

#[inline(always)]
pub(crate) fn turn_pose(
    state: PieceState,
    to: u8,
    kick_y: i8,
    blocked: impl Fn(&PieceState) -> bool,
) -> Option<(PieceState, u8)> {
    debug_assert!(to < 4);
    let attempt = PieceState { rot: to, ..state };
    if !blocked(&attempt) {
        return Some((attempt, 1));
    }
    // Only tests after the in-place attempt use the kick phase.
    let base = PieceState {
        y: kick_y,
        ..attempt
    };
    kick_offsets(state.piece, state.rot, to)
        .enumerate()
        .find_map(|(index, (dx, dy))| {
            let kicked = base.offset(dx, dy);
            (!blocked(&kicked)).then_some((kicked, index as u8 + 2))
        })
}

// Forward and inverse turns use the selected SRS test at the destination,
// before any hard drop.
#[inline(always)]
pub(crate) fn turn_spin(
    board: &Board,
    state: PieceState,
    test: u8,
    blocked: impl Fn(&PieceState) -> bool,
) -> Spin {
    if !blocked(&state.offset(0, -1)) {
        Spin::None
    } else if state.piece == Piece::T
        && let (3.., facing) = t_corners(board, &state)
    {
        if facing || grants_full_override(test) {
            Spin::Full
        } else {
            Spin::Mini
        }
    } else if blocked(&state.offset(0, 1))
        && blocked(&state.offset(-1, 0))
        && blocked(&state.offset(1, 0))
    {
        Spin::Mini
    } else {
        Spin::None
    }
}

fn t_corners(board: &Board, state: &PieceState) -> (u32, bool) {
    // A legal T can put its lower corners one row below the floor.
    // Pad that row, then pack SW, SE, NW, NE from low to high.
    let pair = |x: i8| {
        let col =
            board.cols.get(x as usize).copied().unwrap_or(u64::MAX) | board.unknown_garbage_rows;
        ((col << 1 | 1) >> (state.y + 1)) as u8 & 0b0101
    };
    let corners = pair(state.x) | (pair(state.x + 2) << 1);
    let front = [0b1100, 0b1010, 0b0011, 0b0101][state.rot as usize];
    (corners.count_ones(), corners & front == front)
}
