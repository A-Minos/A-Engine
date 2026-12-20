use crate::attack::Spin;
use crate::board::Board;
use crate::kicks::kick_offsets;
use crate::piece::{Piece, PieceState};

const FULL_OVERRIDE_TEST: u8 = 5;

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
    debug_assert!(to < 4);
    let attempt = PieceState { rot: to, ..state };
    let placed = if !board.collides_active(&attempt) {
        Some((attempt, 1))
    } else {
        kick_offsets(state.piece, state.rot, to)
            .enumerate()
            .find_map(|(index, (dx, dy))| {
                let kicked = attempt.offset(dx, dy);
                (!board.collides_active(&kicked)).then_some((kicked, index as u8 + 2))
            })
    }?;
    Some(Rotation {
        state: placed.0,
        test: placed.1,
        spin: rotation_verdict(board, &placed.0, placed.1),
    })
}

fn rotation_verdict(board: &Board, state: &PieceState, test: u8) -> Spin {
    if !board.collides_active(&state.offset(0, -1)) {
        return Spin::None;
    }
    if state.piece == Piece::T {
        let (filled, facing) = t_corners(board, state);
        if filled >= 3 {
            return if facing || grants_full_override(test) {
                Spin::Full
            } else {
                Spin::Mini
            };
        }
        return if immobile(board, state) {
            Spin::Mini
        } else {
            Spin::None
        };
    }
    if immobile(board, state) {
        Spin::Mini
    } else {
        Spin::None
    }
}

fn immobile(board: &Board, state: &PieceState) -> bool {
    board.collides_active(&state.offset(-1, 0))
        && board.collides_active(&state.offset(1, 0))
        && board.collides_active(&state.offset(0, 1))
        && board.collides_active(&state.offset(0, -1))
}

fn t_corners(board: &Board, state: &PieceState) -> (u32, bool) {
    let cx = state.x + 1;
    let cy = state.y + 1;
    let corner = |dx: i8, dy: i8| board.occupied(cx + dx, cy + dy);
    let (north_west, north_east, south_east, south_west) =
        (corner(-1, 1), corner(1, 1), corner(1, -1), corner(-1, -1));
    let filled = u32::from(north_west)
        + u32::from(north_east)
        + u32::from(south_east)
        + u32::from(south_west);
    let facing = match state.rot {
        0 => north_west && north_east,
        1 => north_east && south_east,
        2 => south_east && south_west,
        _ => south_west && north_west,
    };
    (filled, facing)
}
