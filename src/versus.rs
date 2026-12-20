//! Canonical two-player settlement with Zero Passthrough.
//!
//! Scheduling is deliberately external. The caller supplies the absolute
//! lock frame and whichever players lock on it; simultaneous attacks are
//! cross-cancelled before either side receives garbage.

use crate::attack::Outcome;
use crate::game::{Game, LegalMove, MoveError, PlaceResult};
use crate::movegen::Placement;
use crate::time::Time;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Winner {
    P1,
    P2,
    Draw,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Move {
    pub placement: Placement,
    pub hold: bool,
}

#[derive(Clone)]
pub struct Match {
    pub p1: Game,
    pub p2: Game,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SettlementError {
    side: usize,
    source: MoveError,
}

impl SettlementError {
    pub fn side(self) -> usize {
        self.side
    }

    pub fn source(self) -> MoveError {
        self.source
    }
}

impl Match {
    pub fn new(seed: u64) -> Self {
        Self {
            p1: Game::new(seed),
            p2: Game::new(seed),
        }
    }

    pub fn settle(&mut self, time: Time, moves: [Option<Move>; 2]) -> [Option<PlaceResult>; 2] {
        let resolve = |game: &Game, mv: Move| {
            game.resolve_move(mv.placement, mv.hold)
                .expect("move must be legal for the current game state")
        };
        let legal = [
            moves[0].map(|mv| resolve(&self.p1, mv)),
            moves[1].map(|mv| resolve(&self.p2, mv)),
        ];
        self.settle_legal(time, legal)
            .expect("resolved moves must remain legal during settlement")
    }

    pub fn settle_legal(
        &mut self,
        time: Time,
        moves: [Option<LegalMove>; 2],
    ) -> Result<[Option<PlaceResult>; 2], SettlementError> {
        for (side, mv) in moves.iter().enumerate() {
            let Some(mv) = *mv else { continue };
            let game = if side == 0 { &self.p1 } else { &self.p2 };
            game.validate_move(mv, time)
                .map_err(|source| SettlementError { side, source })?;
        }

        let mut next = self.clone();
        let mut outgoing = [Outcome::default(), Outcome::default()];
        let mut results: [Option<PlaceResult>; 2] = [None, None];
        for (side, mv) in moves.iter().enumerate() {
            let Some(mv) = *mv else { continue };
            let game = if side == 0 {
                &mut next.p1
            } else {
                &mut next.p2
            };
            let result = game
                .apply_move(mv, time)
                .map_err(|source| SettlementError { side, source })?;
            outgoing[side] = result.outcome.clone();
            results[side] = Some(result);
        }

        let mutual = outgoing[0].total.min(outgoing[1].total);
        if mutual > 0 {
            for attack in &mut outgoing {
                drain_packets(attack, mutual);
            }
        }
        next.p2.receive(&outgoing[0].packets, time);
        next.p1.receive(&outgoing[1].packets, time);
        *self = next;
        Ok(results)
    }

    pub fn winner(&self) -> Option<Winner> {
        match (self.p1.is_dead(), self.p2.is_dead()) {
            (true, true) => Some(Winner::Draw),
            (true, false) => Some(Winner::P2),
            (false, true) => Some(Winner::P1),
            (false, false) => None,
        }
    }
}

fn drain_packets(outcome: &mut Outcome, mut amount: u32) {
    while amount > 0 && !outcome.packets.is_empty() {
        let take = amount.min(outcome.packets[0]);
        outcome.packets[0] -= take;
        amount -= take;
        if outcome.packets[0] == 0 {
            outcome.packets.remove(0);
        }
    }
    outcome.total = outcome.packets.iter().sum();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::movegen::placements;
    use crate::piece::Piece;
    use crate::rules::GARBAGE_TRAVEL;
    use crate::time::{Duration, Time};

    fn any_move(game: &Game) -> Move {
        Move {
            placement: game.legal_moves()[0].placement(),
            hold: false,
        }
    }

    fn arm_double(game: &mut Game) {
        for x in 0..10 {
            if x != 4 && x != 5 {
                game.board.cols[x] = 0b11;
            }
        }
        game.board.cols[0] |= 1 << 2;
        game.queue[0] = Piece::O;
        game.active = Piece::O.spawn();
    }

    fn double_move(game: &Game) -> Move {
        Move {
            placement: placements(&game.board, Piece::O)
                .into_iter()
                .find(|placement| {
                    let mut board = game.board.clone();
                    board.lock(&placement.state);
                    board.clear_lines().0 == 2
                })
                .expect("a double-clearing O placement exists"),
            hold: false,
        }
    }

    #[test]
    fn players_share_the_round_piece_stream() {
        let game = Match::new(0x1234_5678);
        assert_eq!(
            game.p1.public_state_v2().unwrap(),
            game.p2.public_state_v2().unwrap()
        );
    }

    #[test]
    fn attack_sent_this_frame_keeps_full_travel_time() {
        let mut game = Match::new(1);
        arm_double(&mut game.p1);
        let time = Time::ZERO + Duration::from_millis(100);

        game.settle(
            time,
            [Some(double_move(&game.p1)), Some(any_move(&game.p2))],
        );

        let packet = game.p2.pending().first().expect("P2 received the attack");
        assert_eq!(packet.arrives_at, time + GARBAGE_TRAVEL);
    }

    #[test]
    fn same_frame_attacks_cancel_symmetrically() {
        let mut game = Match::new(2);
        arm_double(&mut game.p1);
        arm_double(&mut game.p2);
        let p1 = game
            .p1
            .resolve_move(double_move(&game.p1).placement, false)
            .unwrap();
        let p2 = game
            .p2
            .resolve_move(double_move(&game.p2).placement, false)
            .unwrap();

        game.settle_legal(Time::from_millis(100), [Some(p1), Some(p2)])
            .unwrap();

        assert_eq!(game.p1.pending_total(), 0);
        assert_eq!(game.p2.pending_total(), 0);
        assert_eq!(game.p1.sent_total(), game.p2.sent_total());
    }

    #[test]
    fn legal_settlement_rejects_stale_tokens_atomically() {
        let mut game = Match::new(4);
        let outsider = Game::new(5).legal_moves()[0];
        let p2 = game.p2.legal_moves()[0];

        let error = game
            .settle_legal(Time::from_millis(100), [Some(outsider), Some(p2)])
            .unwrap_err();

        assert_eq!(error.side(), 0);
        assert_eq!(error.source(), MoveError::Stale);
        assert_eq!(game.p1.pieces_placed(), 0);
        assert_eq!(game.p2.pieces_placed(), 0);
    }
    #[test]
    fn unresolved_public_belief_settles_to_an_unknown_garbage_marker() {
        let mut canonical = Match::new(6);
        canonical.p1.receive(&[1], Time::ZERO);
        let mut public = Match {
            p1: canonical.p1.observable_snapshot(),
            p2: canonical.p2.observable_snapshot(),
        };
        let p1 = public.p1.legal_moves()[0];
        let p2 = public.p2.legal_moves()[0];

        let results = public
            .settle_legal(Time::ZERO + GARBAGE_TRAVEL, [Some(p1), Some(p2)])
            .unwrap();

        assert_eq!(results[0].as_ref().unwrap().garbage_in, 1);
        assert_eq!(public.p1.snapshot_v2().unknown_garbage_rows, 1);
        assert_eq!(public.p2.snapshot_v2().unknown_garbage_rows, 0);
        assert_eq!(public.p1.pieces_placed(), 1);
        assert_eq!(public.p2.pieces_placed(), 1);
    }

    #[test]
    fn same_frame_settlement_is_slot_symmetric() {
        let outcome = |swap: bool| {
            let mut game = Match::new(3);
            arm_double(&mut game.p1);
            arm_double(&mut game.p2);
            let (a, b) = (double_move(&game.p1), double_move(&game.p2));
            game.settle(
                Time::from_millis(100),
                if swap {
                    [Some(b), Some(a)]
                } else {
                    [Some(a), Some(b)]
                },
            );
            (
                game.p1.pending_total(),
                game.p2.pending_total(),
                game.p1.sent_total(),
                game.p2.sent_total(),
            )
        };

        assert_eq!(outcome(false), outcome(true));
    }
}
