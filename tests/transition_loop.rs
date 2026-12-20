use a_engine::{Game, Piece, Time};

#[test]
fn seeded_empty_game_legal_loop_reaches_t_in_current_and_hold() {
    // This seed starts with T,L,I,J,S,O,Z,T,... under the canonical
    // Park-Miller 7-bag stream. The board is empty; the queue is not empty.
    let mut game = Game::new(71);
    assert_eq!(game.board().cols, [0; 10]);
    assert_eq!(game.queue().len(), 6);
    assert_eq!(game.current(), Piece::T);
    assert_eq!(game.hold(), None);

    // The first lock holds T and places the visible replacement L.
    let first = game
        .legal_moves()
        .into_iter()
        .find(|mv| mv.uses_hold())
        .expect("an empty board has a legal hold placement");
    assert_eq!(first.placement().state.piece, Piece::L);
    game.apply_move(first, Time::from_logic_frame(1))
        .expect("first lock");

    // Always obtain a fresh capability after each lock. Five no-hold locks
    // advance from L through I,J,S,O,Z, exposing T while retaining T.
    for frame in 2..=6 {
        let move_token = game
            .legal_moves()
            .into_iter()
            .find(|mv| !mv.uses_hold())
            .expect("an empty-board transition has a no-hold placement");
        game.apply_move(move_token, Time::from_logic_frame(frame))
            .expect("legal lock");
    }

    assert_eq!(game.current(), Piece::T);
    assert_eq!(game.hold(), Some(Piece::T));
    assert_eq!(game.pieces_placed(), 6);
    assert!(!game.is_dead());
}
