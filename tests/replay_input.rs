use a_engine::realtime::InputKey;
use a_engine::{Game, ReplayHandling, ReplayInput, ReplayKey, ReplayPieceStream};

#[test]
fn replay_piece_stream_shares_the_canonical_bag_order() {
    let seed = 362_042_356;
    let game = Game::new(seed);
    let mut replay = ReplayPieceStream::new(seed, false);

    assert_eq!(replay.current(), game.queue()[0]);
    replay.lock();
    assert_eq!(replay.current(), game.queue()[1]);

    replay.hold();
    let held_placement = replay.current();
    assert_eq!(held_placement, game.queue()[2]);
    assert!(replay.placement_used_hold());
    replay.lock();
    assert_eq!(replay.hold_piece(), Some(game.queue()[1]));
}

#[test]
fn replay_input_returns_an_engine_legal_final_placement() {
    let seed = 337_278_127;
    let mut replay = ReplayInput::new(seed, false, [0; 40], ReplayHandling::default(), true);
    replay.key_down(ReplayKey::RotateClockwise, 0);
    replay.key_down(ReplayKey::MoveLeft, 0);
    let placement = replay
        .key_down(ReplayKey::HardDrop, 1)
        .expect("hard drop locks one piece");

    let game = Game::new(seed);
    let candidates = game.legal_moves();
    assert!(
        candidates.iter().any(|candidate| {
            candidate.uses_hold() == placement.hold
                && candidate.placement().state == placement.state
                && candidate.placement().spin == placement.spin
        }),
        "replay placement {placement:?} is absent from {candidates:?}"
    );
    assert_eq!(replay.placements(), &[placement]);
}

#[test]
fn replay_input_hold_uses_the_same_piece_stream_without_python_rules() {
    let seed = 19;
    let game = Game::new(seed);
    let mut replay = ReplayInput::new(seed, false, [0; 40], ReplayHandling::default(), true);

    replay.key_down(ReplayKey::Hold, 0);
    let placement = replay
        .key_down(ReplayKey::HardDrop, 0)
        .expect("held replacement locks");

    assert!(placement.hold);
    assert_eq!(placement.state.piece, game.queue()[1]);

    let legal = game
        .legal_moves()
        .into_iter()
        .find(|mv| mv.uses_hold() && mv.placement().state == placement.state)
        .expect("held hard drop is legal");
    let path = a_engine::input_path(&game, legal).unwrap();
    assert_eq!(path.keys, [InputKey::Hold, InputKey::HardDrop]);
    assert_eq!(path.states, [game.queue()[1].spawn(), placement.state]);
}
