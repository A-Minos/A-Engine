use std::collections::HashSet;

use a_engine::{CellKindV2, Game, PublicObservationError, Time};

const ALL_HOLES: u16 = (1 << 10) - 1;
const ALL_PIECES: u8 = (1 << 7) - 1;

#[test]
fn public_observation_preserves_joint_bag_state() {
    let mut game = Game::new(362_042_356);

    let initial = game.public_state_v2().unwrap();
    assert_eq!(initial.queue.len(), 6);
    assert_eq!(initial.queue_bag_refs.len(), initial.queue.len());
    assert!(
        initial
            .queue_bag_refs
            .iter()
            .enumerate()
            .all(|(offset, reference)| reference.bag_id == 0 && reference.offset == offset as u8)
    );

    let visible_mask = initial
        .queue
        .iter()
        .fold(0_u8, |mask, piece| mask | (1 << piece.index()));
    assert_eq!(initial.bags[0].bag_id, 0);
    assert_eq!(initial.bags[0].remaining_mask, ALL_PIECES & !visible_mask);
    assert_eq!(initial.bags[0].remaining_mask.count_ones(), 1);
    assert_eq!(initial.next_unrevealed.bag_id, 0);
    assert_eq!(initial.next_unrevealed.offset, 6);

    let mv = game.legal_moves()[0];
    game.apply_move(mv, Time::from_logic_frame(1)).unwrap();
    let after = game.public_state_v2().unwrap();
    assert!(
        after
            .queue_bag_refs
            .iter()
            .enumerate()
            .all(|(offset, reference)| reference.bag_id == 0
                && reference.offset == (offset + 1) as u8)
    );
    assert_eq!(after.bags[0].remaining_mask, 0);
    assert_eq!(after.bags[1].remaining_mask, ALL_PIECES);
    assert_eq!(after.next_unrevealed.bag_id, 1);
    assert_eq!(after.next_unrevealed.offset, 0);
}

#[test]
fn public_observation_accepts_the_last_known_piece_before_a_belief_leaf() {
    let mut snapshot = Game::new(43).snapshot_v2();
    snapshot.queue.truncate(1);
    let partial = Game::from_snapshot_v2(snapshot).unwrap();

    let public = partial.public_state_v2().unwrap();
    assert_eq!(public.queue.len(), 1);
    assert_eq!(public.queue_bag_refs.len(), 1);

    let candidates = partial.placement_candidates(Time::ZERO).unwrap();
    assert!(!candidates.is_empty());
    assert!(candidates.iter().all(|candidate| {
        candidate
            .exact_transition()
            .is_some_and(|transition| transition.post.queue.is_empty())
    }));
    assert!(candidates.iter().all(|candidate| {
        candidate
            .exact_transition()
            .is_some_and(|transition| transition.public_post.is_none())
    }));
}

#[test]
fn public_observation_keeps_full_fifo_and_reveals_holes_only_on_entry() {
    let mut game = Game::new(337_278_127);
    game.receive_at(&[9, 2], Time::ZERO);

    let before = game.public_state_v2().unwrap();
    assert_eq!(before.pending.len(), 2);
    assert_eq!(before.pending[0].lines, 9);
    assert_eq!(before.pending[0].packet_id, 0);
    assert_eq!(before.pending[0].hole_mask, ALL_HOLES);
    assert_eq!(before.pending[0].revealed_at, None);
    assert_eq!(before.pending[1].lines, 2);
    assert_eq!(before.pending[1].packet_id, 1);
    assert_eq!(before.pending[1].hole_mask, ALL_HOLES);
    assert_eq!(before.pending[1].revealed_at, None);

    let now = Time::from_logic_frame(1);
    let mv = game.legal_moves()[0];
    game.apply_move(mv, now).unwrap();

    let after = game.public_state_v2().unwrap();
    assert_eq!(after.pending.len(), 2);
    assert_eq!(after.pending[0].lines, 1);
    assert_eq!(after.pending[0].packet_id, 0);
    assert_eq!(after.pending[0].hole_mask.count_ones(), 1);
    assert_eq!(after.pending[0].revealed_at, Some(now.ticks()));
    assert_eq!(after.pending[1].lines, 2);
    assert_eq!(after.pending[1].packet_id, 1);
    assert_eq!(after.pending[1].hole_mask, ALL_HOLES);
    assert_eq!(after.pending[1].revealed_at, None);
}

#[test]
fn overtaking_packet_keeps_its_identity_and_hole_across_restore() {
    let mut game = Game::new(42);
    game.receive_at(&[4], Time::from_logic_frame(10));
    game.receive_at(&[10], Time::ZERO);
    let mv = game.legal_moves()[0];
    game.apply_move(mv, Time::from_logic_frame(1)).unwrap();
    let public = game.public_state_v2().unwrap();
    assert_eq!(public.pending[0].packet_id, 1);
    assert_eq!(public.pending[0].lines, 2);
    assert_eq!(public.pending[0].hole_mask.count_ones(), 1);
    assert_eq!(public.pending[1].packet_id, 0);
    let canonical = Game::from_canonical_snapshot_v1(game.canonical_snapshot_v1()).unwrap();
    assert_eq!(canonical.pending(), game.pending());
    let branch = Game::from_offline_branch_public_v2(&public, 17).unwrap();
    assert_eq!(branch.pending(), game.pending());
}

#[test]
fn unresolved_public_hole_materializes_unknown_garbage_without_rng() {
    let mut canonical = Game::new(23);
    canonical.receive_at(&[4], Time::ZERO);
    let mut public = Game::from_snapshot_v2(canonical.snapshot_v2()).unwrap();
    let mv = public.legal_moves()[0];

    let result = public.apply_move(mv, Time::from_logic_frame(1)).unwrap();
    let snapshot = public.snapshot_v2();
    let grid = public.public_state_v2().unwrap().cell_grid_v2().unwrap();

    assert_eq!(result.garbage_in, 4);
    assert_eq!(snapshot.unknown_garbage_rows, 0b1111);
    assert_eq!(public.canonical_rng_draws(), (0, 0));
    assert!(
        grid.cells[..40]
            .iter()
            .all(|cell| *cell == CellKindV2::UnknownGarbage)
    );
}

#[test]
fn unknown_garbage_preserves_actions_as_belief_leaf_candidates() {
    let canonical = Game::new(29);
    let mut snapshot = canonical.snapshot_v2();
    snapshot.unknown_garbage_rows = 0b1111;
    let public = Game::from_snapshot_v2(snapshot).unwrap();

    let candidates = public.placement_candidates(Time::ZERO).unwrap();

    assert!(!candidates.is_empty());
    assert!(
        candidates
            .iter()
            .all(|candidate| candidate.is_belief_leaf())
    );
}

#[test]
fn symbolic_candidates_cover_every_two_row_hole_realization() {
    let mut belief_snapshot = Game::new(41).snapshot_v2();
    belief_snapshot.unknown_garbage_rows = (1 << 4) | (1 << 5);
    let belief = Game::from_snapshot_v2(belief_snapshot.clone()).unwrap();
    let action_key = |action: a_engine::Move| {
        let mut cells = action.placement.state.cells();
        cells.sort_unstable();
        (
            action.placement.state.piece,
            cells,
            action.placement.spin,
            action.hold,
        )
    };
    let conservative = belief
        .placement_candidates(Time::ZERO)
        .unwrap()
        .into_iter()
        .map(|candidate| action_key(candidate.action))
        .collect::<HashSet<_>>();
    let mut realizable = HashSet::new();

    for lower_hole in 0..10 {
        for upper_hole in 0..10 {
            let mut concrete = belief_snapshot.clone();
            concrete.unknown_garbage_rows = 0;
            for x in 0..10 {
                if x != lower_hole {
                    concrete.board[x] |= 1 << 4;
                }
                if x != upper_hole {
                    concrete.board[x] |= 1 << 5;
                }
            }
            let concrete = Game::from_snapshot_v2(concrete).unwrap();
            for action in concrete
                .legal_moves()
                .into_iter()
                .map(|legal| a_engine::Move {
                    placement: legal.placement(),
                    hold: legal.uses_hold(),
                })
            {
                realizable.insert(action_key(action));
                assert!(
                    conservative.contains(&action_key(action)),
                    "missing holes ({lower_hole}, {upper_hole}) action {action:?}"
                );
            }
        }
    }
    let fabricated = conservative.difference(&realizable).collect::<Vec<_>>();
    assert!(
        fabricated.is_empty(),
        "symbolic candidates fabricated {} placements absent from every hole realization; first={:?}",
        fabricated.len(),
        fabricated.first()
    );
}

#[test]
fn known_support_above_unknown_garbage_keeps_exact_consequences() {
    let mut snapshot = Game::new(37).snapshot_v2();
    snapshot.unknown_garbage_rows = 1;
    snapshot.board.fill(1 << 1);
    let public = Game::from_snapshot_v2(snapshot).unwrap();

    let candidates = public.placement_candidates(Time::ZERO).unwrap();

    assert!(!candidates.is_empty());
    assert!(
        candidates
            .iter()
            .all(|candidate| !candidate.is_belief_leaf())
    );
}

#[test]
fn preview_move_is_non_mutating_and_matches_apply_move() {
    let mut game = Game::new(19);
    for x in 0..10 {
        game.set_cell(x, 0, true);
    }
    let before = game.public_state_v2().unwrap();
    let mv = game.legal_moves()[0];
    let now = Time::from_logic_frame(3);

    let preview = game.preview_move(mv, now).unwrap();
    assert_eq!(game.public_state_v2().unwrap(), before);
    assert_eq!(preview.result.cleared_rows, 1);

    let applied = game.apply_move(mv, now).unwrap();
    assert_eq!(preview.result, applied);
    assert_eq!(preview.post, game.snapshot_v2());
    assert_eq!(preview.public_post, Some(game.public_state_v2().unwrap()));
    assert!(preview.same_canonical_transition(&preview));
}

#[test]
fn public_cell_grid_is_row_major_and_distinguishes_visible_semantics() {
    let mut public = Game::new(29).public_state_v2().unwrap();
    public.board[0] |= 1;
    public.board[1] |= 1 << 1;
    public.garbage[1] |= 1 << 1;

    let grid = public.cell_grid_v2().unwrap();

    assert_eq!(grid.width, 10);
    assert_eq!(grid.height, 40);
    assert_eq!(grid.cells.len(), 400);
    assert_eq!(grid.cells[0], CellKindV2::Locked);
    assert_eq!(grid.cells[10 + 1], CellKindV2::Garbage);
    for (x, y) in public.active.cells() {
        assert_eq!(
            grid.cells[y as usize * grid.width as usize + x as usize],
            CellKindV2::Active
        );
    }
}

#[test]
fn public_cell_grid_rejects_garbage_outside_occupancy() {
    let mut public = Game::new(31).public_state_v2().unwrap();
    public.garbage[2] |= 1 << 3;

    assert_eq!(
        public.cell_grid_v2(),
        Err(PublicObservationError::GarbageOutsideBoard { x: 2, rows: 1 << 3 })
    );
}

#[test]
fn public_cell_grid_rejects_live_active_overlap() {
    let mut public = Game::new(37).public_state_v2().unwrap();
    let (x, y) = public.active.cells()[0];
    public.board[x as usize] |= 1 << y;

    assert_eq!(
        public.cell_grid_v2(),
        Err(PublicObservationError::ActiveOverlapsBoard { x, y })
    );
}

#[test]
fn public_cell_grid_uses_terminal_board_without_overlapping_active_piece() {
    let mut public = Game::new(41).public_state_v2().unwrap();
    let (x, y) = public.active.cells()[0];
    public.board[x as usize] |= 1 << y;
    public.dead = true;

    let grid = public.cell_grid_v2().unwrap();

    assert_eq!(
        grid.cells[y as usize * grid.width as usize + x as usize],
        CellKindV2::Locked
    );
    assert!(!grid.cells.contains(&CellKindV2::Active));
}

#[test]
fn placement_candidates_are_complete_and_do_not_consume_hidden_state() {
    let game = Game::new(43).observable_snapshot();
    let before = game.snapshot_v2();
    let expected = game
        .legal_moves()
        .into_iter()
        .map(|mv| a_engine::Move {
            placement: mv.placement(),
            hold: mv.uses_hold(),
        })
        .collect::<Vec<_>>();

    let candidates = game.placement_candidates(Time::ZERO).unwrap();

    assert_eq!(
        candidates
            .iter()
            .map(|candidate| candidate.action)
            .collect::<Vec<_>>(),
        expected
    );
    assert!(candidates.iter().all(|candidate| {
        candidate.equivalence_key()
            == candidate
                .exact_transition()
                .map(|transition| transition.equivalence_key())
    }));
    assert_eq!(game.snapshot_v2(), before);
}
