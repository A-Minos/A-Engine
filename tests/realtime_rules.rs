use a_engine::realtime::{
    Handling, InputEvent, InputKey, KeyChargeSnapshotV2, KeyEdge, RealtimeGame, RuntimeEvent,
};
use a_engine::{Piece, PieceState, Spin, Time};
use serde::Deserialize;

// Captured official build 20260807T123002, unchanged game core in a headless VM.
// RULES_AUDIT.md and full differential inputs/traces live in
// ~/teronya-training/realtime-rules-20261019/; CI needs only these fixed expectations.
#[derive(Deserialize)]
struct Fixture {
    #[serde(rename = "sourceHash")]
    source_hash: String,
    cases: Vec<Scenario>,
}

#[derive(Deserialize)]
struct Scenario {
    name: String,
    board: [u64; 10],
    pose: PieceState,
    handling: Handling,
    gravity: f64,
    hold: Option<Piece>,
    #[serde(default, rename = "totalRotations")]
    total_rotations: u64,
    events: Vec<Step>,
    checks: Vec<Expected>,
}

#[derive(Deserialize)]
struct Step {
    at: u64,
    key: Option<InputKey>,
    edge: Option<KeyEdge>,
}

#[derive(Deserialize)]
struct Expected {
    index: usize,
    pose: PieceState,
    #[serde(rename = "rawY")]
    raw_y: f64,
    lockresets: u8,
    rotresets: u8,
    #[serde(rename = "totalRotations")]
    total_rotations: u64,
    #[serde(rename = "lockingTicks")]
    locking_ticks: f64,
    hy: i8,
    #[serde(rename = "safeLock")]
    safe_lock: u8,
    left: ExpectedCharge,
    right: ExpectedCharge,
    locks: Vec<ExpectedLock>,
}

#[derive(Deserialize)]
struct ExpectedCharge {
    held: bool,
    das_ticks: f64,
    arr_ticks: f64,
}

#[derive(Deserialize)]
struct ExpectedLock {
    at: u64,
    pose: PieceState,
    spin: String,
}

fn origin(piece: Piece) -> f64 {
    if piece == Piece::I { 37.0 } else { 38.0 }
}

fn assert_close(actual: f64, expected: f64, context: &str) {
    assert!(
        (actual - expected).abs() < 1e-8,
        "{context}: {actual} != {expected}"
    );
}

// Captured with the same official core as the fixture below, TL gmargin=7200,
// gincrease=0.0035. The frame loop increments g *after* Fall and Next.
#[test]
fn league_gravity_advances_once_per_completed_frame() {
    let mut snapshot = RealtimeGame::new(71, Handling::default())
        .unwrap()
        .snapshot();
    snapshot.now = Time::from_logic_frame(7199);
    let mut game = RealtimeGame::restore(snapshot).unwrap();
    let mut split = game.clone();
    let mut swap = game.clone();
    for (frame, g, y) in [
        (7200, 0.02, 17.98),
        (7201, 0.020058333333333334, 18.000001),
        (7202, 0.020116666666666668, 18.020059),
        (7203, 0.020175000000000002, 18.040176),
    ] {
        let at = Time::from_logic_frame(frame);
        game.advance_to(at).unwrap();
        assert_eq!(game.snapshot().gravity, g);
        assert_eq!(game.snapshot().falling_y, Some(y));
        split.advance_to(at).unwrap();
        split.advance_to(at).unwrap();
        split
            .advance_to(Time::from_frame_subframe(frame, 3))
            .unwrap();
        assert_eq!(split.snapshot().gravity, g);
        split = RealtimeGame::restore(split.snapshot()).unwrap();
    }
    game.advance_to(Time::from_logic_frame(7207)).unwrap();
    assert_eq!(game.snapshot().gravity, 0.020408333333333337);
    assert_eq!(game.snapshot().falling_y, Some(18.121226));

    // Hold resets the falling pose, but gravity belongs to the round.
    swap.input(InputEvent {
        at: Time::from_logic_frame(7201),
        key: InputKey::Hold,
        edge: KeyEdge::Down,
    })
    .unwrap();
    assert!(swap.game().hold_used());
    swap.advance_to(Time::from_logic_frame(7202)).unwrap();
    assert_eq!(swap.snapshot().falling_y, Some(17.980058));
    assert_eq!(swap.snapshot().gravity, 0.020116666666666668);
}

#[test]
fn league_long_round_official_falls_and_hard_drop() {
    for (soft, trace) in [
        (
            false,
            &[
                18.4, 18.840058, 19.280175, 19.72035, 20.160583, 20.600875, 21.041225, 21.481633,
            ][..],
        ),
        (true, &[20.6, 23.24035, 25.88105, 28.5221][..]),
    ] {
        let mut snapshot = RealtimeGame::new(71, Handling::default())
            .unwrap()
            .snapshot();
        snapshot.now = Time::from_logic_frame(14400);
        snapshot.gravity = 0.4399999999999588;
        let mut game = RealtimeGame::restore(snapshot).unwrap();
        if soft {
            game.input(InputEvent {
                at: game.now(),
                key: InputKey::SoftDrop,
                edge: KeyEdge::Down,
            })
            .unwrap();
        }
        for (i, &expected) in trace.iter().enumerate() {
            game.advance_to(Time::from_logic_frame(14401 + i as u64))
                .unwrap();
            assert_eq!(game.snapshot().falling_y, Some(expected));
        }
        let at = game.now();
        let events = game
            .input(InputEvent {
                at,
                key: InputKey::HardDrop,
                edge: KeyEdge::Down,
            })
            .unwrap();
        assert!(matches!(events.as_slice(),
            [RuntimeEvent::Locked { at: t, placement, .. }]
            if *t == at && placement.state == Piece::T.spawn().offset(0, -21)
                && placement.spin == Spin::None
        ));
        assert_eq!(
            game.snapshot().gravity,
            if soft {
                0.4402333333332921
            } else {
                0.44046666666662543
            }
        );
        assert_eq!(game.snapshot().falling_y, Some(17.96));
    }
}

fn pocket_start(piece: Piece) -> a_engine::realtime::RealtimeSnapshotV2 {
    let mut snapshot = RealtimeGame::new(
        60,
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
    state.active = piece.spawn();
    state.queue[0] = piece;
    snapshot.lowest_y = state.active.y;
    snapshot
}

#[test]
fn first_locks_can_hold_the_last_queued_piece_without_consuming_the_bag() {
    for empty_bag in [false, true] {
        let mut s = pocket_start(Piece::T);
        s.game.observable.hold = None;
        s.game.observable.queue.truncate(1);
        if empty_bag {
            s.game.bag_remaining.clear();
        }
        let game = RealtimeGame::restore(s).unwrap();
        let mut swapped = game.clone();
        swapped
            .input(InputEvent {
                at: Time::ZERO,
                key: InputKey::Hold,
                edge: KeyEdge::Down,
            })
            .unwrap();
        let replacement = swapped.game().active().piece;
        let before = game.snapshot();
        let locks = game.first_locks_until(Time::ZERO);
        assert_eq!(game.snapshot(), before);
        assert!(
            locks
                .iter()
                .any(|l| l.used_hold && l.state.piece == replacement)
        );
        assert_eq!(game.game().hold_piece_opt(), Some(replacement));
        assert_eq!(game.game().observable_snapshot().hold_piece_opt(), None);
    }
}

#[test]
fn first_locks_use_the_actual_soft_drop_multiplier_and_both_branches() {
    // Two rows of width at the exit, six rows below the start. From
    // phase .96, two beats at SDF 6 cover at most .96+2*(1.65+.30)
    // rows. SDF 20 gives .96+2*(1.65+1), while infinity skips the exit.
    // Recharging through the opening must also work when a restored
    // lifetime turn counter has already saturated.
    for (sdf, beats, total) in [(6., 3, 0), (6., 3, u64::MAX), (20., 2, 0), (41., 4, 0)] {
        let mut s = pocket_start(Piece::O);
        s.total_rotations = total;
        s.handling.sdf = sdf;
        s.handling.may_20g = false;
        s.game.observable.hold = Some(Piece::O);
        let wall = (1 << 23) - 1;
        s.game.observable.board[3] = wall;
        s.game.observable.board[6] = wall ^ (3 << 15);
        s.game.observable.board[7] = wall;
        let g = RealtimeGame::restore(s).unwrap();
        let end = Time::from_frame_subframe(0, beats);
        let target = Piece::O.spawn().offset(1, -6);
        assert_eq!(
            g.first_locks_until(Time::from_frame_subframe(0, beats - 1))
                .len(),
            2
        );
        let locks = g.first_locks();
        assert_eq!(locks.len(), 4);
        for hold in [false, true] {
            let lock = locks
                .iter()
                .find(|l| l.used_hold == hold && l.state.cells() == target.cells())
                .unwrap();
            assert_eq!((lock.at, lock.spin), (end, Spin::None));
            let mut trial = g.clone();
            let events = lock
                .inputs
                .iter()
                .flat_map(|&e| trial.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(
                matches!(&events[..],[RuntimeEvent::Locked{at,placement,used_hold,..}]
                if *at==end && *used_hold==hold && placement.state==lock.state && placement.spin==Spin::None)
            );
        }
    }
}

#[test]
fn the_active_t_can_reopen_the_hold_pocket_one_cut_after_unlock() {
    let mut s = pocket_start(Piece::T);
    s.game.observable.board = [15, 7, 4, 0, 0, 2, 3, 1, 27, 15];
    s.game.observable.active.x = 7;
    s.game.observable.hold = Some(Piece::T);
    s.handling = Handling {
        sdf: 39.,
        ..Handling::default()
    };
    s.now = Time::from_ticks(360035);
    s.gravity = 8.499941666666667;
    s.falling_y = Some(18.);
    s.lowest_y = 0;
    s.locking = Some(29.81);
    s.lock_resets = 14;
    s.rotation_resets = 31;
    s.total_rotations = 31;
    s.safe_lock_steps = 7;
    let game = RealtimeGame::restore(s).unwrap();

    // At 8.5 G and 33 turns, the span .3 -> .4 overruns the last
    // row at x=2. The span .4 -> .5 leaves time to shift right.
    let target = PieceState {
        y: -1,
        ..Piece::T.spawn()
    };
    let arrivals = |end| {
        let mut hits = Vec::new();
        for lock in game.first_locks_until(Time::from_ticks(end)) {
            if lock.state != target || lock.spin != Spin::None {
                continue;
            }
            let mut trial = game.clone();
            let events = lock
                .inputs
                .into_iter()
                .flat_map(|e| trial.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(
                matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold, .. }]
                if *at == lock.at && *used_hold == lock.used_hold
                    && placement.state == target && placement.spin == Spin::None)
            );
            hits.push((lock.at.ticks(), lock.used_hold));
        }
        hits.sort_unstable();
        hits
    };
    assert_eq!(arrivals(360074), [(360050, true)]);
    assert_eq!(arrivals(360075), [(360050, true), (360075, false)]);
}

#[test]
fn a_wall_kick_from_an_integer_tests_the_reset_height() {
    // Official core: the T starts against the left wall. The first kick
    // uses 37.1, one row below 37. With the third corner filled the
    // candidate at 37 is blocked, so even an immune T needs the next kick.
    for (corner, total, raw, y, spin) in [
        (1, 30, 37.1, 0, Spin::None),
        (1, 31, 37., 1, Spin::None),
        (5, 30, 37.1, 0, Spin::Full),
        (5, 31, 38., 0, Spin::Full),
    ] {
        let mut s = pocket_start(Piece::T);
        s.handling = Handling::default();
        s.game.observable.hold_used = true;
        s.game.observable.board = [1, 0, corner, 0, 0, 0, 0, 0, 0, 0];
        s.game.observable.active = PieceState {
            piece: Piece::T,
            x: -1,
            y: 1,
            rot: 1,
        };
        s.lowest_y = 1;
        s.falling_y = Some(37.);
        s.grounded = true;
        s.total_rotations = total;
        let mut g = RealtimeGame::restore(s).unwrap();
        let target = PieceState {
            piece: Piece::T,
            x: 0,
            y,
            rot: 2,
        };
        let locks = g.first_locks_until(Time::ZERO);
        g.input(InputEvent {
            at: Time::ZERO,
            key: InputKey::RotateCw,
            edge: KeyEdge::Down,
        })
        .unwrap();
        let after = g.snapshot();
        assert_eq!(
            (g.game().active(), after.falling_y, after.spin),
            (target, Some(raw), spin)
        );
        assert_eq!((after.lowest_y, after.lock_resets), (1, 1));
        let mut replay = RealtimeGame::restore(after).unwrap();
        let events = replay
            .input(InputEvent {
                at: Time::ZERO,
                key: InputKey::HardDrop,
                edge: KeyEdge::Down,
            })
            .unwrap();
        assert!(
            matches!(&events[..], [RuntimeEvent::Locked { placement, .. }]
            if placement.state == target && placement.spin == spin)
        );
        assert!(
            locks
                .iter()
                .any(|l| l.state == target && l.spin == spin && l.used_hold)
        );
    }
}

#[test]
fn a_restored_boost_can_still_reset_phase_on_a_wall_kick() {
    // Two 2.65-row beats from .7 reach an integer. The kick into the
    // shaft restarts at .1, enough for the last three beats. Without
    // that reset, .7 + 5 * 2.65 = 13.95 cannot cross all fourteen rows.
    for (total, tick) in [(11, 25), (31, 30)] {
        let mut s = pocket_start(Piece::T);
        s.game.observable.hold_used = true;
        s.game.observable.board = [0, 0, 0, 0, 0, 0, 0, 127, 127, 63];
        s.handling.sdf = 20.;
        s.falling_y = Some(17.7);
        s.lowest_y = 16;
        s.lock_resets = 6;
        s.rotation_resets = 48;
        s.total_rotations = total;
        let g = RealtimeGame::restore(s).unwrap();
        let target = PieceState {
            piece: Piece::T,
            x: 8,
            y: 6,
            rot: 3,
        };
        let at = Time::from_ticks(tick);
        for menu in [g.first_locks_until(at), g.first_locks()] {
            let lock = menu
                .iter()
                .find(|l| l.state == target && l.spin == Spin::Mini)
                .unwrap();
            assert_eq!(lock.at, at);
            let mut replay = g.clone();
            let events = lock
                .inputs
                .iter()
                .flat_map(|&e| replay.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(
                matches!(&events[..], [RuntimeEvent::Locked { at: time, placement, .. }]
                if *time == at && placement.state == target && placement.spin == Spin::Mini)
            );
        }
    }
}

#[test]
fn a_later_20g_crossing_does_not_enable_slams_on_the_first_cut() {
    let mut s = pocket_start(Piece::T);
    s.game.observable.hold_used = true;
    s.game.observable.board = [8, 6, 4, 0, 0, 2, 0, 0, 16, 0];
    s.handling.sdf = 7.;
    s.now = Time::from_frame_subframe(7200, 3);
    s.gravity = 20. / 7. - 0.00004;
    s.falling_y = Some(18.);
    s.safe_lock_steps = 3;
    s.lowest_y = 0;
    s.lock_resets = 15;
    s.rotation_resets = 63;
    s.total_rotations = 31;
    let mut game = RealtimeGame::restore(s).unwrap();

    // The right pocket opens before the frame boundary. Reusing the
    // next frame's gravity would allow a sideways slam on the first tap.
    let target = PieceState {
        piece: Piece::T,
        rot: 3,
        x: 8,
        y: 4,
    };
    let lock = game
        .first_locks_until(Time::from_frame_subframe(7201, 1))
        .into_iter()
        .find(|l| l.state == target && l.spin == Spin::Mini)
        .unwrap();
    assert_eq!(lock.at, Time::from_frame_subframe(7200, 9));
    let events = lock
        .inputs
        .into_iter()
        .flat_map(|e| game.input(e).unwrap())
        .collect::<Vec<_>>();
    assert!(
        matches!(&events[..], [RuntimeEvent::Locked { at, placement, .. }]
        if *at == lock.at && placement.state == target && placement.spin == Spin::Mini)
    );
}

#[test]
fn hold_before_natural_20g_keeps_the_airborne_entry() {
    let mut s = pocket_start(Piece::J);
    s.handling = Handling::default();
    s.game.observable.hold = Some(Piece::T);
    s.game.observable.board[7] = 1 << 17;
    s.game.observable.board[9] = (1 << 17) | (1 << 19);
    s.now = Time::from_frame_subframe(7200, 9);
    s.gravity = 19.99996;
    s.safe_lock_steps = 3;
    let mut game = RealtimeGame::restore(s).unwrap();

    // Hold can still enter in the air. After the first wait,
    // crossing 20G forces the last shift down onto the ledge.
    let end = Time::from_frame_subframe(7201, 1);
    let target = PieceState {
        piece: Piece::T,
        rot: 3,
        x: 7,
        y: 17,
    };
    let lock = game
        .first_locks_until(end)
        .into_iter()
        .find(|l| l.used_hold && l.state == target && l.spin == Spin::None)
        .unwrap();
    assert_eq!(lock.at, end);
    let events = lock
        .inputs
        .into_iter()
        .flat_map(|e| game.input(e).unwrap())
        .collect::<Vec<_>>();
    assert!(
        matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
        if *at == end && placement.state == target && placement.spin == Spin::None)
    );
}

#[test]
fn first_locks_preserve_all_first_cuts_when_das_can_beat_a_natural_lock() {
    // The snapshot falls between two replay cuts. At tick 45 DAS has
    // not fired yet. Waiting until the frame boundary shifts once before
    // the forced lock. Releasing keys at tick 42 would lose that outcome.
    let mut s = pocket_start(Piece::O);
    s.now = Time::from_ticks(42);
    s.game.observable.active = Piece::O.spawn().offset(0, -21);
    s.lowest_y = -1;
    s.falling_y = Some(38.96);
    s.grounded = true;
    s.lock_resets = 15;
    s.safe_lock_steps = 7;
    s.handling.das = 1.;
    s.handling.arr = 0.1;
    s.left.held = true;
    s.left.das = Some(0.9);
    s.left.arr = Some(0.1);
    s.last_horizontal = Some(InputKey::MoveLeft);
    let g = RealtimeGame::restore(s).unwrap();
    assert!(g.first_locks_until(Time::from_ticks(44)).is_empty());
    let mut actual = Vec::new();
    for l in g.first_locks() {
        let mut trial = g.clone();
        for e in l.inputs {
            assert!(e.at.ticks().is_multiple_of(5));
            for result in trial.input(e).unwrap() {
                if let RuntimeEvent::Locked {
                    at,
                    placement,
                    used_hold,
                    ..
                } = result
                {
                    assert_eq!(
                        (at, placement.state, used_hold),
                        (l.at, l.state, l.used_hold)
                    );
                    actual.push((at.ticks(), placement.state.x, used_hold));
                }
            }
        }
    }
    actual.sort_unstable();
    assert_eq!(actual, [(45, 3, false), (50, 2, false)]);
}

#[test]
fn crossing_an_entire_window_leaves_no_later_exit() {
    // The only opening is exactly one row down. At 10.4G the first
    // positive cut reaches an integer, which the client nudges into the
    // next row. No later cut or in-place O rotation can get back up.
    for (gravity, expected) in [(10.39, 2), (10.4, 1), (19., 1), (20., 1)] {
        let mut s = pocket_start(Piece::O);
        s.handling = Handling::default();
        s.gravity = gravity;
        s.game.observable.hold_used = true;
        let wall = (1 << 24) - 1;
        let board = &mut s.game.observable.board;
        board[3] = wall;
        board[7] = wall;
        board[6] = wall ^ (3 << 20);
        board[4] = 1 << 18;
        let g = RealtimeGame::restore(s).unwrap();
        assert_eq!(g.game().legal_moves().len(), 2);
        let result = g.first_locks();
        assert_eq!(result.len(), expected);
        assert!(result.iter().any(|l| l.state.x == 3 && l.at == Time::ZERO));
        assert_eq!(
            result.iter().any(|l| l.state.x == 4 && l.at.ticks() == 5),
            gravity < 10.4
        );
    }
}

#[test]
fn a_shaft_opening_inside_the_window_keeps_its_first_cut() {
    let mut s = pocket_start(Piece::O);
    s.game.observable.hold_used = true;
    s.falling_y = Some(18.);
    let wall = (1 << 23) - 1;
    s.game.observable.board[3] = wall;
    s.game.observable.board[6] = wall ^ (3 << 13);
    s.game.observable.board[7] = wall;
    let g = RealtimeGame::restore(s).unwrap();

    // The opening needs raw height > 25. Even with rounding, four fully
    // charged beats fall short of seven rows; infinite soft drop skips the gap.
    // With 58 turns a single five-beat flight travels 7.01 rows.
    assert_eq!(g.first_locks_until(Time::from_ticks(24)).len(), 1);
    for end in [25, 30] {
        let locks = g.first_locks_until(Time::from_ticks(end));
        let exit = locks.iter().find(|l| l.state.x == 4).unwrap();
        assert_eq!((exit.at.ticks(), exit.state.y), (25, 12));
        let mut replay = g.clone();
        let events = exit
            .inputs
            .iter()
            .flat_map(|&e| replay.input(e).unwrap())
            .collect::<Vec<_>>();
        assert!(
            matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
            if *at == exit.at && placement.state == exit.state && placement.spin == Spin::None)
        );
    }
}

#[test]
fn a_square_needs_six_free_beats_to_enter_the_two_row_gap() {
    let mut s = pocket_start(Piece::O);
    s.game.observable.hold_used = true;
    s.game.observable.board = [4097, 399, 889, 2016, 1280, 1542, 3, 67, 513, 1];
    s.handling.safelock = true;
    s.safe_lock_steps = 5;
    s.gravity = 18.;
    s.lowest_y = -1;
    s.lock_resets = 13;
    s.locking = Some(29.9);
    s.rotation_resets = 51;
    s.total_rotations = 60;

    // At 2.85 rows per beat the first five flights can spend .75
    // of phase. The sixth must stop at y=0, one row above support.
    // A frame ending on the first beat adds 6 microcells to each
    // of the five remaining steps through these shafts.
    for (now, height, expected) in [
        (0, 17.899999, Some(30)),
        (0, 17.9, None),
        (365645, 17.899969, Some(30)),
        (365645, 17.899970, None),
    ] {
        s.now = Time::from_ticks(now);
        s.falling_y = Some(height);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let exit = game
            .first_locks()
            .into_iter()
            .find(|l| l.state.x == 1 && l.state.y == 0);
        assert_eq!(exit.map(|l| (l.at - s.now).ticks()), expected, "{height}");
    }
}

#[test]
fn a_new_low_clears_pressure_but_can_still_expire_the_timer() {
    // One clear row. SDF 20 spends exactly that row, with no excess
    // to advance the lock timer. A faster drop can use the old timer
    // unless a tap cleared it. The 14th reset clears it; the 15th does not.
    for (sdf, low, turns, resets, tick) in [
        (20., 20, 30, 13, 10),
        (21., 20, 30, 13, 5),
        (20., 20, 31, 13, 5),
        (20., 20, 30, 14, 5),
        (20., 19, 30, 13, 5),
    ] {
        let mut s = pocket_start(Piece::O);
        s.game.observable.hold_used = true;
        let wall = (1 << 23) - 1;
        s.game.observable.board[3] = wall;
        s.game.observable.board[4] = 1 << 19;
        s.game.observable.board[6] = wall;
        s.handling.sdf = sdf;
        s.handling.safelock = true;
        s.safe_lock_steps = 2;
        s.lowest_y = low;
        s.rotation_resets = turns;
        s.total_rotations = turns.into();
        s.lock_resets = resets;
        s.locking = Some(30.);
        let mut g = RealtimeGame::restore(s).unwrap();
        let locks = g.first_locks_until(Time::from_ticks(10));
        assert_eq!(locks.len(), 1);
        let lock = &locks[0];
        assert_eq!((lock.at.ticks(), lock.state.y), (tick, 19));
        let events = lock
            .inputs
            .iter()
            .flat_map(|&e| g.input(e).unwrap())
            .collect::<Vec<_>>();
        assert!(
            matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
            if *at == lock.at && placement.state == lock.state && placement.spin == Spin::None)
        );
    }
}

#[test]
fn a_half_microcell_tie_can_open_the_right_hand_pocket() {
    let mut s = pocket_start(Piece::J);
    s.game.observable.hold_used = true;
    s.game.observable.active = Piece::J.spawn().offset(3, 13);
    let board = &mut s.game.observable.board;
    board[5] = (1 << 31) | (1 << 34);
    board[6] = 1 << 32;
    board[8] = (1 << 32) | (1 << 35);
    board[9] = 1 << 34;
    s.now = Time::from_ticks(15);
    s.gravity = 9.999985;
    s.lowest_y = 0;
    s.lock_resets = 15;
    s.rotation_resets = 30;
    s.total_rotations = 31;

    // The same .3 -> .4 wait ends at 4.999999 or 5.000001. Only
    // the latter clears (9, 34) for a right shift and a half turn.
    let end = Time::from_ticks(20);
    let target = PieceState {
        piece: Piece::J,
        x: 7,
        y: 32,
        rot: 2,
    };
    for (y, expected) in [(4.000000999999999, None), (4.000001000000001, Some(end))] {
        s.falling_y = Some(y);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let lock = game
            .first_locks_until(end)
            .into_iter()
            .find(|l| l.state == target && l.spin == Spin::Mini);
        assert_eq!(lock.map(|l| l.at), expected, "height {y}");
    }
}

#[test]
fn a_one_row_airborne_exit_can_require_a_new_low_before_the_climb() {
    // The only entrance to the upper pocket is a one-row fall at x=7.
    // At 19.99G the restored boost skips it. A slam at x=0 can clear
    // the boost at y=-1 without losing kick immunity.
    let mut s = pocket_start(Piece::L);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        146_179_885_056,
        2_290_162_752,
        412_585_304_416,
        191_176_665_154,
        360_911_554_587,
        9_663_751_169,
        361_148_473_601,
        412_333_637_633,
        21_475_525_189,
        13_862_449_201,
    ];
    s.now = Time::from_ticks(20);
    s.gravity = 19.99;
    s.falling_y = Some(17.9999999);
    s.lock_resets = 2;
    s.rotation_resets = 45;
    s.total_rotations = 2;
    let end = Time::from_ticks(30);
    let target = PieceState {
        piece: Piece::L,
        x: 7,
        y: 26,
        rot: 1,
    };
    for low in [-1, 0] {
        s.lowest_y = low;
        let mut game = RealtimeGame::restore(s.clone()).unwrap();
        let found = game
            .first_locks_until(end)
            .into_iter()
            .find(|l| l.state == target && l.spin == Spin::None);
        if low == -1 {
            assert!(found.is_none());
            continue;
        }
        let lock = found.unwrap();
        assert_eq!(lock.at, end);
        let events = lock
            .inputs
            .into_iter()
            .flat_map(|e| game.input(e).unwrap())
            .collect::<Vec<_>>();
        assert!(matches!(&events[..],
            [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
                if *at == end && placement.state == target && placement.spin == Spin::None
        ));
    }

    // A record at y=18 leaves .049999 of a row. Fourteen taps later
    // the piece can still overrun the second landing and turn left.
    // One more kick reset, or two extra microcells across the first
    // two flights, makes it miss the airborne entrance at x=7.
    s.falling_y = Some(17.9999995);
    s.lowest_y = 19;
    s.lock_resets = 14;
    s.rotation_resets = 27;
    let upper = PieceState {
        piece: Piece::L,
        x: 0,
        y: 25,
        rot: 2,
    };
    for (now, total, gravity, expected) in [
        (0, 28, 19.49999, Some(15)),
        (0, 27, 19.49999, None),
        (0, 28, 19.499995, None),
        (365645, 28, 19.49999, None),
    ] {
        s.now = Time::from_ticks(now);
        s.total_rotations = total;
        s.gravity = gravity;
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let exit = game
            .first_locks_until(Time::from_ticks(now + 15))
            .into_iter()
            .find(|l| l.state == upper && l.spin == Spin::None);
        assert_eq!(
            exit.map(|l| (l.at - s.now).ticks()),
            expected,
            "{now} {total} {gravity}"
        );
    }

    // At 8.625G the first slam leaves .174994. Two one-row waits
    // reach 11.000001 after the gravity rise. One ULP less misses.
    // At 8.500015G the slam must round .199996 before either wait.
    s.handling.sdf = 23.;
    s.safe_lock_steps = 4;
    s.locking = Some(30.);
    s.lowest_y = 18;
    s.lock_resets = 1;
    s.rotation_resets = 63;
    s.total_rotations = 0;
    let tie = 17.1749935_f64;
    for (now, gravity, y, expected) in [
        (360095, 8.625, tie.next_down(), None),
        (360095, 8.625, tie, Some(360110)),
        (360100, 8.500015, 17.199995999999995, Some(360115)),
    ] {
        s.now = Time::from_ticks(now);
        s.gravity = gravity;
        s.falling_y = Some(y);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let lock = game
            .first_locks_until(Time::from_ticks(now + 15))
            .into_iter()
            .find(|l| l.state == upper && l.spin == Spin::None);
        assert_eq!(lock.map(|l| l.at.ticks()), expected, "height {y}");
    }
}

#[test]
fn two_airborne_entrances_can_require_eleven_beats() {
    let mut s = pocket_start(Piece::J);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        180_925_514_754,
        151_027_712,
        134_234_112,
        4_857_069_568,
        4_513_075_840,
        142_737_408,
        8_388_932,
        17_721_458_696,
        137_975_857_152,
        134_217_728,
    ];
    s.now = Time::from_ticks(35);
    s.gravity = 18.999995;
    s.falling_y = Some(17.100001);
    s.lowest_y = 19;
    s.lock_resets = 2;
    s.rotation_resets = 29;
    s.total_rotations = 13;
    let mut game = RealtimeGame::restore(s).unwrap();

    // The first one-row crossing is at tick 45. With almost two
    // rows per beat, the second one needs eight intervening beats
    // of fractional change. Both entrances are still in the air.
    let target = PieceState {
        piece: Piece::J,
        x: 7,
        y: 26,
        rot: 1,
    };
    let end = Time::from_ticks(90);
    let lock = game
        .first_locks_until(end)
        .into_iter()
        .find(|l| l.state == target && l.spin == Spin::None)
        .unwrap();
    assert_eq!(lock.at, end);
    let events = lock
        .inputs
        .into_iter()
        .flat_map(|e| game.input(e).unwrap())
        .collect::<Vec<_>>();
    assert!(matches!(&events[..],
        [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
            if *at == end && placement.state == target && placement.spin == Spin::None
    ));
}

#[test]
fn a_full_speed_gate_can_open_on_the_first_microcell_after_rounding() {
    let mut s = pocket_start(Piece::J);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        159_987_532_298,
        285_212_676,
        268_435_464,
        1_166_082_048,
        2_499_806_304,
        276_955_136,
        8_409_216,
        1_112_023_040,
        18_253_611_012,
        268_435_456,
    ];
    s.now = Time::from_ticks(5);
    s.gravity = 3.499975;
    s.lowest_y = 3;
    s.lock_resets = 14;
    s.total_rotations = 60;
    let target = PieceState {
        piece: Piece::J,
        x: 6,
        y: 23,
        rot: 2,
    };
    // It takes two or three beats to spend the nine .05 steps.
    // Rounding onto a whole row nudges to cell one. At full charge
    // the next beat then stops at .999999 instead of skipping the gate.
    for (turns, y, expected) in [
        (57, 17.450003, None),
        (57, 17.450004, Some(20)),
        (59, 17.450005, None),
        (59, 17.450006, Some(25)),
    ] {
        s.rotation_resets = turns;
        s.falling_y = Some(y);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let lock = game
            .first_locks_until(Time::from_ticks(35))
            .into_iter()
            .find(|l| l.state == target && l.spin == Spin::None && l.used_hold);
        assert_eq!(lock.map(|l| l.at.ticks()), expected, "height {y}");
    }
}

#[test]
fn a_gravity_rise_can_reach_the_third_row_of_a_shaft() {
    let mut s = pocket_start(Piece::L);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        416_680_257_024,
        4_718_630,
        295_557_922_902,
        104_589_230_336,
        17_205_100_544,
        79_458_076_676,
        81_604_657_424,
        277_990_123_616,
        4_362_293_762,
        69_258_793_488,
    ];
    s.grounded = true;
    s.lowest_y = -2;
    s.lock_resets = 15;
    s.total_rotations = 31;

    for (now, turns, gravity, y, cut, expected) in [
        // Two rows retain .999994 on the first beat. After the rise,
        // the second beat advances from 3.999994 to 6.000001.
        (359945, 63, 3.499999, 17.999994, 359955, None),
        (360045, 63, 3.499999, 17.999993, 360055, None),
        (360045, 63, 3.499999, 17.999994, 360055, Some(360055)),
        // Each missing turn costs .05. At ten microcells per beat,
        // 5,000 beats reach the grid line; only the next beat crosses.
        (45, 55, 3.4999, 17.15, 25049, None),
        (45, 55, 3.4999, 17.15, 25050, Some(25050)),
        // Losing at most one microcell per cut keeps the one-row
        // door shut. An uncut fall sets up the third row at the rise.
        (359900, 55, 3.499995, 17.15, 360054, None),
        (359900, 55, 3.499995, 17.15, 360055, Some(360055)),
    ] {
        s.now = Time::from_ticks(now);
        s.rotation_resets = turns;
        s.gravity = gravity;
        s.falling_y = Some(y);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let locks = game.first_locks_until(Time::from_ticks(cut));
        for (x, rot, spin) in [(0, 1, Spin::None), (1, 3, Spin::Mini)] {
            let state = PieceState {
                piece: Piece::L,
                x,
                y: 35,
                rot,
            };
            let lock = locks.iter().find(|l| l.state == state && l.spin == spin);
            assert_eq!(lock.map(|l| l.at.ticks()), expected, "{now} {y} {spin:?}");
            if let Some(lock) = lock {
                let mut trial = game.clone();
                let events = lock
                    .inputs
                    .iter()
                    .flat_map(|&e| trial.input(e).unwrap())
                    .collect::<Vec<_>>();
                assert!(matches!(&events[..],
                    [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
                        if *at == lock.at && placement.state == state && placement.spin == spin
                ));
            }
        }
    }
}

#[test]
fn a_repeated_climb_can_enter_a_shaft_one_beat_earlier_after_gravity_rises() {
    let mut s = pocket_start(Piece::I);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        297_864_933_632,
        137_585_771_553,
        1_348_501_632,
        276_052_455_793,
        38_656_425_986,
        1_343_228_032,
        9_877_745_168,
        68_996_424_973,
        13_053_198_704,
        21_474_936_962,
    ];
    s.grounded = true;
    s.lowest_y = -1;
    s.lock_resets = 15;
    s.locking = Some(29.75);

    let mut table = a_engine::realtime::FirstLockTable::default();
    for (now, height, gravity, turns, total, entrance) in [
        // At the opening rate, 23 beats add only 49,956 of the 50,000
        // microcells needed. A frame ending after one beat advances entry.
        (90, 17.000000499999995, 3.52172, 61, 28, 24),
        (360045, 17.000000499999995, 3.52172, 61, 28, 23),
        // A three-beat fall is on a rounding tie. Some launch rows
        // require the preceding beat to feed them. After twelve frames
        // the best fractions are .999993 and .999995; the rise adds six.
        (359450, 17.999958, 3.500001666666666, 63, 31, 122),
        (359450, 17.999959, 3.500001666666666, 63, 31, 121),
    ] {
        s.now = Time::from_ticks(now);
        s.falling_y = Some(height);
        s.gravity = gravity;
        s.rotation_resets = turns;
        s.total_rotations = total;
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let at = |n: u64| Time::from_ticks(now + 5 * n);
        for (cut, count) in [(entrance - 1, 71), (entrance, 82), (entrance + 1, 95)] {
            game.first_locks_into(at(cut), &mut table);
            assert_eq!(table.iter_parts().len(), count, "{height} {now} {cut}");
        }
        let owned = game.first_locks_until(at(entrance + 1));
        assert_eq!(owned.len(), table.iter().len());
        let mut times = [0; 3];
        for ((parts, lock), single) in table.iter_parts().zip(table.iter()).zip(owned) {
            let [prefix, tail] = parts.inputs;
            assert_eq!(prefix.is_empty(), lock.at == s.now);
            assert!(prefix.iter().chain(tail).eq(lock.inputs));
            assert_eq!(lock.inputs, single.inputs);
            let mut trial = game.clone();
            let events = prefix
                .iter()
                .chain(tail)
                .flat_map(|&e| trial.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(matches!(&events[..],
                [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
                    if *at == lock.at && placement.state == lock.state && placement.spin == lock.spin
            ));
            let stage = [s.now, at(entrance), at(entrance + 1)]
                .iter()
                .position(|&t| lock.at == t)
                .unwrap();
            times[stage] += 1;
        }
        assert_eq!(times, [71, 11, 13]);
    }
}

#[test]
fn a_wall_kick_or_a_partial_step_can_clear_a_stalled_drop() {
    let mut s = pocket_start(Piece::T);
    s.game.observable.hold_used = true;
    s.game.observable.board[0] = (1 << 21) - 1;
    s.game.observable.board[9] = (1 << 19) - 1;
    let target = PieceState {
        piece: Piece::T,
        x: 8,
        y: 19,
        rot: 3,
    };

    // The first turn fits the T against the right wall. Only the
    // following kick can reset its height before hard drop. Otherwise
    // the first wait must cross one row without probing past the wall.
    for (turns, gravity, height, expected) in [
        (29, 16.499975, 17.9999999, Some(0)),
        (30, 16.499975, 17.9999999, None),
        (30, 9.999995, 17.9999999, Some(5)),
        (30, 9.999995, 18., None),
        (30, 10., 17.9999999, None),
    ] {
        s.total_rotations = turns;
        s.gravity = gravity;
        s.falling_y = Some(height);
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let lock = game
            .first_locks_until(Time::from_ticks(5))
            .into_iter()
            .find(|l| l.state == target && l.spin == Spin::None);
        assert_eq!(
            lock.map(|l| l.at.ticks()),
            expected,
            "{turns} {gravity} {height}"
        );
    }
}

#[test]
fn restored_ceiling_locks_use_the_actual_first_probe_and_turns() {
    for (piece, rot, x, y, height, safe, tick) in [
        // A half-row from .2 stays in the forbidden row and forces a
        // lock. Crossing that row leaves hard drop disabled for a beat.
        (Piece::O, 0, 0, 37, 0.2, 2, 5),
        (Piece::O, 0, 0, 37, 0.9, 2, 10),
        (Piece::I, 1, 0, 36, 1., 2, 10),
        // An in-place turn out of the ceiling need not be reversible.
        (Piece::T, 1, 3, 37, 1., 0, 0),
    ] {
        let mut s = pocket_start(piece);
        s.game.observable.hold_used = true;
        s.game.observable.active = PieceState { piece, rot, x, y };
        s.handling.sdf = 5.;
        s.handling.may_20g = false;
        s.handling.safelock = true;
        s.gravity = 5.;
        s.lock_resets = 15;
        s.lowest_y = -1;
        s.safe_lock_steps = safe;
        s.falling_y = Some(height);
        let game = RealtimeGame::restore(s).unwrap();
        let mut cells = game.ghost().cells();
        cells.sort_unstable();
        let mut direct = None;
        for lock in game.first_locks_until(Time::from_ticks(10)) {
            let mut actual = lock.state.cells();
            actual.sort_unstable();
            if actual == cells && lock.spin == Spin::None {
                direct = Some(lock.at.ticks());
            }
            let mut replay = game.clone();
            let events = lock
                .inputs
                .into_iter()
                .flat_map(|e| replay.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(matches!(&events[..],
                [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
                if *at == lock.at && placement.state == lock.state && placement.spin == lock.spin));
        }
        assert_eq!(direct, Some(tick), "{piece:?} {height}");
    }
}

#[test]
fn idle_ceiling_waits_keep_spin_and_hold_until_a_fall_can_leave() {
    let mut s = pocket_start(Piece::O);
    s.game.observable.active.x = 0;
    s.game.observable.active.y = 37;
    s.game.observable.hold = Some(Piece::O);
    s.handling.may_20g = false;
    s.handling.safelock = true;
    s.lock_resets = 15;
    s.safe_lock_steps = 2;
    s.spin = Spin::Mini;

    // Idle until unlock preserves the restored Spin. Hold can always
    // reach all nine columns. A moving soft drop erases Spin and can
    // shift only if the probe survives contact.
    for (gravity, height, sdf, low, retained, plain) in [
        (0., 0.2, 5., -1, 5, None),
        (0., 0.74999949, 5., -1, 5, None),
        (0., 0.7499995, 5., -1, 10, Some((10, -1..=7))),
        (0., 0.2, 41., -1, 10, Some((5, 0..=0))),
        (0., 0.2, 41., 37, 10, Some((10, -1..=7))),
        // An uncut eight-beat wait crosses; the next beat unlocks.
        (0.2, 0.2, 5., -1, 5, Some((45, -1..=7))),
    ] {
        s.gravity = gravity;
        s.falling_y = Some(height);
        s.handling.sdf = sdf;
        s.lowest_y = low;
        let game = RealtimeGame::restore(s.clone()).unwrap();
        let mut actual = game
            .first_locks()
            .into_iter()
            .map(|l| (l.used_hold, l.spin, l.at.ticks(), l.state.x))
            .collect::<Vec<_>>();
        let mut expected = vec![(false, Spin::Mini, retained, 0)];
        expected.extend((-1..=7).map(|x| (true, Spin::None, 10, x)));
        if let Some((tick, columns)) = plain {
            expected.extend(columns.map(|x| (false, Spin::None, tick, x)));
        }
        actual.sort_unstable();
        expected.sort_unstable();
        assert_eq!(actual, expected, "{gravity} {height} {sdf} {low}");
    }
}

#[test]
fn a_blocked_two_row_probe_preserves_the_delay_across_a_frame() {
    let mut s = pocket_start(Piece::T);
    s.game.observable.hold_used = true;
    s.game.observable.active = PieceState {
        piece: Piece::T,
        x: -1,
        y: 20,
        rot: 1,
    };
    s.game.observable.board = [1 << 18, 0, 0, 4, 1, 0, 5, 0, 0, 0];
    s.handling.sdf = 10.;
    s.handling.safelock = true;
    s.handling.may_20g = false;
    s.now = Time::from_ticks(45);
    s.gravity = 8.;
    s.falling_y = Some(18.);
    s.safe_lock_steps = 4;
    s.total_rotations = 31;
    s.lock_resets = 14;
    s.locking = Some(29.75);

    // One clear row, but the integer probe reaches two. It spends .1
    // frame in place; the first tap then caps resets and retains that
    // delay for the .2-frame descent into the other column.
    let mut game = RealtimeGame::restore(s).unwrap();
    let target = PieceState {
        piece: Piece::T,
        x: 4,
        y: 0,
        rot: 3,
    };
    let end = Time::from_ticks(60);
    let lock = game
        .first_locks_until(end)
        .into_iter()
        .find(|l| l.state == target && l.spin == Spin::None)
        .unwrap();
    assert_eq!(lock.at, end);
    let events = lock
        .inputs
        .into_iter()
        .flat_map(|e| game.input(e).unwrap())
        .collect::<Vec<_>>();
    assert!(
        matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
        if *at == end && placement.state == target && placement.spin == Spin::None)
    );
}

#[test]
fn a_natural_lock_needs_excess_after_rounding_the_cut_endpoints() {
    // At full charge the O can travel exactly three rows from 0 to .1.
    // From .3 to .4 the rounded interval is slightly longer: the same
    // drop now probes support and expires the inherited timer.
    for start in [0, 15] {
        let mut s = pocket_start(Piece::O);
        s.now = Time::from_ticks(start);
        s.game.observable.hold_used = true;
        s.game.observable.board[3] = (1 << 23) - 1;
        s.game.observable.board[4] = 1 << 17;
        s.game.observable.board[6] = (1 << 23) - 1;
        s.handling.sdf = 10.;
        s.handling.safelock = true;
        s.safe_lock_steps = 2;
        s.gravity = 1.35;
        s.lock_resets = 15;
        s.rotation_resets = 63;
        s.total_rotations = 63;
        s.locking = Some(30.);
        let mut g = RealtimeGame::restore(s).unwrap();
        let end = Time::from_ticks(start + 5);
        let locks = g.first_locks_until(end);
        if start == 0 {
            assert!(locks.is_empty());
            continue;
        }
        assert_eq!(locks.len(), 1);
        let lock = &locks[0];
        assert_eq!((lock.at, lock.state.y), (end, 17));
        let events = lock
            .inputs
            .iter()
            .flat_map(|&e| g.input(e).unwrap())
            .collect::<Vec<_>>();
        assert!(
            matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
            if *at == lock.at && placement.state == lock.state && placement.spin == Spin::None)
        );
    }
}

#[test]
fn hold_clears_the_timer_but_keeps_the_hard_drop_embargo() {
    // Turning into this slot gives Mini. A plain T has to descend,
    // setting a new low and losing its resets. Only the original T can
    // use the saved timer to lock before hard drop becomes available.
    let mut s = pocket_start(Piece::T);
    s.game.observable.board = [3, 3, 3, 3, 5, 0, 1, 3, 3, 3];
    s.game.observable.hold = Some(Piece::T);
    s.game.observable.active.x = 4;
    s.game.observable.active.rot = 1;
    s.handling.sdf = 39.;
    s.handling.safelock = true;
    s.gravity = 20.;
    s.safe_lock_steps = 6;
    s.now = Time::from_ticks(45);
    s.locking = Some(29.85);
    let target = PieceState {
        y: 0,
        ..s.game.observable.active
    };
    let g = RealtimeGame::restore(s).unwrap();
    let expected = [
        (50, false, Spin::Mini),
        (50, true, Spin::Mini),
        (55, false, Spin::None),
        (75, true, Spin::None),
    ];
    for (cut, count) in [(55, 3), (75, 4)] {
        let mut hits = Vec::new();
        let locks = g.first_locks_until(Time::from_ticks(cut));
        for lock in locks.iter().filter(|l| l.state == target) {
            let mut replay = g.clone();
            let events = lock
                .inputs
                .iter()
                .flat_map(|&e| replay.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(
                matches!(&events[..], [RuntimeEvent::Locked { at, placement, used_hold, .. }]
                if *at == lock.at && placement.state == target && placement.spin == lock.spin && *used_hold == lock.used_hold)
            );
            hits.push((lock.at.ticks(), lock.used_hold, lock.spin));
        }
        hits.sort_unstable();
        assert_eq!(hits, expected[..count]);
    }
}

#[test]
fn off_grid_deadline_before_any_contact_or_safe_lock_release() {
    let mut s = pocket_start(Piece::O);
    s.handling = Handling::default();
    s.safe_lock_steps = 7;
    s.now = Time::from_ticks(1);
    s.game.observable.hold_used = true;
    let g = RealtimeGame::restore(s).unwrap();
    assert!(g.first_locks_until(Time::from_ticks(30)).is_empty());
    let locks = g.first_locks_until(Time::from_ticks(35));
    assert_eq!(locks.len(), 9);
    assert!(
        locks
            .iter()
            .all(|l| l.at.ticks() == 35 && l.inputs[0].at.ticks() == 5)
    );
}

#[test]
fn full_search_excludes_the_three_unreachable_i_landings() {
    // lock-frontier independently rules these out even with unlimited
    // time: leaving the final gate requires carrying at least 50 turns.
    let mut s = pocket_start(Piece::I);
    s.game.observable.hold_used = true;
    s.game.observable.board = [
        69868716032,
        8593080320,
        9699328000,
        21818769408,
        43486543872,
        2688548864,
        16777216,
        69946310656,
        4336910336,
        18522046464,
    ];
    let g = RealtimeGame::restore(s).unwrap();
    let locks = g.first_locks();
    assert_eq!(locks.len(), 63);
    let mut missing = g
        .game()
        .legal_moves()
        .into_iter()
        .filter_map(|m| {
            let p = m.placement();
            let mut cells = p.state.cells();
            cells.sort_unstable();
            (!locks.iter().any(|l| {
                let mut actual = l.state.cells();
                actual.sort_unstable();
                l.used_hold && l.spin == p.spin && actual == cells
            }))
            .then_some(cells)
        })
        .collect::<Vec<_>>();
    missing.sort_unstable();
    assert_eq!(
        missing,
        [
            [(0, 29), (1, 29), (2, 29), (3, 29)],
            [(0, 31), (1, 31), (2, 31), (3, 31)],
            [(1, 31), (2, 31), (3, 31), (4, 31)],
        ]
    );
}

#[test]
fn timed_route_crosses_a_gravity_increase_into_the_side_pocket() {
    // Official replay at frame 14400.8: the O must fall six rows in three
    // beats. Freezing gravity at .44 misses the opening by .000003 rows.
    let mut snapshot = pocket_start(Piece::O);
    snapshot.game.observable.board[4..].fill(15 << 7);
    snapshot.game.observable.board[4] |= 1 << 4;
    snapshot.now = Time::from_frame_subframe(14400, 8);
    snapshot.gravity = 0.4399999999999588;
    snapshot.falling_y = Some(17.917997);
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        Piece::O.spawn().offset(-1, -16),
        Spin::None,
        Time::from_frame_subframe(14401, 1),
    );
}

#[test]
fn six_rows_take_four_beats_from_spawn_but_three_with_more_phase() {
    // Three full boosts cover 5.0057 rows here. The same integer pose
    // needs a different deadline depending on progress into the first row.
    // The height projection uses ceil, so 18.0 still occupies this row.
    for (raw_y, finish) in [(17.96, 1), (17.999, 0), (18.0, 0)] {
        let mut snapshot = pocket_start(Piece::O);
        let board = &mut snapshot.game.observable.board;
        let wall = (1 << 23) - 1;
        board[3] = wall;
        board[6] = wall ^ (3 << 15);
        board[7] = wall;
        snapshot.now = Time::from_frame_subframe(10040, 7);
        snapshot.gravity = 0.18566666666666665;
        snapshot.falling_y = Some(raw_y);
        check_pocket(
            RealtimeGame::restore(snapshot).unwrap(),
            Piece::O.spawn().offset(1, -6),
            Spin::None,
            Time::from_frame_subframe(10041, finish),
        );
    }
}

#[test]
fn low_stack_uses_live_phase_for_the_active_piece_and_spawn_phase_after_hold() {
    // Slam to row 12, shift into the shaft, then fall two rows to the
    // opening. In one beat .15 + 1.652 falls short; .96 + 1.652 clears it.
    let mut snapshot = pocket_start(Piece::O);
    snapshot.falling_y = Some(17.15);
    snapshot.game.observable.hold = Some(Piece::O);
    let board = &mut snapshot.game.observable.board;
    board[3] = (1 << 12) - 1;
    board[6] = ((1 << 15) - 1) ^ (3 << 10);
    board[7] = (1 << 15) - 1;
    let game = RealtimeGame::restore(snapshot).unwrap();
    let target = Piece::O.spawn().offset(1, -11);
    let moves = game.timed_moves();
    for (hold, beats) in [(false, 2), (true, 1)] {
        let m = moves
            .iter()
            .find(|m| {
                let p = m.action.placement();
                m.action.uses_hold() == hold
                    && p.state.cells() == target.cells()
                    && p.spin == Spin::None
            })
            .unwrap();
        assert_eq!(m.lower_bound, a_engine::Duration::from_subframes(beats));
        let path = game.timed_input_path(m.action).unwrap();
        assert_eq!(path.last().unwrap().at, game.now() + m.lower_bound);
    }
}

#[test]
fn timed_route_splits_the_fall_inside_a_frame_to_reach_the_pocket() {
    // Official core: seven beats at full boost, then one more after
    // recharging at the frame boundary, leaves raw Y at 31.999999.
    // Recharging also at beat 3 or 4 gives 32.000001 and opens the exit.
    // The deeper pocket needs extra cuts on both sides of the frame end.
    for (frame, subframe, gravity, drop, finish) in [
        // One frame earlier, even eight full boosts miss by 47.5 millionths.
        (24856, 3, 1.0499333333336531, 15, 2),
        (24857, 3, 1.0499916666669864, 15, 1),
        (29523, 8, 1.3221750000000307, 17, 7),
    ] {
        let mut snapshot = pocket_start(Piece::O);
        let board = &mut snapshot.game.observable.board;
        let wall = (1 << 23) - 1;
        board[3] = wall;
        board[6] = wall ^ (3 << (21 - drop));
        board[7] = wall;
        snapshot.now = Time::from_frame_subframe(frame, subframe);
        snapshot.gravity = gravity;
        check_pocket(
            RealtimeGame::restore(snapshot).unwrap(),
            Piece::O.spawn().offset(1, -drop),
            Spin::None,
            Time::from_frame_subframe(frame + 1, finish),
        );
    }
}

#[test]
fn timed_route_keeps_phase_through_a_sideways_slam() {
    // Two shafts, with a three-row May20G slam between them. In the
    // official replay, arriving at the first exit at 30.244994 instead
    // of 30.244995 misses the second exit at the eight-beat deadline.
    let mut snapshot = pocket_start(Piece::O);
    let board = &mut snapshot.game.observable.board;
    let wall_from = |y| (1u64 << 23) - (1u64 << y);
    board[3] = wall_from(0);
    board[6] = wall_from(10) | (1 << 4);
    board[8] = wall_from(7);
    board[9] = wall_from(5) | (1 << 2);
    snapshot.now = Time::from_frame_subframe(24857, 3);
    snapshot.gravity = 1.0499916666669864;
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        Piece::O.spawn().offset(4, -18),
        Spin::None,
        Time::from_frame_subframe(24858, 1),
    );
}

#[test]
fn timed_route_does_not_refill_phase_when_slamming() {
    // Seed 60, eight hard drops from empty. Even allowing free slams,
    // the two gaps require 4 + 2 rows of natural fall. Three beats at
    // 0.02G cover at most 0.96 + 3 * 1.652 = 5.916 rows.
    let mut snapshot = pocket_start(Piece::O);
    snapshot.game.observable.board = [1, 1, 3, 3, 1542, 1024, 2016, 1017, 399, 1];
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        Piece::O.spawn().offset(2, -20),
        Spin::None,
        Time::from_frame_subframe(0, 4),
    );
}

const S_WELL: [u64; 10] = [
    0,
    0,
    0,
    4362076160,
    20711473152,
    171801331072,
    283536068608,
    21777127680,
    69793218560,
    1140850752,
];

#[test]
fn surviving_a_six_row_well_depends_on_the_reset_budget_and_the_cut() {
    let mut s = pocket_start(Piece::S);
    s.game.observable.hold_used = true;
    s.game.observable.board = S_WELL;
    s.game.observable.board[1] = 1 << 13;
    s.game.observable.board[2] = (1 << 25) - (1 << 16);
    s.game.observable.active = PieceState {
        piece: Piece::S,
        x: -1,
        y: 20,
        rot: 1,
    };
    s.falling_y = Some(17.1);
    s.lowest_y = 0;
    s.rotation_resets = 30;
    s.total_rotations = 31;
    s.gravity = 8.;

    let check = |snapshot, cut, expected| {
        let mut game = RealtimeGame::restore(snapshot).unwrap();
        let found = game
            .first_locks_until(Time::from_ticks(cut))
            .into_iter()
            .find(|l| {
                let mut cells = l.state.cells();
                cells.sort_unstable();
                l.spin == Spin::None && cells == [(7, 16), (7, 17), (8, 15), (8, 16)]
            });
        assert_eq!(found.as_ref().map(|l| l.at.ticks()), expected, "cut {cut}");
        if let Some(lock) = found {
            let events = lock
                .inputs
                .into_iter()
                .flat_map(|e| game.input(e).unwrap())
                .collect::<Vec<_>>();
            assert!(matches!(&events[..],
                [RuntimeEvent::Locked { at, placement, used_hold: true, .. }]
                    if *at == lock.at && placement.state == lock.state && placement.spin == Spin::None
            ));
        }
    };

    // A natural wait raises the phase to .9. Soft drop then descends
    // six rows in one beat without setting a record. With all resets
    // spent that same overrun locks at tick 10, before the climb.
    s.lock_resets = 14;
    check(s.clone(), 25, Some(25));
    s.lock_resets = 15;
    check(s.clone(), 25, None);

    // Seven uninterrupted beats cover 5.95 rows, leaving .88 at
    // the bottom. Cutting after six leaves .03 and the next probe
    // locks. At tick 360020 the frame boundary forces that split.
    s.game.observable.board[2] |= 1 << 14;
    s.game.observable.board[3] |= (1 << 8) | (1 << 11);
    s.gravity = 8.5;
    s.falling_y = Some(17.93);
    check(s.clone(), 45, Some(45));
    check(s.clone(), 50, Some(45));
    s.now = Time::from_ticks(360015);
    check(s.clone(), 360060, Some(360060));
    s.now = Time::from_ticks(360020);
    check(s.clone(), 360065, None);
    check(s, 360070, Some(360070));
}

#[test]
fn timed_route_preserves_a_mini_after_climbing_out_of_the_well() {
    // S terrain from lock-frontier. The official core locks this Mini
    // above spawn after six beats, including the descent and climb back.
    let mut snapshot = pocket_start(Piece::S);
    snapshot.grounded = true;
    snapshot.game.observable.board = S_WELL;
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        Piece::S.spawn().offset(1, 3),
        Spin::Mini,
        Time::from_frame_subframe(0, 6),
    );
}

#[test]
fn rotation_steps_limit_phase_after_the_first_shaft() {
    // The next eight rows need more than .97998 progress on entry.
    // Boost comes in .05 increments: starting .001 higher opens the
    // six-beat route. Both finish times were replayed in the official core.
    for (raw_y, finish) in [(17.019, 6), (17.020, 5)] {
        let mut snapshot = pocket_start(Piece::O);
        snapshot.now = Time::from_frame_subframe(24857, 9);
        snapshot.gravity = 1.0499916666666667;
        snapshot.falling_y = Some(raw_y);
        let board = &mut snapshot.game.observable.board;
        board[2] = (1 << 9) | (1 << 12) | (1 << 19);
        board[3] = (1 << 0) | (1 << 7);
        board[5] = 1 << 8;
        board[7] = 1 << 6;
        board[8] = 1 << 20;
        board[9] = (1 << 4) | (1 << 12);
        check_pocket(
            RealtimeGame::restore(snapshot).unwrap(),
            Piece::O.spawn().offset(4, -21),
            Spin::None,
            Time::from_frame_subframe(24858, finish),
        );
    }
}

#[test]
fn slower_approach_avoids_forced_lock_after_the_climb() {
    // With less initial progress a one-beat approach needs so many turns
    // that the climb pushes the last one-row fall over the lock threshold.
    for (raw_y, finish) in [(17.302, 8), (17.6, 7)] {
        let mut snapshot = pocket_start(Piece::J);
        snapshot.now = Time::from_frame_subframe(0, 5);
        snapshot.falling_y = Some(raw_y);
        snapshot.game.observable.board = [
            1 << 28,
            1 << 24,
            1 << 30,
            0,
            1 << 29,
            1 << 30,
            1 << 23,
            (1 << 22) | (1 << 31),
            1 << 28,
            1 << 30,
        ];
        check_pocket(
            RealtimeGame::restore(snapshot).unwrap(),
            PieceState {
                piece: Piece::J,
                x: 7,
                y: 28,
                rot: 2,
            },
            Spin::Mini,
            Time::from_frame_subframe(0, finish),
        );
    }
}

#[test]
fn climbing_z_cannot_use_infinite_soft_drop_after_exhausting_resets() {
    let mut snapshot = pocket_start(Piece::Z);
    snapshot.now = Time::from_frame_subframe(14400, 3);
    snapshot.gravity = 0.44;
    snapshot.falling_y = Some(17.293);
    snapshot.game.observable.board = [
        1 << 27,
        1 << 25,
        (1 << 24) | (1 << 29),
        (1 << 26) | (1 << 27),
        0,
        0,
        1 << 28,
        (1 << 21) | (1 << 26),
        0,
        0,
    ];
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        PieceState {
            piece: Piece::Z,
            x: 1,
            y: 25,
            rot: 2,
        },
        Spin::Mini,
        Time::from_frame_subframe(14400, 6),
    );
}

#[test]
fn odd_charge_threads_three_consecutive_landings() {
    // A split turn permits 47, 48, 49 turns on the three falls. Starting
    // with 46 falls short; starting with 48 locks before the final turn.
    let mut snapshot = pocket_start(Piece::L);
    snapshot.now = Time::from_frame_subframe(7201, 6);
    snapshot.gravity = 0.020058333333333334;
    snapshot.falling_y = Some(17.39);
    snapshot.grounded = true;
    let board = &mut snapshot.game.observable.board;
    board[0] = 1 << 23;
    board[2] = 1 << 22;
    board[4] = 1 << 20;
    board[5] = (1 << 19) | (1 << 24) | (1 << 26);
    board[6] = (1 << 21) | (1 << 24) | (1 << 26);
    board[7] = (1 << 19) | (1 << 23);
    board[8] = (1 << 20) | (1 << 23) | (1 << 26);
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        PieceState {
            piece: Piece::L,
            x: 8,
            y: 19,
            rot: 3,
        },
        Spin::None,
        Time::from_frame_subframe(7201, 9),
    );
}

#[test]
fn forced_first_kick_loses_phase_until_the_rotation_threshold() {
    // Both shifts, gravity and every in-place turn are blocked. The first
    // successful turn must kick. Starting with 31 turns keeps .96 instead
    // of resetting to .1, just enough to pass the two-row gap in one beat.
    for (total, finish) in [(30, 1), (31, 0)] {
        let mut snapshot = pocket_start(Piece::T);
        snapshot.grounded = true;
        snapshot.total_rotations = total;
        let board = &mut snapshot.game.observable.board;
        board[2] = (1 << 2) | (1 << 4) | (1 << 21);
        board[4] = 1 << 20;
        board[5] = 1 << 22;
        board[7] = 1 << 3;
        board[8] = (1 << 1) | (1 << 5);
        snapshot.now = Time::from_frame_subframe(24857, 9);
        snapshot.gravity = 1.0499916666666667;
        check_pocket(
            RealtimeGame::restore(snapshot).unwrap(),
            PieceState {
                piece: Piece::T,
                x: 6,
                y: 1,
                rot: 2,
            },
            Spin::None,
            Time::from_frame_subframe(24858, finish),
        );
    }
}

#[test]
fn timed_route_can_charge_via_a_different_entry_to_the_same_shaft() {
    let mut snapshot = pocket_start(Piece::I);
    snapshot.grounded = true;
    let board = &mut snapshot.game.observable.board;
    board[0] = (1 << 14) | (1 << 19) | (1 << 21);
    board[2] = 1 << 21;
    board[3] = 1 << 19;
    board[4] = 1 << 20;
    board[5] = 1 << 20;
    board[7] = 1 << 21;
    board[9] = 1 << 20;
    snapshot.now = Time::from_frame_subframe(14400, 3);
    snapshot.gravity = 0.44;
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        PieceState {
            piece: Piece::I,
            x: -2,
            y: 15,
            rot: 1,
        },
        Spin::None,
        Time::from_frame_subframe(14400, 4),
    );
}

#[test]
fn timed_route_keeps_a_two_beat_entry_that_finishes_with_a_mini() {
    let mut snapshot = pocket_start(Piece::J);
    snapshot.grounded = true;
    let board = &mut snapshot.game.observable.board;
    board[3] = 1 << 20;
    board[4] = 1 << 18;
    board[5] = (1 << 14) | (1 << 17) | (1 << 20) | (1 << 22);
    board[6] = 1 << 16;
    board[7] = (1 << 14) | (1 << 16);
    board[8] = 1 << 15;
    snapshot.now = Time::from_frame_subframe(24857, 9);
    snapshot.gravity = 1.0499916666666667;
    check_pocket(
        RealtimeGame::restore(snapshot).unwrap(),
        PieceState {
            piece: Piece::J,
            x: 4,
            y: 14,
            rot: 2,
        },
        Spin::Mini,
        Time::from_frame_subframe(24858, 1),
    );
}

fn check_pocket(mut game: RealtimeGame, target: PieceState, spin: Spin, deadline: Time) {
    let mut cells = target.cells();
    cells.sort_unstable();
    let candidate = game
        .timed_moves()
        .into_iter()
        .find(|m| {
            let p = m.action.placement();
            let mut actual = p.state.cells();
            actual.sort_unstable();
            !m.action.uses_hold() && p.spin == spin && actual == cells
        })
        .unwrap();
    assert_eq!(candidate.lower_bound, deadline - game.now());
    let path = game.timed_input_path(candidate.action).unwrap();
    let locks: Vec<_> = path
        .into_iter()
        .flat_map(|e| game.input(e).unwrap())
        .collect();
    let [
        RuntimeEvent::Locked {
            at,
            placement,
            used_hold: false,
            ..
        },
    ] = locks.as_slice()
    else {
        panic!("expected exactly one direct lock, got {locks:?}");
    };
    let mut actual = placement.state.cells();
    actual.sort_unstable();
    assert_eq!((*at, actual, placement.spin), (deadline, cells, spin));
}

fn assert_charge(actual: KeyChargeSnapshotV2, expected: &ExpectedCharge, context: &str) {
    assert_eq!(actual.held, expected.held, "{context}");
    assert_close(actual.das.unwrap() * 50.0, expected.das_ticks, context);
    assert_close(actual.arr.unwrap() * 50.0, expected.arr_ticks, context);
}

#[test]
fn official_subframe_fall_lock_reset_and_kick_traces() {
    let fixture: Fixture =
        serde_json::from_str(include_str!("fixtures/realtime-rules-v2.json")).unwrap();
    assert_eq!(
        fixture.source_hash,
        "bdd0afff6613ae17e097ae75119d941b410b67612ae671b2e038125a87850ecc"
    );
    for case in fixture.cases {
        let mut snapshot = RealtimeGame::new(7, case.handling).unwrap().snapshot();
        snapshot.game.observable.board = case.board;
        snapshot.game.observable.active = case.pose;
        snapshot.game.observable.queue[0] = case.pose.piece;
        snapshot.game.observable.hold = case.hold;
        snapshot.tint = None;
        snapshot.falling_y = Some(origin(case.pose.piece) - f64::from(case.pose.y) - 0.04);
        snapshot.gravity = case.gravity;
        snapshot.lowest_y = case.pose.y;
        snapshot.total_rotations = case.total_rotations;
        snapshot.grounded = case
            .pose
            .cells()
            .iter()
            .any(|&(x, y)| y == 0 || (y > 0 && case.board[x as usize] >> (y - 1) & 1 != 0));
        let mut runtime = RealtimeGame::restore(snapshot).unwrap();
        let mut locks = Vec::new();
        let mut checks = case.checks.iter().peekable();
        for index in 0..=case.events.len() {
            if index > 0 {
                let step = &case.events[index - 1];
                let at = Time::from_ticks(step.at);
                let outputs = if let Some(key) = step.key {
                    runtime.input(InputEvent {
                        at,
                        key,
                        edge: step.edge.unwrap(),
                    })
                } else {
                    runtime.advance_to(at)
                }
                .unwrap_or_else(|e| panic!("{} event {index}: {e}", case.name));
                for output in outputs {
                    if let RuntimeEvent::Locked { at, placement, .. } = output {
                        locks.push((at.ticks(), placement.state, placement.spin));
                    }
                }
            }
            if let Some(expected) = checks.next_if(|check| check.index == index) {
                let context = format!("{} event {index}", case.name);
                let snapshot = runtime.snapshot();
                assert_eq!(runtime.game().active(), expected.pose, "{context}");
                assert_close(snapshot.falling_y.unwrap(), expected.raw_y, &context);
                assert_eq!(snapshot.lock_resets, expected.lockresets, "{context}");
                assert_eq!(snapshot.rotation_resets, expected.rotresets, "{context}");
                assert_eq!(
                    snapshot.total_rotations, expected.total_rotations,
                    "{context}"
                );
                assert_close(
                    (snapshot.locking.unwrap() * 50.0).round(),
                    expected.locking_ticks,
                    &context,
                );
                assert_eq!(
                    (origin(expected.pose.piece) - f64::from(snapshot.lowest_y)) as i8,
                    expected.hy,
                    "{context}"
                );
                assert_eq!(snapshot.safe_lock_steps, expected.safe_lock, "{context}");
                assert_charge(snapshot.left, &expected.left, &context);
                assert_charge(snapshot.right, &expected.right, &context);
                assert_eq!(locks.len(), expected.locks.len(), "{context}");
                for (actual, lock) in locks.iter().zip(&expected.locks) {
                    let spin = match lock.spin.as_str() {
                        "None" => Spin::None,
                        "Mini" => Spin::Mini,
                        "Full" => Spin::Full,
                        other => panic!("unknown official spin {other}"),
                    };
                    assert_eq!(*actual, (lock.at, lock.pose, spin), "{context}");
                }
            }
            // A downward kick can put the piece below hy before Fall resets it.
            // Every event boundary must still be losslessly restorable.
            let snapshot = runtime.snapshot();
            let wire = serde_json::to_string(&snapshot).unwrap();
            let decoded = serde_json::from_str(&wire).unwrap();
            assert_eq!(
                snapshot, decoded,
                "{} event {index} JSON precision",
                case.name
            );
            runtime = RealtimeGame::restore(decoded)
                .unwrap_or_else(|e| panic!("{} event {index} restore: {e}", case.name));
            assert_eq!(runtime.snapshot(), snapshot);
        }
        assert!(
            checks.next().is_none(),
            "{} has unchecked expectations",
            case.name
        );
    }
}
