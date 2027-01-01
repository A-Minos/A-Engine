use super::*;
use a_engine::{
    Duration,
    realtime::{InputEvent, KeyEdge},
};
use std::{hint::black_box, time::Instant};

fn tap(game: &mut RealtimeGame, key: InputKey) {
    for edge in [KeyEdge::Down, KeyEdge::Up] {
        game.input(InputEvent {
            at: game.now(),
            edge,
            key,
        })
        .unwrap();
    }
}

// Real input from empty, four different stack heights per seed. Select
// the next lock by holes, height and roughness outside the timed region.
fn sample() -> Vec<RealtimeGame> {
    use InputKey::*;
    let mut games = Vec::new();
    for seed in 1..=48 {
        let mut g = RealtimeGame::new(seed, infinite()).unwrap();
        for i in 1..=32 {
            let mut best = None;
            for key in [None, Some(RotateCw), Some(Rotate180), Some(RotateCcw)] {
                for dx in -5i8..=5 {
                    let mut a = g.clone();
                    if let Some(k) = key {
                        tap(&mut a, k);
                    }
                    for _ in 0..dx.unsigned_abs() {
                        tap(&mut a, if dx < 0 { MoveLeft } else { MoveRight });
                    }
                    let mut b = a.game().board().clone();
                    b.lock(&a.ghost());
                    b.clear_lines();
                    let heights = b.cols.map(|c| 64 - c.leading_zeros());
                    let sum = heights.iter().sum::<u32>();
                    let holes = sum - b.cols.iter().map(|c| c.count_ones()).sum::<u32>();
                    let roughness = heights.windows(2).map(|w| w[0].abs_diff(w[1])).sum::<u32>();
                    let score = holes * 12 + sum + roughness + 3 * heights.iter().max().unwrap();
                    if best.as_ref().is_none_or(|(s, _)| score < *s) {
                        best = Some((score, a));
                    }
                }
            }
            g = best.unwrap().1;
            tap(&mut g, HardDrop);
            g.advance_to(g.now() + Duration::from_logic_frames(1))
                .unwrap();
            assert!(!g.game().is_dead());
            if i % 8 == 0 {
                games.push(g.clone());
            }
        }
    }
    games
}

fn old_menu(g: &RealtimeGame) -> Vec<FirstLock> {
    let moves = g.timed_moves();
    let paths = g.timed_input_paths(moves.iter().map(|m| m.action));
    moves
        .iter()
        .zip(paths)
        .map(|(m, tape)| {
            let p = m.action.placement();
            FirstLock {
                state: p.state,
                spin: p.spin,
                at: g.now() + m.lower_bound,
                used_hold: m.action.uses_hold() || g.game().hold_used(),
                inputs: tape.expect("missing legacy path"),
            }
        })
        .collect()
}

type Signature = (Time, bool, usize, [(i8, i8); 4], a_engine::Spin);

fn validate(g: &RealtimeGame, locks: &[FirstLock]) -> Vec<Signature> {
    let mut keys = Vec::new();
    for item in locks {
        let mut sim = g.clone();
        let mut seen = Vec::new();
        for &e in &item.inputs {
            for event in sim.input(e).unwrap() {
                if let RuntimeEvent::Locked {
                    at,
                    placement,
                    used_hold,
                    ..
                } = event
                {
                    let mut cells = placement.state.cells();
                    cells.sort_unstable();
                    seen.push((
                        at,
                        used_hold,
                        placement.state.piece.index(),
                        cells,
                        placement.spin,
                    ));
                }
            }
        }
        let mut cells = item.state.cells();
        cells.sort_unstable();
        assert_eq!(
            seen,
            [(
                item.at,
                item.used_hold,
                item.state.piece.index(),
                cells,
                item.spin
            )]
        );
        keys.push(seen[0]);
    }
    keys.sort_unstable();
    keys
}

fn measure(games: &[RealtimeGame], solve: fn(&RealtimeGame) -> Vec<FirstLock>) -> u128 {
    let start = Instant::now();
    for game in games {
        black_box(solve(black_box(game)));
    }
    start.elapsed().as_nanos()
}

pub(super) fn run() {
    let games = sample();
    batch(&games);

    // Open wall-legal columns give 9, 17 or 34 distinct hard drops.
    // Select boards with no other geometric exits on either branch.
    let straight = games
        .iter()
        .filter(|g| {
            let board = g.game().board();
            [g.game().active(), g.game().hold_piece().spawn()]
                .into_iter()
                .all(|p| {
                    let columns = match p.piece {
                        Piece::O => 9,
                        Piece::I | Piece::S | Piece::Z => 17,
                        _ => 34,
                    };
                    a_engine::landings(board, p).len() == columns
                })
        })
        .collect::<Vec<_>>();
    let deadline = Time::from_ticks(u64::MAX);
    let mut buffer = a_engine::realtime::FirstLockTable::default();
    let mut times = [0u128; 25];
    for ns in &mut times {
        let start = Instant::now();
        for _ in 0..500 {
            for &g in &straight {
                black_box(g).first_locks_into(black_box(deadline), &mut buffer);
                black_box(&buffer);
            }
        }
        *ns = start.elapsed().as_nanos();
    }
    times.sort_unstable();
    println!(
        "straight: {} boards, median {:.1} ns/board",
        straight.len(),
        times[12] as f64 / (500 * straight.len()) as f64
    );

    let mut tail = |label: &str, s: RealtimeSnapshotV2, deadline: Time| {
        let game = RealtimeGame::restore(s).unwrap();
        let keys = validate(&game, &game.first_locks_until(deadline));
        let mut times = [0u128; 11];
        let mut parts = [0u128; 11];
        let mut joined = [0u128; 11];
        for i in 0..times.len() {
            let start = Instant::now();
            black_box(&game).first_locks_into(deadline, &mut buffer);
            black_box(&buffer);
            times[i] = start.elapsed().as_nanos();
            for lock in buffer.iter_parts() {
                black_box(lock);
            }
            parts[i] = start.elapsed().as_nanos();
            // Reading both parts leaves the contiguous copy unbuilt.
            let scan = Instant::now();
            for lock in buffer.iter() {
                black_box(lock);
            }
            joined[i] = times[i] + scan.elapsed().as_nanos();
        }
        times.sort_unstable();
        parts.sort_unstable();
        joined.sort_unstable();
        let events: usize = buffer.iter().map(|l| l.inputs.len()).sum();
        println!(
            "{label}: {} locks through {} ticks, {events} input edges, median {} ns, +parts {} ns, +iter {} ns",
            keys.len(),
            (keys.last().unwrap().0 - game.now()).ticks(),
            times[5],
            parts[5],
            joined[5]
        );
    };
    for (piece, cols) in frontier_cases::GATES {
        tail(
            &format!("climb-{piece:?}"),
            position(piece.spawn(), cols, infinite()),
            deadline,
        );
    }

    // Restored clocks exercise very different tails from normal births.
    let mut well = position(
        Piece::S.spawn(),
        [32767, 4095, 16383, 0, 0, 0, 16383, 131071, 131071, 8191],
        Handling::default(),
    );
    well.now = Time::from_frame_subframe(7200, 9);
    well.handling.sdf = 14.;
    well.soft_drop_held = true;
    well.safe_lock_steps = 5;
    well.falling_y = Some(17.99999999);
    well.lowest_y = 18;
    well.lock_resets = 31;
    well.rotation_resets = 47;
    well.locking = Some(30.);
    tail("restore-well", well, deadline);

    let mut swap = position(
        Piece::J.spawn(),
        [3, 3, 64, 123, 31, 15, 15, 31, 31, 3],
        Handling::default(),
    );
    swap.now = Time::from_frame_subframe(7200, 4);
    swap.game.observable.hold_used = false;
    swap.game.observable.hold = Some(Piece::T);
    swap.handling.sdf = 5.;
    swap.safe_lock_steps = 6;
    swap.gravity = 0.8;
    swap.falling_y = Some(18.);
    swap.lowest_y = 0;
    swap.rotation_resets = 14;
    swap.total_rotations = 60;
    swap.locking = Some(29.9);
    tail("restore-hold", swap, deadline);

    let pocket = [511, 319, 48, 5, 7, 7, 15, 79, 127, 1023];
    // Zero gravity can leave the raw height unchanged over several cuts.
    let mut idle = position(Piece::J.spawn(), pocket, Handling::default());
    idle.now = Time::from_ticks(135034);
    idle.handling.sdf = 14.;
    idle.safe_lock_steps = 6;
    idle.gravity = 0.;
    idle.falling_y = Some(18.0_f64.next_down());
    idle.lowest_y = 0;
    idle.total_rotations = 63;
    idle.locking = Some(29.9);
    tail("restore-zero-g", idle, Time::from_ticks(135065));

    // The first tap spends reset 15. A new low during a fast descent
    // can clear the counter, but the old timer still expires on excess.
    let mut forced = position(Piece::L.spawn(), pocket, Handling::default());
    forced.now = Time::from_frame_subframe(7200, 5);
    forced.handling.sdf = 27.;
    forced.soft_drop_held = true;
    forced.safe_lock_steps = 7;
    forced.gravity = 10.;
    forced.falling_y = Some(17.99999999);
    forced.lowest_y = 1;
    forced.lock_resets = 14;
    forced.locking = Some(30.);
    tail("restore-10g", forced, Time::from_frame_subframe(7201, 1));

    // A soft step just short of nine rows is rounded onto the next row.
    let mut edge = position(
        Piece::O.spawn(),
        [1, 1, 3, 3, 1542, 1024, 2016, 1017, 399, 1],
        Handling::default(),
    );
    edge.now = Time::from_logic_frame(7202);
    edge.handling.sdf = 38.;
    edge.safe_lock_steps = 7;
    edge.gravity = (90.0_f64 / 38.).next_down();
    edge.falling_y = Some(18.);
    edge.lowest_y = 0;
    edge.rotation_resets = 30;
    edge.total_rotations = 32;
    edge.locking = Some(29.9_f64.next_down());
    tail(
        "restore-nine-rows",
        edge,
        Time::from_frame_subframe(7202, 7),
    );

    // An infinite drop without instant shifts can spend the inherited
    // timer before hard drop opens.
    let mut coast = position(Piece::J.spawn(), pocket, Handling::default());
    coast.now = Time::from_ticks(360115);
    coast.handling.sdf = 41.;
    coast.handling.safelock = true;
    coast.handling.may_20g = false;
    coast.soft_drop_held = true;
    coast.safe_lock_steps = 4;
    coast.gravity = 5.;
    coast.falling_y = Some(17.125);
    coast.lowest_y = 7;
    coast.lock_resets = 31;
    coast.locking = Some(29.95);
    tail("restore-infinite", coast, Time::from_ticks(360150));

    // Keep the terrain of the replay suite. Vary the entry phase and
    // the two rotation counters independently on restored high stacks.
    for (n, mut s) in sweep_cases() {
        match n {
            335 => {
                let mut half = s.clone();
                half.now = Time::from_ticks(35);
                half.gravity = 1.05;
                half.falling_y = Some(17.589999 + 0.0000005);
                half.rotation_resets = 14;
                half.total_rotations = 1;
                tail("restore-half-cell", half, Time::from_ticks(45));

                s.gravity = 19.99;
                s.falling_y = Some(17.703002);
                s.lowest_y = 19;
                s.rotation_resets = 62;
                s.total_rotations = 1;
                s.locking = Some(29.9);
                let end = s.now + Duration::from_subframes(3);
                tail("restore-fast-gate", s, end);
            }
            346 => {
                s.rotation_resets = 62;
                s.lock_resets = 2;
                let end = s.now + Duration::from_subframes(4);
                tail("restore-climb", s, end);
            }
            3094 => {
                s.now = Time::from_ticks(90);
                s.gravity = 3.500025;
                s.falling_y = Some(17.000000499999995);
                s.lowest_y = -1;
                s.locking = Some(29.75);
                s.lock_resets = 15;
                s.rotation_resets = 61;
                s.total_rotations = 28;
                tail("restore-orbit", s, deadline);
            }
            4994 => {
                s.falling_y = Some(17.239999);
                s.rotation_resets = 29;
                s.total_rotations = 63;
                s.lock_resets = 15;
                let end = s.now + Duration::from_subframes(3);
                tail("restore-microcell", s, end);
            }
            _ => {}
        }
    }

    // Keep the boards and phases fixed. Compare finite rates in the
    // opening, then at the last cut before gravity increases in frame 7201.
    for (sdf, may_20g, late) in [
        (6., false, None),
        (5., false, None),
        (20., false, None),
        (39., true, None),
        (40., false, None),
        (40., true, None),
        (40., true, Some(0.4999)),
        (40., false, Some(0.49996)),
        (40., true, Some(0.49996)),
        (40., true, Some(0.5)),
    ] {
        let group: Vec<_> = games
            .iter()
            .map(|game| {
                let mut s = game.snapshot();
                s.handling = Handling {
                    sdf,
                    may_20g,
                    ..Handling::default()
                };
                if let Some(gravity) = late {
                    s.now = Time::from_frame_subframe(7200, 9);
                    s.gravity = gravity;
                }
                RealtimeGame::restore(s).unwrap()
            })
            .collect();
        batch(&group);
    }
}

fn batch(games: &[RealtimeGame]) {
    let handling = games[0].handling();
    let legacy = handling.sdf == 41.;
    let mut paths = 0;
    let mut events = 0;
    let mut buffer = a_engine::realtime::FirstLockTable::default();
    let deadline = Time::from_ticks(u64::MAX);
    for g in games {
        let locks = g.first_locks();
        g.first_locks_into(deadline, &mut buffer);
        assert_eq!(buffer.iter().len(), locks.len());
        for (a, b) in buffer.iter().zip(&locks) {
            assert_eq!(
                (a.at, a.state, a.spin, a.used_hold, a.inputs),
                (b.at, b.state, b.spin, b.used_hold, b.inputs.as_slice())
            );
        }
        let keys = validate(g, &locks);
        if legacy {
            assert_eq!(validate(g, &old_menu(g)), keys);
        }
        let mut geometry = g
            .game()
            .legal_moves()
            .into_iter()
            .map(|mv| {
                let p = mv.placement();
                let mut cells = p.state.cells();
                cells.sort_unstable();
                (mv.uses_hold(), p.state.piece.index(), cells, p.spin)
            })
            .collect::<Vec<_>>();
        geometry.sort_unstable();
        let mut actual = keys
            .into_iter()
            .map(|(_, h, p, c, s)| (h, p, c, s))
            .collect::<Vec<_>>();
        actual.sort_unstable();
        assert_eq!(actual, geometry);
        assert!(locks.iter().any(|l| l.used_hold) && locks.iter().any(|l| !l.used_hold));
        paths += locks.len();
        events += locks.iter().map(|l| l.inputs.len()).sum::<usize>();
    }
    let mut old = [0u128; 21];
    let mut new = [0u128; 21];
    let mut reused = [0u128; 21];
    let mut scanned = [0u128; 21];
    for i in 0..21 {
        let packed = |scan: bool| {
            let start = Instant::now();
            // Include installing the fixed taps once per batch, then
            // overwrite the active timestamps and routes on every board.
            let mut buffer = a_engine::realtime::FirstLockTable::default();
            for g in games {
                black_box(g).first_locks_into(deadline, &mut buffer);
                black_box(&buffer);
                if scan {
                    // Include reading every result and borrowing its tape.
                    for lock in buffer.iter() {
                        black_box(lock);
                    }
                }
            }
            drop(buffer);
            start.elapsed().as_nanos()
        };
        if i % 2 == 0 {
            if legacy {
                old[i] = measure(games, old_menu);
            }
            new[i] = measure(games, RealtimeGame::first_locks);
            reused[i] = packed(false);
            scanned[i] = packed(true);
        } else {
            scanned[i] = packed(true);
            reused[i] = packed(false);
            new[i] = measure(games, RealtimeGame::first_locks);
            if legacy {
                old[i] = measure(games, old_menu);
            }
        }
    }
    old.sort_unstable();
    new.sort_unstable();
    reused.sort_unstable();
    scanned.sort_unstable();
    let per_board = |ns: u128| ns as f64 / games.len() as f64;
    println!(
        "SDF {} May20G {} {}G: {} boards, {paths} locks, {events} input edges per round, 21 rounds, one thread",
        handling.sdf,
        handling.may_20g,
        games[0].snapshot().gravity,
        games.len()
    );
    print!("median ns/board: ");
    if legacy {
        print!("timed_moves + paths {:.1}, ", per_board(old[10]));
    }
    println!(
        "first_locks {:.1}, first_locks_into {:.1}, first_locks_into + iter {:.1}",
        per_board(new[10]),
        per_board(reused[10]),
        per_board(scanned[10])
    );
}
