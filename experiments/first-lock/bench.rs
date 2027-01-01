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

    for (piece, cols) in frontier_cases::GATES {
        let game = RealtimeGame::restore(position(piece.spawn(), cols, infinite())).unwrap();
        let keys = validate(&game, &game.first_locks());
        let mut times = [0u128; 11];
        for ns in &mut times {
            let start = Instant::now();
            black_box(&game).first_locks_into(deadline, &mut buffer);
            black_box(&buffer);
            *ns = start.elapsed().as_nanos();
        }
        times.sort_unstable();
        println!(
            "climb-{piece:?}: {} locks through {} ticks, median {} ns",
            keys.len(),
            keys.last().unwrap().0.ticks(),
            times[5]
        );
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
