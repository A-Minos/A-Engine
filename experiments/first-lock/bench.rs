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
    let mut paths = 0;
    let mut events = 0;
    for g in &games {
        let locks = g.first_locks();
        assert_eq!(validate(g, &old_menu(g)), validate(g, &locks));
        assert!(locks.iter().any(|l| l.used_hold) && locks.iter().any(|l| !l.used_hold));
        paths += locks.len();
        events += locks.iter().map(|l| l.inputs.len()).sum::<usize>();
    }
    let mut old = [0u128; 21];
    let mut new = [0u128; 21];
    for i in 0..21 {
        if i % 2 == 0 {
            old[i] = measure(&games, old_menu);
            new[i] = measure(&games, RealtimeGame::first_locks);
        } else {
            new[i] = measure(&games, RealtimeGame::first_locks);
            old[i] = measure(&games, old_menu);
        }
    }
    old.sort_unstable();
    new.sort_unstable();
    let per_board = |ns: u128| ns as f64 / games.len() as f64;
    println!(
        "{} boards, {paths} locks, {events} input edges per round, 21 rounds, one thread",
        games.len()
    );
    println!(
        "median ns/board: timed_moves + paths {:.1}, first_locks {:.1}",
        per_board(old[10]),
        per_board(new[10])
    );
}
