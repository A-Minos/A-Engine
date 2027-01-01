//! Maximize minimum landing time under relaxed and constructive transitions.
//! Row masks are arbitrary: Clutch is enforced, construction from empty is not.
use super::*;
use a_engine::{
    Board, Duration, Piece,
    realtime::{Handling, RealtimeGame},
    rules::{Spawn, resolve_spawn},
};

#[derive(Clone, Copy)]
struct Prefix {
    state: Frontier,
    rows: [u16; 39],
    birth: usize,
}

// For the same reachable intervals and last row, any suffix has the same
// reachable landings. Every transition (including rounding) is monotone in
// both costs. Keep the more expensive prefixes when maximizing the minimum.
fn dominates(a: &Frontier, b: &Frontier) -> bool {
    (0..9).all(|x| a.vertical[x] >= b.vertical[x] && a.slam[x] >= b.slam[x])
}

// Ordered traversal makes the selected witness reproducible across runs.
type Pool = std::collections::BTreeMap<(u16, u16), Vec<Prefix>>;
fn insert(pool: &mut Pool, mut p: Prefix) {
    let f = &mut p.state;
    let mut open = 0;
    for x in 0..9 {
        if f.vertical[x] != INF {
            open |= 1 << x;
        }
    }
    if open == 0 {
        return;
    }
    // O never moves up. An interval without an incoming shaft is dead.
    loop {
        let expanded = (open | open << 1 | open >> 1) & f.open;
        if expanded == open {
            break;
        }
        open = expanded;
    }
    f.open = open;
    let bucket = pool.entry((f.row, open)).or_default();
    if bucket.iter().any(|a| dominates(&a.state, f)) {
        return;
    }
    bucket.retain(|a| !dominates(f, &a.state));
    bucket.push(p);
}

pub(super) fn run<const SAFE: bool>(top: usize) -> u16 {
    let beat = if SAFE { GUARANTEED } else { BEAT };
    // Intersection with the adjacent row is enough to determine every O pose.
    let mut rows = Vec::new();
    for r in 0..1024 {
        if !rows.iter().any(|&s| lanes(s) == lanes(r)) {
            rows.push(r);
        }
    }
    let mut states = Pool::new();
    let mut peak = 0;
    let mut best = 0;
    let mut witness = None;
    for y in (0..=top).rev() {
        if y >= 21 {
            for &row in &rows {
                for &above in &rows {
                    if lanes(row | above) & 16 == 0 {
                        continue;
                    }
                    let mut path = [0; 39];
                    path[y + 1] = above;
                    path[y] = row;
                    insert(
                        &mut states,
                        Prefix {
                            state: Frontier::birth(row, above),
                            rows: path,
                            birth: y,
                        },
                    );
                }
            }
        }
        peak = peak.max(states.values().map(Vec::len).sum::<usize>());
        let mut next = Pool::new();
        let choices: &[u16] = if y == 0 { &[1023] } else { &rows };
        for p in states.into_values().flatten() {
            for &below in choices {
                // Every lower spawn tried before this Clutch must collide.
                if y > 21 && lanes(p.state.row | below) & 16 != 0 {
                    continue;
                }
                let (child, scores) = p.state.descend::<SAFE>(below);
                let mut path = p.rows;
                if y > 0 {
                    path[y - 1] = below;
                }
                for (x, s) in scores.into_iter().enumerate() {
                    if s != INF && s / beat > best && child.open >> x & 1 == 0 {
                        best = s / beat;
                        let mut board = path;
                        if y > 22 {
                            board[21..y - 1].fill(16);
                        }
                        witness = Some((p.birth, x, y, board));
                    }
                }
                if y > 0 {
                    insert(
                        &mut next,
                        Prefix {
                            state: child,
                            rows: path,
                            birth: p.birth,
                        },
                    );
                }
            }
        }
        states = next;
    }
    if SAFE {
        println!("constructive upper bound: {best} beats, peak={peak}");
        return best;
    }
    let (birth, x, y, rows_bottom_up) = witness.unwrap();
    println!(
        "{} row classes, peak={peak}, (4,{birth}) -> ({x},{y}): lower bound {best} beats, bottom first: {rows_bottom_up:?}",
        rows.len()
    );

    // Independently resolve the birth and replay the extremum through the engine.
    let mut board = Board::default();
    for (i, row) in rows_bottom_up.into_iter().enumerate() {
        for (column, bits) in board.cols.iter_mut().enumerate() {
            *bits |= u64::from(row >> column & 1) << i;
        }
    }
    let lift = match resolve_spawn(&board, Piece::O, true, true) {
        Spawn::Clear => 0,
        Spawn::Clutched(n) => n as i8,
        Spawn::BlockedOut => panic!("blocked witness"),
    };
    let spawn = Piece::O.spawn().offset(0, lift);
    assert_eq!(spawn.y + 1, birth as i8);
    let handling = Handling {
        sdf: 41.0,
        may_20g: true,
        safelock: false,
        ..Handling::default()
    };
    let mut snapshot = RealtimeGame::new(42, handling).unwrap().snapshot();
    let state = &mut snapshot.game.observable;
    state.board = board.cols;
    state.active = spawn;
    state.queue[0] = Piece::O;
    state.last_was_clear = true;
    snapshot.lowest_y = spawn.y;
    snapshot.falling_y = Some(38.0 - f64::from(spawn.y) - 0.04);
    snapshot.grounded = board.collides_active(&spawn.offset(0, -1));
    let runtime = RealtimeGame::restore(snapshot).unwrap();
    let goal = runtime
        .game()
        .timed_moves(true)
        .into_iter()
        .find(|m| {
            let pose = m.action.placement().state;
            !m.action.uses_hold() && (pose.x + 1, pose.y + 1) == (x as i8, y as i8)
        })
        .unwrap();
    assert_eq!(goal.lower_bound, Duration::from_subframes(best.into()));
    let inputs = runtime
        .timed_input_path(goal.action)
        .expect("no matching replay");
    println!(
        "{} input events, first lock verified at {:?}",
        inputs.len(),
        inputs.last().unwrap().at
    );
    best
}
