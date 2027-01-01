//! cargo run --release --example lock-frontier
//!
//! Fixed synthetic terrain, no Hold, 0.02G, SDF infinity,
//! May20G, no safelock, ordered inputs at multiples of one replay subframe.
//! Overapproximate every possible first lock, with no limit on elapsed time.
//! A missing four-cell landing is impossible even ignoring spin and the timer.
//! Six ordinary spawns demonstrate this. A separate Clutch case matches
//! the engine's lower bound with a 28-beat input sequence.
//! The terrain itself is not claimed to be buildable from an empty game.
use a_engine::{
    Board, Duration, Piece, PieceState, Time, geometry,
    kicks::kick_offsets,
    realtime::{Handling, InputEvent, InputKey::*, KeyEdge, RealtimeGame, RuntimeEvent},
    rules::{Spawn, resolve_spawn},
    timed_landings,
};
use std::collections::{BTreeSet, HashSet};

mod garbage;
mod lock_bits;
mod reverse_z;
const Z_COLUMNS: [u64; 10] = [0, 0, 512, 4352, 33856, 4464656, 2163460, 524496, 9, 75776];

type Cells = [(i8, i8); 4];
fn cells(p: PieceState) -> Cells {
    let mut result = p.cells();
    result.sort_unstable();
    result
}

// Both counters reset together on a new low. Every rotation also increments
// the shared lock counter, so 50 rotations imply the 15-reset limit was hit.
// At 50 or more, even a single subframe moves at least (0.02 + 10)/10 > 1.
const FORCE: u8 = 50;

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
struct State {
    pose: PieceState,
    low: i8,
    turns: u8,
}

impl State {
    // Only internal_fall records a new low. A kick can move below it without
    // clearing either counter, then a fractional fall can register that low.
    fn fall(self, pose: PieceState) -> Self {
        if pose.y < self.low {
            Self {
                pose,
                low: pose.y,
                turns: 0,
            }
        } else {
            Self { pose, ..self }
        }
    }
}

fn bottom(board: &Board, mut pose: PieceState) -> PieceState {
    while !board.collides_active(&pose.offset(0, -1)) {
        pose = pose.offset(0, -1);
    }
    pose
}

// A cutoff below FORCE is a counterfactual: it tests how many rotations
// a route must carry across a one-row landing, not whether it locks there.
fn enumerate(board: &Board, spawn: PieceState, cutoff: Option<u8>) -> (BTreeSet<Cells>, usize) {
    let start = State {
        pose: spawn,
        low: spawn.y,
        turns: 0,
    };
    let mut seen = HashSet::from([start]);
    let mut work = vec![start];
    let mut goals = BTreeSet::new();
    while let Some(state) = work.pop() {
        let p = state.pose;
        let mut push = |next: State| {
            if seen.insert(next) {
                work.push(next);
            }
        };
        let rest = bottom(board, p);
        // Always grant the hard drop, including the actual forced-lock cells.
        goals.insert(cells(rest));
        for dx in [-1, 1] {
            let pose = p.offset(dx, 0);
            if board.collides_active(&pose) {
                continue;
            }
            push(State { pose, ..state });
            // A successful shift with soft drop held slams before gravity.
            let end = bottom(board, pose);
            if end != pose {
                push(state.fall(end));
            }
        }
        for rot in 0..4 {
            if rot == p.rot {
                continue;
            }
            for (dx, dy) in std::iter::once((0, 0)).chain(kick_offsets(p.piece, p.rot, rot)) {
                let pose = PieceState {
                    rot,
                    ..p.offset(dx, dy)
                };
                if !board.collides_active(&pose) {
                    push(State {
                        pose,
                        turns: (state.turns + 1).min(FORCE),
                        ..state
                    });
                    break;
                }
            }
        }
        // Grant every partial descent, even across arbitrarily many rows in
        // one segment. Zero rows covers sub-cell motion after a downward kick.
        if p == rest {
            continue;
        }
        if p.y - rest.y == 1
            && rest.y >= state.low
            && cutoff.is_some_and(|limit| state.turns >= limit)
        {
            if cutoff != Some(FORCE) {
                continue;
            }
            // The first whole step reaches support without resetting. The
            // remaining positive distance hits it and locks before any input.
            // At phase .96, 49 turns cross the row in a single fractional
            // step. At 50 the same crossing needs a second, blocked step.
            let end = Time::from_frame_subframe(0, 1);
            let mut control = runtime(
                board,
                State {
                    turns: FORCE - 1,
                    ..state
                },
            );
            control.advance_to(end).unwrap();
            assert_eq!(control.game().active(), rest);
            assert_eq!(control.game().pieces_placed(), 0);
            let events = runtime(board, state).advance_to(end).unwrap();
            assert!(events.iter().any(|event| matches!(
                event, RuntimeEvent::Locked { at, placement, .. }
                if *at == end && placement.state == rest
            )));
            continue;
        }
        for y in rest.y..=p.y {
            push(state.fall(PieceState { y, ..p }));
        }
    }
    (goals, seen.len())
}

fn runtime(board: &Board, state: State) -> RealtimeGame {
    let mut snapshot = RealtimeGame::new(
        42,
        Handling {
            sdf: 41.,
            safelock: false,
            may_20g: true,
            ..Handling::default()
        },
    )
    .unwrap()
    .snapshot();
    let p = state.pose;
    snapshot.game.observable.board = board.cols;
    snapshot.game.observable.active = p;
    snapshot.game.observable.queue[0] = p.piece;
    snapshot.game.observable.last_was_clear = board.collides_active(&p.piece.spawn());
    snapshot.lowest_y = state.low;
    snapshot.falling_y =
        Some((if p.piece == Piece::I { 37. } else { 38. }) - f64::from(p.y) - 0.04);
    snapshot.rotation_resets = state.turns;
    snapshot.total_rotations = state.turns.into();
    snapshot.lock_resets = state.turns.min(31);
    snapshot.grounded = board.collides_active(&p.offset(0, -1));
    snapshot.gravity = 0.02;
    RealtimeGame::restore(snapshot).unwrap()
}

fn long_route() {
    let board = Board {
        cols: [
            13438617617,
            138521608321,
            360849687824,
            73706648252,
            69794553877,
            305647585344,
            644940936,
            427492122640,
            377957681440,
            413465059336,
        ],
        ..Board::default()
    };
    let Spawn::Clutched(lift) = resolve_spawn(&board, Piece::J, true, true) else {
        panic!()
    };
    let pose = Piece::J.spawn().offset(0, lift as i8);
    let goal = [(7, 5), (7, 6), (7, 7), (8, 7)];
    let lower = timed_landings(&board, pose, false, true)
        .iter()
        .filter(|(p, _, _)| cells(*p) == goal)
        .map(|(_, _, time)| time)
        .min()
        .unwrap();
    assert_eq!(lower, Duration::from_subframes(28));
    let mut g = runtime(
        &board,
        State {
            pose,
            low: pose.y,
            turns: 0,
        },
    );
    // Each s holds soft drop for one beat; . advances one beat unheld.
    // The initial 48 half turns charge gravity before entering the well.
    let tape = "RAsAsA"
        .bytes()
        .chain(std::iter::repeat_n(b'F', 48))
        .chain(".ARCsFsAsAsFsAsAsFsFsFCFFCFsCLCsAsCsFsAsAsFsFsAsCsFsCsRRFCFsFAAFFCCFsAsC".bytes());
    let mut at = Time::ZERO;
    for command in tape {
        let key = match command {
            b'R' => MoveRight,
            b'L' => MoveLeft,
            b'C' => RotateCw,
            b'A' => RotateCcw,
            b'F' => Rotate180,
            b's' => SoftDrop,
            b'.' => {
                at = at + Duration::from_subframes(1);
                continue;
            }
            _ => unreachable!(),
        };
        for edge in [KeyEdge::Down, KeyEdge::Up] {
            if key == SoftDrop && edge == KeyEdge::Up {
                at = at + Duration::from_subframes(1);
            }
            g.input(InputEvent { at, key, edge }).unwrap();
        }
    }
    assert_eq!(at, Time::ZERO + lower);
    assert_eq!(g.game().pieces_placed(), 0);
    let events = g
        .input(InputEvent {
            at,
            key: HardDrop,
            edge: KeyEdge::Down,
        })
        .unwrap();
    assert!(events.iter().any(|event| matches!(event,
        RuntimeEvent::Locked{at:time,placement,..}
        if *time==at && placement.state.piece==Piece::J && cells(placement.state)==goal
    )));
    println!("J Clutch: 28 beats to {goal:?}, lower bound matched");
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("reverse-z") => return reverse_z::run(),
        Some("garbage") => return garbage::run(),
        None => {}
        _ => panic!("expected reverse-z or garbage"),
    }
    long_route();
    // Occupied columns, bit zero at the bottom. No Clutch or garbage needed.
    for (piece, cols) in [
        (
            Piece::I,
            [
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
            ],
        ),
        (
            Piece::T,
            [
                332199362561,
                70145540098,
                17222623993,
                16626482433,
                11476666060,
                309443568834,
                452067491861,
                26877169795,
                153815933343,
                113510445076,
            ],
        ),
        (
            Piece::L,
            [
                17481859072,
                40811102208,
                316669952,
                314807681024,
                193849196544,
                16777216,
                78051803136,
                16777216,
                55834574848,
                33554432,
            ],
        ),
        (
            Piece::J,
            [
                12,
                0,
                68772,
                603997009,
                5648384,
                84451588,
                20947928400,
                176291844,
                5369758088,
                34410071040,
            ],
        ),
        (
            Piece::S,
            [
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
            ],
        ),
        (Piece::Z, Z_COLUMNS),
    ] {
        let board = Board {
            cols,
            ..Board::default()
        };
        let spawn = piece.spawn();
        assert_eq!(board.full_rows(), 0);
        assert!(!board.collides_active(&spawn));
        let all: BTreeSet<_> = geometry(&board, spawn).iter().map(cells).collect();
        assert_eq!(enumerate(&board, spawn, None).0, all);
        let (possible, n) = enumerate(&board, spawn, Some(FORCE));
        lock_bits::check(&board, spawn, FORCE, &possible);
        assert!(possible.is_subset(&all));
        let missing: Vec<_> = all.difference(&possible).collect();
        assert!(!missing.is_empty());
        println!(
            "{piece:?}: {n} states, {} geometric, {} excluded: {missing:?}",
            all.len(),
            missing.len()
        );
    }
}
