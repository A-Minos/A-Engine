//! Offline first-lock verification and whole-menu timings. No network or
//! client code is required by the Rust library.
mod bench;
use a_engine::{
    Board, PIECES, Piece, PieceState, Time,
    realtime::{FirstLock, Handling, InputKey, RealtimeGame, RealtimeSnapshotV2, RuntimeEvent},
};
use serde::Serialize;
use std::{
    collections::HashSet,
    io::{self, Write},
};

// Exact binary64 inputs to the independent integer model. Decimal JSON
// numbers in the snapshot are also consumed by the JavaScript core.
#[derive(Serialize)]
struct Bits {
    gravity: u64,
    y: u64,
    locking: u64,
    das: u64,
    arr: u64,
    dcd: u64,
    left_das: u64,
    left_arr: u64,
    right_das: u64,
    right_arr: u64,
}

#[derive(Serialize)]
struct Scenario<'a> {
    name: &'a str,
    snapshot: &'a RealtimeSnapshotV2,
    replacement: Option<Piece>,
    bits: Bits,
    locks: &'a [FirstLock],
}

fn emit(out: &mut impl Write, name: &str, s: RealtimeSnapshotV2) {
    let game = RealtimeGame::restore(s).unwrap();
    let snapshot = game.snapshot();
    // Obtain the replacement from the real swap, independently of the
    // search's preview. A short canonical queue can refill during Hold.
    let replacement = if game.game().hold_used() {
        None
    } else {
        let mut trial = game.clone();
        trial
            .input(a_engine::realtime::InputEvent {
                at: game.now(),
                edge: a_engine::realtime::KeyEdge::Down,
                key: InputKey::Hold,
            })
            .unwrap();
        Some(trial.game().current())
    };
    let locks = game.first_locks();
    let mut seen = HashSet::new();
    for lock in &locks {
        let mut cells = lock.state.cells();
        cells.sort_unstable();
        assert!(
            seen.insert((lock.state.piece, cells, lock.spin, lock.used_hold)),
            "duplicate lock: {name}"
        );
        let mut trial = game.clone();
        let mut actual = Vec::new();
        for &input in &lock.inputs {
            assert!(input.at.ticks().is_multiple_of(5));
            for event in trial.input(input).unwrap() {
                if let RuntimeEvent::Locked {
                    at,
                    placement,
                    used_hold,
                    ..
                } = event
                {
                    actual.push((at, placement.state, placement.spin, used_hold));
                }
            }
        }
        assert_eq!(
            actual,
            [(lock.at, lock.state, lock.spin, lock.used_hold)],
            "{name} {lock:?}"
        );
    }
    assert!(!locks.is_empty(), "empty case: {name}");
    let frames = |v: f32| (f64::from((v * 10.).round()) / 10.).to_bits();
    let bits = Bits {
        gravity: snapshot.gravity.to_bits(),
        y: snapshot.falling_y.unwrap().to_bits(),
        locking: snapshot.locking.unwrap().to_bits(),
        das: frames(snapshot.handling.das),
        arr: frames(snapshot.handling.arr),
        dcd: frames(snapshot.handling.dcd),
        left_das: snapshot.left.das.unwrap().to_bits(),
        left_arr: snapshot.left.arr.unwrap().to_bits(),
        right_das: snapshot.right.das.unwrap().to_bits(),
        right_arr: snapshot.right.arr.unwrap().to_bits(),
    };
    serde_json::to_writer(
        &mut *out,
        &Scenario {
            name,
            snapshot: &snapshot,
            replacement,
            bits,
            locks: &locks,
        },
    )
    .unwrap();
    writeln!(out).unwrap();
}

fn position(p: PieceState, cols: [u64; 10], h: Handling) -> RealtimeSnapshotV2 {
    let mut s = RealtimeGame::new(42, h).unwrap().snapshot();
    s.tint = None;
    let g = &mut s.game.observable;
    g.board = cols;
    g.active = p;
    g.queue[0] = p.piece;
    g.hold_used = true;
    let board = Board {
        cols,
        ..Board::default()
    };
    g.last_was_clear = board.collides_active(&p.piece.spawn());
    s.lowest_y = p.y;
    s.falling_y = Some((if p.piece == Piece::I { 37. } else { 38. }) - f64::from(p.y) - 0.04);
    s.grounded = board.collides_active(&p.offset(0, -1));
    s
}

fn infinite() -> Handling {
    Handling {
        sdf: 41.,
        may_20g: true,
        safelock: false,
        ..Handling::default()
    }
}

fn replay() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for n in 5..=41 {
        let h = Handling {
            sdf: n as f32,
            may_20g: n % 2 == 1,
            arr: (n % 6) as f32,
            das: (n % 20 + 1) as f32,
            dcd: (n % 7) as f32 / 10.,
            safelock: n % 3 != 0,
            cancel: n % 4 != 0,
            ..Handling::default()
        };
        let mut s = position(PIECES[n % 7].spawn(), [0; 10], h);
        s.game.observable.hold_used = false;
        if n % 3 != 0 {
            s.game.observable.hold = Some(PIECES[(n + 1) % 7]);
        }
        s.now = Time::from_frame_subframe(7200, (n % 10) as u8);
        if n <= 16 {
            s.safe_lock_steps = (n % 8) as u8;
        }
        emit(&mut out, &format!("sdf-{n}"), s);
    }
    let wall = (1 << 23) - 1;
    for sdf in [5, 6, 20, 40, 41] {
        let h = Handling {
            sdf: sdf as f32,
            ..Handling::default()
        };
        let mut cols = [0; 10];
        cols[3] = wall;
        cols[6] = wall ^ (3 << 15);
        cols[7] = wall;
        let mut s = position(Piece::O.spawn(), cols, h);
        s.now = Time::from_frame_subframe(14400, 8);
        s.gravity = 0.4399999999999588;
        s.falling_y = Some(17.917997);
        emit(&mut out, &format!("well-{sdf}"), s);
    }
    for (n, piece) in PIECES.iter().enumerate().take(4) {
        let h = Handling {
            arr: if n == 0 { 0. } else { 0.1 },
            das: 1.,
            dcd: 0.6,
            cancel: n % 2 == 0,
            ..Handling::default()
        };
        let mut s = position(piece.spawn(), [0; 10], h);
        s.now = Time::from_ticks(50 * 7201 + 46);
        s.gravity = 0.02 + 0.0035 / 60.;
        s.left.held = true;
        s.left.das = Some(0.99);
        s.left.arr = Some(f64::from(n != 0) / 10.);
        s.last_horizontal = Some(InputKey::MoveLeft);
        s.soft_drop_held = n % 2 != 0;
        emit(&mut out, &format!("off-grid-{n}"), s);
    }
    let mut s = position(Piece::T.spawn(), [0; 10], Handling::default());
    s.gravity = 20.;
    s.game.observable.hold_used = false;
    s.game.observable.hold = Some(Piece::I);
    emit(&mut out, "20g", s);
    let mut s = position(
        Piece::O.spawn(),
        [0, 0, 0, 0, 1 << 19, 0, 0, 0, 0, 0],
        Handling::default(),
    );
    s.falling_y = Some(18.);
    emit(&mut out, "integer", s);
    for refill in [false, true] {
        let mut s = position(Piece::T.spawn(), [0; 10], Handling::default());
        s.game.observable.hold_used = false;
        s.game.observable.queue.truncate(1);
        if refill {
            s.game.bag_remaining.clear();
        }
        emit(&mut out, if refill { "refill" } else { "last-preview" }, s);
    }
    let mut s = position(Piece::O.spawn(), [0; 10], Handling::default());
    s.game.observable.unknown_garbage_rows = 1;
    emit(&mut out, "unknown-row", s);
    let mut s = position(
        Piece::O.spawn().offset(0, -21),
        [0; 10],
        Handling {
            arr: -0.0,
            das: 1.0,
            ..Handling::default()
        },
    );
    s.now = Time::from_ticks(42);
    s.left.held = true;
    s.left.das = Some(1.0);
    s.last_horizontal = Some(InputKey::MoveLeft);
    s.lock_resets = 15;
    emit(&mut out, "closure-zero-arr", s);
    let mut s = position(
        Piece::T.spawn().offset(0, -21),
        [0; 10],
        Handling::default(),
    );
    s.lock_resets = 15;
    s.rotation_resets = 49;
    s.total_rotations = 54;
    s.safe_lock_steps = 7;
    emit(&mut out, "natural", s);
    closed_cases(&mut out);
    hard_cases(&mut out);
}

fn closed_cases(out: &mut impl Write) {
    // Movable grounded pieces. A positive cut reaches support with
    // excess gravity and cannot reset the counters below the floor.
    // These instances allow an independent check of *every* successor.
    for piece in PIECES {
        let mut s = position(piece.spawn().offset(0, -21), [0; 10], Handling::default());
        s.gravity = 20.;
        s.lock_resets = 31;
        s.rotation_resets = 63;
        s.total_rotations = 63;
        s.safe_lock_steps = 1;
        emit(out, &format!("closure-{piece:?}"), s);
    }
    // A blocked replacement is not a lock. The starting O has two
    // distinct signatures: an immediate rotation makes an immobile Mini.
    let mut board = [0; 10];
    board[3] = 1;
    board[4] = (1 << 2) | (1 << 21);
    board[6] = 1;
    let mut s = position(Piece::O.spawn().offset(0, -21), board, Handling::default());
    s.game.observable.hold_used = false;
    s.game.observable.hold = Some(Piece::I);
    s.game.observable.last_was_clear = false;
    s.lock_resets = 31;
    s.rotation_resets = 63;
    s.total_rotations = 63;
    emit(out, "closure-spin", s);
}

fn hard_cases(out: &mut impl Write) {
    // Fixed stress surfaces from lock-frontier. The L must spend most
    // of its time in unboosted flight; the J starts after a Clutch lift.
    for (k, cols) in [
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
        (
            Piece::J,
            [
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
        ),
    ] {
        use a_engine::rules::{Spawn, resolve_spawn};
        let mut p = k.spawn();
        if let Spawn::Clutched(n) = resolve_spawn(
            &Board {
                cols,
                ..Board::default()
            },
            k,
            true,
            true,
        ) {
            p.y += n as i8;
        }
        emit(out, &format!("climb-{k:?}"), position(p, cols, infinite()));
    }
    // Reproduce the 21 input states with missing witnesses in the old
    // 5,200-board fractional-height sweep. Export the entire menu, not
    // just the 77 signatures which originally failed.
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut cols = [0; 10];
    for n in 0..5200 {
        for col in &mut cols {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *col = match n % 4 {
                0 => seed & ((1 << 18) - 1),
                1 => seed & (seed >> 11) & ((1 << 15) - 1),
                2 => seed & seed.rotate_left(13) & ((1 << 39) - 1),
                _ => seed & seed.rotate_left(8) & seed.rotate_left(27) & ((1 << 37) - 1),
            };
        }
        let k = match n {
            335 | 702 | 3754 => Piece::J,
            346 | 1162 | 4994 => Piece::L,
            406 | 1034 | 2362 | 2410 | 3094 => Piece::I,
            991 | 1098 | 1202 | 1591 | 2571 | 3675 | 4158 => Piece::T,
            2827 | 4007 | 4447 => Piece::O,
            _ => continue,
        };
        let mut b = cols;
        for (x, y) in k.spawn().cells() {
            b[x as usize] &= !(1 << y);
        }
        let mut s = position(k.spawn(), b, infinite());
        let f = [0, 7201, 10040, 14400, 24857][n % 5];
        s.now = Time::from_frame_subframe(f, (n % 10) as u8);
        s.gravity = 0.02 + f.saturating_sub(7200) as f64 * 0.0035 / 60.;
        s.falling_y = Some(17. + ((seed >> 12) % 999999 + 1) as f64 / 1e6);
        emit(out, &format!("sweep-{n}-{k:?}"), s);
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("replay") => replay(),
        Some("closure") => closed_cases(&mut io::stdout().lock()),
        Some("bench") => bench::run(),
        _ => panic!("expected replay, closure or bench"),
    }
}
