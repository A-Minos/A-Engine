//! Offline first-lock verification and whole-menu timings. No network or
//! client code is required by the Rust library.
mod bench;
#[path = "../frontier_cases.rs"]
mod frontier_cases;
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
    deadline: Option<Time>,
    replacement: Option<Piece>,
    bits: Bits,
    locks: &'a [FirstLock],
}

#[derive(serde::Deserialize)]
struct Query {
    snapshot: RealtimeSnapshotV2,
    deadline: Option<Time>,
}

fn emit(out: &mut impl Write, name: &str, s: RealtimeSnapshotV2) {
    let locks = solve(out, name, s, None);
    assert!(locks > 0, "empty case: {name}");
}

fn solve(out: &mut impl Write, name: &str, s: RealtimeSnapshotV2, deadline: Option<Time>) -> usize {
    let game = RealtimeGame::restore(s).unwrap();
    let snapshot = game.snapshot();
    // Obtain the replacement from the real swap, independently of the
    // search's preview. A short canonical queue can refill during Hold.
    let replacement = if game.game().is_dead() || game.game().hold_used() {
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
    let locks = if let Some(t) = deadline {
        game.first_locks_until(t)
    } else {
        game.first_locks()
    };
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
            deadline,
            replacement,
            bits,
            locks: &locks,
        },
    )
    .unwrap();
    writeln!(out).unwrap();
    locks.len()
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
    // Exercise every combination that shares a fixed column program,
    // including absent Hold and a non-flat surface with Minis.
    for active in PIECES {
        for other in std::iter::once(None).chain(PIECES.map(Some)) {
            let mut s = position(active.spawn(), [0, 1, 3, 7, 7, 15, 3, 1, 3, 0], infinite());
            s.game.observable.hold = other;
            s.game.observable.hold_used = other.is_none();
            s.now = Time::from_frame_subframe(7200, 7);
            emit(&mut out, &format!("columns-{active:?}-{other:?}"), s);
        }
    }
    // The Mini needs eleven beats. A charge just before frame 7201
    // expires during the fall, so the last beat needs its own charge.
    let mut s = position(
        Piece::T.spawn(),
        [7, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        Handling {
            sdf: 5.,
            ..Handling::default()
        },
    );
    s.now = Time::from_logic_frame(7200);
    let before = s.now + a_engine::Duration::from_ticks(54);
    solve(&mut out, "window-cross-frame-mini", s.clone(), Some(before));
    emit(&mut out, "cross-frame-mini", s);
    // At 0.55G, five fully charged SDF 40 beats add 19.25 rows.
    // The first whole step rounds these two starts to opposite sides
    // of the Mini's entry boundary.
    for (raw, count) in [(17.74999949, 34), (17.74999951, 35)] {
        let mut s = position(
            Piece::T.spawn(),
            [7, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            Handling {
                sdf: 40.,
                ..Handling::default()
            },
        );
        s.now = Time::from_frame_subframe(7199, 2);
        s.gravity = 0.55;
        s.falling_y = Some(raw);
        s.total_rotations = 31;
        let end = s.now + a_engine::Duration::from_subframes(5);
        assert_eq!(
            solve(&mut out, &format!("window-sdf40-{raw}"), s, Some(end)),
            count
        );
    }
    // With an expiring timer a single charge would lock before the
    // final turn. Reaching a new low first lets the next tap clear it.
    let mut s = position(
        Piece::T.spawn(),
        [7, 0, 1, 0, 1, 1, 15, 1, 63, 31],
        Handling {
            sdf: 40.,
            may_20g: true,
            safelock: false,
            ..Handling::default()
        },
    );
    s.now = Time::from_frame_subframe(7201, 2);
    s.gravity = 0.48;
    s.falling_y = Some(17.39999949);
    s.lowest_y = 19;
    s.total_rotations = 53;
    s.rotation_resets = 25;
    s.lock_resets = 23;
    s.locking = Some(29.95);
    s.left.held = true;
    s.left.das = Some(9.99);
    s.left.arr = Some(1.99);
    s.last_horizontal = Some(InputKey::MoveLeft);
    assert_eq!(solve(&mut out, "sdf40-stale", s, None), 37);
    // From the benchmark: enter below the shelf after a sideways slam
    // and a charged kick, or reach the same opening by finite soft drop.
    for handling in [infinite(), Handling::default()] {
        let mut s = position(
            Piece::L.spawn(),
            [15, 0, 15, 447, 511, 255, 127, 255, 127, 7],
            handling,
        );
        s.now = Time::from_logic_frame(32);
        s.falling_y = Some(17.98);
        s.game.observable.hold = Some(Piece::I);
        s.game.observable.hold_used = false;
        if handling.may_20g {
            // The L can kick into row 5 now. Row 6 has no incoming
            // slam or kick and needs one gravity segment.
            assert_eq!(solve(&mut out, "window-shelf", s.clone(), Some(s.now)), 53);
        } else {
            // At SDF 40 the next gravity increment enables a slam.
            // Two paths arrive at that cut, but row 6 still needs a fall.
            let end = Time::from_logic_frame(7201);
            let mut late = s.clone();
            late.now = Time::from_frame_subframe(7200, 9);
            late.gravity = 0.49996;
            late.handling.sdf = 40.;
            let after = end + a_engine::Duration::from_subframes(1);
            assert_eq!(
                solve(&mut out, "window-shelf-finite", late.clone(), Some(after)),
                51
            );
            late.handling.may_20g = true;
            let before = end - a_engine::Duration::from_ticks(1);
            assert_eq!(
                solve(&mut out, "window-shelf-before", late.clone(), Some(before)),
                51
            );
            assert_eq!(
                solve(&mut out, "window-shelf-slam", late.clone(), Some(end)),
                53
            );
            assert_eq!(solve(&mut out, "shelf-40", late, None), 54);
        }
        emit(&mut out, &format!("shelf-{}", handling.sdf), s);
    }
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
    for sdf in 5..=41 {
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
        if sdf == 5 {
            // The side exit opens at +15 ticks, after this window.
            let before = s.now + a_engine::Duration::from_ticks(14);
            solve(&mut out, "window-well", s.clone(), Some(before));
        }
        emit(&mut out, &format!("well-{sdf}"), s);
    }
    // Soft 20G becomes available on beat three. Safety still forbids
    // a hard drop. Waiting from there to beat six expires the lock delay;
    // recharging after contact forces the same lock on beat five.
    let mut cols = [0; 10];
    cols[3] = wall;
    cols[4] = 1 << 6;
    cols[6] = wall;
    let mut s = position(
        Piece::O.spawn(),
        cols,
        Handling {
            sdf: 40.,
            may_20g: true,
            safelock: true,
            ..Handling::default()
        },
    );
    s.now = Time::from_frame_subframe(7200, 7);
    s.gravity = 0.49996;
    s.falling_y = Some(18.);
    s.locking = Some(29.75);
    s.lock_resets = 31;
    s.rotation_resets = 63;
    s.total_rotations = 63;
    s.safe_lock_steps = 7;
    let end = s.now + a_engine::Duration::from_subframes(6);
    assert_eq!(solve(&mut out, "window-forced", s, Some(end)), 1);
    // The O needs to cross the open shaft between two windows. Both
    // descents reach the same row, but after frame 7201 a horizontal
    // tap drops the O into the shaft before it can reach the far side.
    let mut gates = [0; 10];
    gates[3] = wall;
    gates[6] = wall ^ (3 << 19);
    gates[9] = gates[6];
    for (frame, count) in [(7199, 5), (7200, 4)] {
        let mut s = position(
            Piece::O.spawn(),
            gates,
            Handling {
                sdf: 41.,
                ..Handling::default()
            },
        );
        s.now = Time::from_frame_subframe(frame, 9);
        s.gravity = 19.999997;
        let end = Time::from_logic_frame(frame + 1);
        assert_eq!(
            solve(&mut out, &format!("window-20g-{frame}"), s, Some(end)),
            count
        );
    }
    // At 19.99996G the first right tap can leave the O suspended at y=2.
    // It reaches y=0 on the frame boundary and can cross the slit. At
    // 20G the same tap slams to y=-1, losing all three exits on the right.
    for (name, gravity, count) in [
        ("window-before-20g", 19.99996, 9),
        ("window-at-20g", 20., 6),
    ] {
        let mut s = position(
            Piece::O.spawn().offset(0, -18),
            [0, 0, 0, 0, 6, 0, 0, 9, 0, 0],
            Handling::default(),
        );
        s.now = Time::from_frame_subframe(7200, 9);
        s.gravity = gravity;
        s.lowest_y = -1;
        s.safe_lock_steps = 2;
        let end = s.now + a_engine::Duration::from_subframes(2);
        assert_eq!(solve(&mut out, name, s, Some(end)), count);
    }
    // On this surface the Mini needs a final turn near the left wall.
    // The third case crosses the effective 20G threshold at frame end.
    for (sdf, may_20g, gravity) in [(6, false, 0.02), (41, false, 0.02), (40, true, 0.49996)] {
        let mut s = position(
            Piece::T.spawn(),
            [0, 1, 0, 0, 0, 0, 0, 1, 3, 3],
            Handling {
                sdf: sdf as f32,
                may_20g,
                ..Handling::default()
            },
        );
        s.game.observable.hold_used = false;
        s.game.observable.hold = Some(Piece::O);
        s.now = Time::from_frame_subframe(7200, 9);
        s.gravity = gravity;
        if sdf == 6 {
            // Both branches can hard drop, but the Mini is still too low.
            let before = s.now + a_engine::Duration::from_subframes(7);
            solve(&mut out, "window-air", s.clone(), Some(before));
            // The same Mini takes five beats from the wall and ten
            // from Hold, starting with both left and soft drop held.
            let mut moved = s.clone();
            moved.game.observable.active = PieceState {
                piece: Piece::T,
                x: -1,
                y: 10,
                rot: 1,
            };
            moved.game.observable.hold = Some(Piece::T);
            moved.falling_y = Some(27.96);
            moved.lowest_y = 10;
            moved.total_rotations = 1;
            moved.left.held = true;
            moved.last_horizontal = Some(InputKey::MoveLeft);
            moved.soft_drop_held = true;
            emit(&mut out, "midair-mini", moved);
        } else if may_20g {
            // A shift can slam on the deadline itself, before the
            // airborne bound would allow the Mini's entry height.
            let mut late = s.clone();
            late.now = Time::from_frame_subframe(133700, 9);
            let end = late.now + a_engine::Duration::from_subframes(1);
            solve(&mut out, "window-slam-mini", late, Some(end));
        }
        emit(&mut out, &format!("open-mini-{sdf}"), s);
    }
    // The live T starts between microcells. Its two Minis need ten beats;
    // swapping to the other T restores the spawn phase and saves one beat.
    let slow = Handling {
        arr: 2.,
        das: 10.,
        dcd: 0.,
        sdf: 5.,
        safelock: false,
        ..Handling::default()
    };
    let mut s = position(Piece::T.spawn(), [7, 0, 1, 0, 31, 63, 1, 7, 7, 3], slow);
    s.game.observable.hold_used = false;
    s.game.observable.queue[1] = Piece::T;
    s.game.observable.last_was_clear = true;
    s.now = Time::from_frame_subframe(133700, 2);
    s.gravity = 0.187;
    s.falling_y = Some(17.64999949);
    s.total_rotations = 39;
    s.rotation_resets = 15;
    s.left.held = true;
    s.left.das = Some(9.99);
    s.left.arr = Some(1.99);
    s.right.arr = Some(2.);
    s.last_horizontal = Some(InputKey::MoveLeft);
    let end = s.now + a_engine::Duration::from_logic_frames(1);
    assert_eq!(solve(&mut out, "window-double-t", s, Some(end)), 72);

    // The first beat crosses 0.5G. The T has enough charge for full
    // speed while keeping a phase-resetting kick for the ninth beat.
    let mut s = position(Piece::T.spawn(), [7, 0, 1, 0, 0, 15, 31, 31, 31, 31], slow);
    s.game.observable.hold_used = false;
    s.game.observable.queue[1] = Piece::Z;
    s.now = Time::from_frame_subframe(133700, 9);
    s.gravity = 0.49999;
    s.falling_y = Some(17.9);
    s.lowest_y = 16;
    s.lock_resets = 13;
    s.rotation_resets = 46;
    s.total_rotations = 6;
    s.left.held = true;
    s.left.das = Some(9.99);
    s.left.arr = Some(1.99);
    s.last_horizontal = Some(InputKey::MoveLeft);
    s.soft_drop_held = true;
    let end = s.now + a_engine::Duration::from_logic_frames(1);
    assert_eq!(solve(&mut out, "window-boost-5", s, Some(end)), 52);

    // At less than a microcell of progress the wall kick itself
    // supplies the fraction needed to enter on beat seven.
    let mut s = position(
        Piece::T.spawn(),
        [1, 3, 1, 1, 0, 3, 1, 3, 3, 3],
        Handling {
            sdf: 21.,
            may_20g: true,
            ..slow
        },
    );
    s.game.observable.hold_used = false;
    s.game.observable.queue[1] = Piece::T;
    s.now = Time::from_ticks(676965);
    s.gravity = 0.499999;
    s.falling_y = Some(17.0000008);
    s.total_rotations = 20;
    s.rotation_resets = 18;
    s.lock_resets = 21;
    s.locking = Some(29.95);
    let end = s.now + a_engine::Duration::from_subframes(7);
    assert_eq!(solve(&mut out, "window-air-kick", s, Some(end)), 70);

    // The first fall can reach row 18. Test 4 of the clockwise Z turn
    // crosses both boundaries to row 16, opening the Mini and the rays
    // under the shelf. The one-beat closure has 17 direct and 11 late locks.
    let s = position(
        Piece::Z.spawn(),
        [0, 0, 0, 0, (1 << 17) | (1 << 19), 1 << 18, 1 << 16, 0, 0, 0],
        Handling {
            sdf: 6.,
            ..infinite()
        },
    );
    assert_eq!(
        solve(&mut out, "window-double-kick", s, Some(Time::from_ticks(5))),
        28
    );
    // Restored local charge and lifetime rotations are independent.
    // A wall kick can reset the phase after a boosted approach.
    for (piece, cols, sdf, gravity, raw, tick, low, resets, turns, total) in [
        (
            Piece::T,
            [0, 7, 7, 7, 15, 3, 3, 3, 3, 1],
            10,
            0.499999,
            17.7088,
            363105,
            17,
            5,
            44,
            7,
        ),
        (
            Piece::T,
            [31, 255, 255, 255, 511, 127, 127, 127, 127, 63],
            20,
            0.02,
            17.7,
            640365,
            16,
            6,
            48,
            11,
        ),
        (
            Piece::S,
            [31, 255, 3, 1, 143, 255, 0, 0, 127, 255],
            33,
            0.44,
            17.7088,
            3087020,
            18,
            4,
            46,
            12,
        ),
    ] {
        let mut s = position(
            piece.spawn(),
            cols,
            Handling {
                sdf: sdf as f32,
                safelock: false,
                may_20g: sdf == 20,
                ..Handling::default()
            },
        );
        s.game.observable.hold_used = piece == Piece::S;
        s.game.observable.queue[1] = Piece::Z;
        s.gravity = gravity;
        s.falling_y = Some(raw);
        s.now = Time::from_ticks(tick);
        s.lowest_y = low;
        s.lock_resets = resets;
        s.rotation_resets = turns;
        s.total_rotations = total;
        emit(&mut out, &format!("restored-boost-{sdf}"), s);
    }
    let mut columns = [0; 10];
    columns[3] = wall;
    columns[6] = wall ^ (3 << 9);
    columns[7] = wall;
    let mut s = position(Piece::O.spawn(), columns, infinite());
    s.falling_y = Some(18.0);
    emit(&mut out, "integer-well", s);

    // At an integral height the client's top row is in bounds. A raw
    // half turn there can select a different kick than the projected
    // one. Replay the actual keys, including the turns before contact.
    let mut s = position(
        Piece::J.spawn(),
        [
            301_208_782_986,
            1_078_100_001,
            78_384_662_528,
            25_787_697_224,
            360_978_579_456,
            88_055_219_217,
            4_515_311_633,
            1_209_328_165,
            40_005_271_682,
            17_215_531_307,
        ],
        Handling {
            sdf: 11.,
            may_20g: false,
            safelock: true,
            ..Handling::default()
        },
    );
    s.now = Time::from_ticks(90);
    s.gravity = 20.5;
    s.falling_y = Some(18.);
    s.lowest_y = -1;
    s.lock_resets = 31;
    s.rotation_resets = 63;
    s.total_rotations = 31;
    s.safe_lock_steps = 2;
    assert_eq!(
        solve(
            &mut out,
            "window-ceiling-kick",
            s,
            Some(Time::from_ticks(95))
        ),
        260
    );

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
    // At this cut both branches can move. All 15 post-boost resets
    // are immaterial to the resulting zero-duration terminal class.
    let mut s = position(Piece::O.spawn(), [0; 10], Handling::default());
    s.game.observable.hold_used = false;
    s.game.observable.hold = Some(Piece::O);
    assert_eq!(solve(out, "window-both", s, Some(Time::ZERO)), 18);

    let mut s = position(Piece::O.spawn(), [0; 10], Handling::default());
    s.now = Time::from_ticks(42);
    s.safe_lock_steps = 2;
    s.game.observable.board[3] = (1 << 23) - 1;
    s.game.observable.board[6] = (1 << 23) - 1;
    assert_eq!(solve(out, "window-safe", s, Some(Time::from_ticks(50))), 1);
}

fn hard_cases(out: &mut impl Write) {
    // Real openings with a second flight after the first tuck. Check the
    // entire menu both one cut before the last exits and at completion.
    // At SDF 7 and 27 a fully charged beat moves exactly two or three rows.
    let ledge = [31, 19, 64, 507, 1023, 511, 511, 1023, 127, 1023];
    let shaft = [127, 255, 159, 31, 25, 9, 0, 13, 15, 15];
    for (active, hold, cols, tick, sdf, beat, partial, full) in [
        (Piece::T, Piece::T, ledge, 15955, 6., 8, 72, 80),
        (Piece::T, Piece::T, ledge, 15955, 40., 4, 72, 80),
        (
            Piece::Z,
            Piece::T,
            [3, 3, 1, 3, 2, 0, 0, 4, 7, 0],
            3810,
            5.,
            11,
            56,
            57,
        ),
        (
            Piece::J,
            Piece::T,
            [3, 3, 64, 123, 31, 15, 15, 31, 31, 3],
            6580,
            7.,
            9,
            77,
            83,
        ),
        (Piece::I, Piece::O, shaft, 19465, 27., 6, 28, 29),
        (Piece::I, Piece::O, shaft, 19465, 36., 4, 27, 29),
        (
            Piece::S,
            Piece::T,
            [
                2046, 4095, 3071, 127, 17281, 30719, 16383, 65535, 131071, 131071,
            ],
            36925,
            20.,
            3,
            58,
            67,
        ),
        (
            Piece::T,
            Piece::I,
            [65535, 34814, 51073, 1023, 1791, 127, 255, 7167, 4095, 1023],
            39500,
            8.,
            4,
            62,
            69,
        ),
    ] {
        let mut s = position(active.spawn(), cols, Handling { sdf, ..infinite() });
        s.now = Time::from_ticks(tick);
        s.game.observable.hold = Some(hold);
        s.game.observable.hold_used = false;
        let end = s.now + a_engine::Duration::from_subframes(beat);
        assert_eq!(
            solve(out, &format!("window-ledge-{sdf}"), s.clone(), Some(end)),
            partial
        );
        assert_eq!(solve(out, &format!("ledge-{sdf}"), s, None), full);
    }
    // In these restored games the last safety step expires during the
    // fall. Some paths lock naturally; the rest still need a hard drop.
    // The airborne Spin is lost before the first legal hard drop.
    let handling = Handling {
        das: 10.,
        arr: 2.,
        dcd: 0.,
        ..infinite()
    };
    let mut s = position(
        PieceState {
            piece: Piece::S,
            rot: 2,
            x: 5,
            y: 29,
        },
        [
            87862609952,
            34896675072,
            68721606692,
            275146866756,
            17039363,
            280246617088,
            71076806816,
            67121152,
            137439379520,
            1677756416,
        ],
        handling,
    );
    s.game.observable.hold_used = false;
    s.game.observable.queue[1] = Piece::S;
    s.game.observable.last_was_clear = false;
    s.now = Time::from_ticks(4014695);
    s.gravity = 19.999997;
    s.falling_y = Some(8.7);
    s.lowest_y = 26;
    s.rotation_resets = 13;
    s.total_rotations = 67;
    s.lock_resets = 20;
    s.locking = Some(29.95);
    s.safe_lock_steps = 1;
    s.spin = a_engine::Spin::Full;
    s.left.held = true;
    s.left.das = Some(9.99);
    s.left.arr = Some(1.99);
    s.last_horizontal = Some(InputKey::MoveLeft);
    let end = s.now + a_engine::Duration::from_subframes(1);
    assert_eq!(solve(out, "window-safe-s", s, Some(end)), 220);

    let mut s = position(
        PieceState {
            piece: Piece::I,
            rot: 3,
            x: 8,
            y: 11,
        },
        [
            70464585728,
            536875024,
            29630848,
            17179871234,
            268435456,
            1208502276,
            2258633748,
            8619434112,
            13438552328,
            8730575360,
        ],
        Handling {
            sdf: 31.,
            ..handling
        },
    );
    s.game.observable.hold_used = false;
    s.game.observable.queue[1] = Piece::S;
    s.game.observable.last_was_clear = true;
    s.now = Time::from_ticks(3462670);
    s.gravity = 9.;
    s.falling_y = Some(25.96);
    s.lowest_y = 7;
    s.rotation_resets = 44;
    s.total_rotations = 8;
    s.lock_resets = 25;
    s.safe_lock_steps = 1;
    s.spin = a_engine::Spin::Mini;
    let end = s.now + a_engine::Duration::from_subframes(1);
    assert_eq!(solve(out, "window-safe-i", s, Some(end)), 147);

    // Dropping to a new low resets the counters. One route back up
    // stays below the reset cap and opens 17 exits at the 20G boundary.
    let mut s = position(
        PieceState {
            piece: Piece::S,
            rot: 0,
            x: 4,
            y: 19,
        },
        [
            275146875408,
            5368734720,
            346021691560,
            8623506688,
            278648,
            1073741824,
            77326471184,
            2440,
            141809484298,
            274947114562,
        ],
        Handling {
            sdf: 5.,
            ..handling
        },
    );
    s.now = Time::from_ticks(375045);
    s.gravity = 19.999997;
    s.falling_y = Some(18.7088);
    s.lowest_y = 17;
    s.rotation_resets = 1;
    s.total_rotations = 54;
    s.lock_resets = 25;
    let end = s.now + a_engine::Duration::from_subframes(1);
    assert_eq!(solve(out, "window-recharge", s, Some(end)), 52);

    // The six narrow gates are independently enumerated by lock-frontier.
    for (k, cols) in frontier_cases::GATES {
        let s = position(k.spawn(), cols, infinite());
        if k == Piece::L {
            // Include the first gravity cut, with later climbs still absent.
            solve(out, "window-climb", s.clone(), Some(Time::from_ticks(5)));
            // The first 12 late locks arrive on beat 451. The final
            // seven require beat 453, just beyond this deadline.
            let end = Time::from_ticks(452 * 5);
            assert_eq!(solve(out, "window-climb-late", s.clone(), Some(end)), 126);
        }
        emit(out, &format!("climb-{k:?}"), s);
    }
    let board = Board {
        cols: frontier_cases::CLUTCH_J,
        ..Board::default()
    };
    let a_engine::rules::Spawn::Clutched(lift) =
        a_engine::rules::resolve_spawn(&board, Piece::J, true, true)
    else {
        panic!("expected Clutch lift")
    };
    let pose = Piece::J.spawn().offset(0, lift as i8);
    emit(
        out,
        "climb-clutch-J",
        position(pose, board.cols, infinite()),
    );
    for (n, s) in sweep_cases() {
        let k = s.game.observable.active.piece;
        emit(out, &format!("sweep-{n}-{k:?}"), s);
    }
}

// Reproduce the 21 inputs with missing witnesses in the original
// 5,200-board fractional-height sweep.
fn sweep_cases() -> impl Iterator<Item = (usize, RealtimeSnapshotV2)> {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut cols = [0; 10];
    (0..5200).filter_map(move |n| {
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
            _ => return None,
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
        Some((n, s))
    })
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("replay") => replay(),
        Some("closure") => closed_cases(&mut io::stdout().lock()),
        Some("bench") => bench::run(),
        Some("check") => {
            let mut out = io::BufWriter::new(io::stdout().lock());
            for (i, line) in io::stdin().lines().enumerate() {
                let q: Query = serde_json::from_str(&line.unwrap()).unwrap();
                solve(&mut out, &format!("snapshot-{i}"), q.snapshot, q.deadline);
            }
        }
        _ => panic!("expected replay, closure, check or bench"),
    }
}
