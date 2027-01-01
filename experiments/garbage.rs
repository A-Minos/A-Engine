//! cargo run --release --example lock-frontier -- garbage
//! Survivors of forward search. Inputs and incoming packets only; the
//! runtime draws both the bags and garbage holes. No opponent simulation.
use super::*;
use a_engine::{
    realtime::{IgeEvent, InputKey},
    rules::{GARBAGE_TRAVEL, GarbageInteraction},
};

fn tap(g: &mut RealtimeGame, key: InputKey) {
    for edge in [KeyEdge::Down, KeyEdge::Up] {
        let at = if key == SoftDrop && edge == KeyEdge::Up {
            g.now() + Duration::from_subframes(1)
        } else {
            g.now()
        };
        g.input(InputEvent { at, key, edge }).unwrap();
    }
}

fn keys(g: &mut RealtimeGame, word: &str) {
    for k in word.bytes() {
        tap(
            g,
            match k {
                b'A' => RotateCcw,
                b'C' => RotateCw,
                b'F' => Rotate180,
                b'L' => MoveLeft,
                b'R' => MoveRight,
                b's' => SoftDrop,
                b'H' => Hold,
                _ => unreachable!(),
            },
        );
    }
}

// H reserves the target. Inputs before '|' run when the packet is confirmed,
// the rest after it has travelled and before hard drop.
fn setup(seed: u64, piece: Piece, turns: &[(u32, &str)]) -> RealtimeGame {
    let mut g = RealtimeGame::new(
        seed,
        Handling {
            sdf: 41.,
            safelock: false,
            may_20g: true,
            ..Handling::default()
        },
    )
    .unwrap();
    let mut iid = 0;
    for &(lines, word) in turns {
        let at = g.now();
        if lines > 0 {
            iid += 1;
            g.receive_ige(IgeEvent::Interaction {
                at,
                interaction: GarbageInteraction {
                    iid,
                    ackiid: 0,
                    lines,
                },
            })
            .unwrap();
            g.receive_ige(IgeEvent::InteractionConfirm { at, iid })
                .unwrap();
        }
        let (early, late) = word.split_once('|').unwrap_or(("", word));
        keys(&mut g, early);
        let wait = if lines > 0 {
            GARBAGE_TRAVEL
        } else {
            Duration::from_logic_frames(1)
        };
        g.advance_to(at + wait).unwrap();
        keys(&mut g, late);
        tap(&mut g, HardDrop);
    }
    assert_eq!(g.game().pieces_placed() as usize, turns.len());
    tap(&mut g, Hold);
    assert!(!g.game().is_dead());
    assert_eq!(g.game().active(), piece.spawn());
    let board = g.game().board();
    let garbage = board.garbage.iter().fold(0, |m, &v| m | v).count_ones();
    assert_eq!(garbage, turns.iter().map(|t| t.0).sum::<u32>());
    let all: BTreeSet<_> = geometry(board, piece.spawn()).iter().map(cells).collect();
    assert_eq!(enumerate(board, piece.spawn(), Some(FORCE)).0, all);
    lock_bits::check(board, piece.spawn(), FORCE, &all);
    println!(
        "seed {seed}: {piece:?}, {} locks, {garbage} garbage rows, {} landings",
        turns.len(),
        all.len()
    );
    g
}

// The graph grants every descent except a one-row drop onto support at or
// above the previous low with at least `limit` rotations. If the target
// disappears, even a real route must take such a step. Then replay a route
// that meets that bound. D waits for a single row of natural gravity.
fn check_minimum(mut g: RealtimeGame, limit: u8, goal: Cells, route: &str) {
    let spawn = g.game().active();
    let reduced = enumerate(g.game().board(), spawn, Some(limit)).0;
    lock_bits::check(g.game().board(), spawn, limit, &reduced);
    assert!(!reduced.contains(&goal));
    let mut peak = 0;
    for key in route.split_inclusive('D') {
        keys(&mut g, key.trim_end_matches('D'));
        if key.ends_with('D') {
            let p = g.game().active();
            let snapshot = g.snapshot();
            assert!(!snapshot.grounded);
            peak = peak.max(snapshot.rotation_resets);
            while g.game().active() == p {
                g.advance_to(g.now() + Duration::from_subframes(1)).unwrap();
            }
            assert_eq!(g.game().active(), p.offset(0, -1));
        }
    }
    assert_eq!(peak, limit);
    assert_eq!(cells(g.ghost()), goal);
    // Raising the cutoff by one admits this exact replay.
    assert!(
        lock_bits::filter(g.game().board(), spawn, limit + 1).is_none_or(|keep| keep(&g.ghost()))
    );
    let events = g
        .input(InputEvent {
            at: g.now(),
            key: HardDrop,
            edge: KeyEdge::Down,
        })
        .unwrap();
    assert!(events.iter().any(|event| matches!(
        event, RuntimeEvent::Locked { placement, used_hold: true, .. }
        if cells(placement.state) == goal
    )));
    println!("{goal:?}: minimum peak before descent = {peak}");
}

pub(super) fn run() {
    let goal = [(7, 29), (7, 30), (8, 28), (8, 29)];
    // Reserve the second S. The last two S pieces climb above spawn to
    // extend the middle wall; the held S must cross it to reach the gap.
    let climb = setup(
        29_781,
        Piece::S,
        &[
            (0, "RRRC"),
            (0, "LLLL"),
            (0, "LLLCL"),
            (0, "LA"),
            (0, "LA"),
            (0, "LLF"),
            (0, "LLF"),
            (0, "RRRR"),
            (0, "RRR"),
            (0, "HLLLAL"),
            (0, "LLLCL"),
            (0, "RRRA"),
            (0, "RRR"),
            (0, "LLLL"),
            (0, "RRRRAR"),
            (0, "R"),
            (0, "LLAsCAsRA"),
            (0, "RRC"),
            (0, "R"),
            (0, "LLLCL"),
            (1, "LLLCL"),
            (0, "LLsRRsR"),
            (0, "LAsCAsCC"),
            (0, "LAsARCF"),
            (0, "LAsARACFAAFCCFFRFA"),
            (7, "LLLA|"),
            (8, "CLAFAAFFRFFR|"),
            (0, "AAAAFAAFAAFALAFCCFAAFFRCLAFAAFAAFAAFFRFFR"),
        ],
    );
    check_minimum(
        climb,
        44,
        goal,
        "AAAAFAAFAAFALAFCCFAAFFRCLAFAAFAAFAAFAAFAAFFRFFRRARRDDDDDDCDA",
    );
    let s = setup(
        308,
        Piece::S,
        &[
            (0, "FRRRR"),
            (0, "RCsFR"),
            (0, "RRRRsFFR"),
            (0, "LLLA"),
            (2, "CLLLLL"),
            (0, "HL"),
            (0, "ARRRRR"),
            (0, "CRRRR"),
            (0, "ARRRRRsLLAAA"),
            (0, "LLLCsRLR"),
            (0, "RRRA"),
            (0, "RRR"),
            (0, "CLL"),
            (0, "R"),
            (0, "ARRRRR"),
            (0, "ALLLLL"),
            (0, "ARRR"),
            (0, "LLLL"),
            (0, "CRR"),
            (0, "FLLA"),
            (0, "ALLLLL"),
            (5, "CLLLLLsAFACA"),
            (8, "CL"),
        ],
    );
    check_minimum(
        s.clone(),
        29,
        goal,
        "AAAAFAAFAAFAAFCCCALFRFRRFFLLLFARRRAFFRARDRDDDDCDC",
    );

    let fastest = timed_landings(s.game().board(), s.game().active(), true, true)
        .iter()
        .filter(|(pose, _, _)| cells(*pose) == goal)
        .map(|(_, _, bound)| bound)
        .min()
        .unwrap();
    assert_eq!(fastest, Duration::from_subframes(1));
    // Extra rotations are optional. Both branches enter the same last gap
    // on the same subframe; only the first can turn again after landing.
    for (turns, tail) in [(49, "A"), (50, "CF")] {
        let mut g = s.clone();
        keys(&mut g, "AAAAFAAFAAFAAFCCCALFRFRRFFLLLFARRRAFFR");
        for _ in 0..10 {
            keys(&mut g, "AC");
        }
        keys(&mut g, tail);
        // Hold infinity through both right taps to descend 1 + 4 rows
        // immediately, preserving the fractional height from the last kick.
        let at = g.now();
        g.input(InputEvent {
            at,
            key: SoftDrop,
            edge: KeyEdge::Down,
        })
        .unwrap();
        keys(&mut g, "RR");
        g.input(InputEvent {
            at,
            key: SoftDrop,
            edge: KeyEdge::Up,
        })
        .unwrap();
        tap(&mut g, RotateCw);
        let gate = PieceState {
            piece: Piece::S,
            x: 7,
            y: 29,
            rot: 0,
        };
        assert_eq!(g.game().active(), gate);
        assert_eq!(g.snapshot().rotation_resets, turns);
        let events = g.advance_to(at + fastest).unwrap();
        if turns == FORCE {
            assert!(events.iter().any(|event| matches!(
                event, RuntimeEvent::Locked { placement, .. }
                if placement.state == gate.offset(0, -1)
            )));
        } else {
            assert_eq!(g.game().active(), gate.offset(0, -1));
            tap(&mut g, RotateCw);
            assert_eq!(cells(g.game().active()), goal);
            let events = g
                .input(InputEvent {
                    at: g.now(),
                    key: HardDrop,
                    edge: KeyEdge::Down,
                })
                .unwrap();
            assert!(events.iter().any(|event| matches!(
                event, RuntimeEvent::Locked { placement, .. }
                if cells(placement.state) == goal && placement.spin == a_engine::Spin::Mini
            )));
        }
        assert_eq!(g.game().pieces_placed(), 24);
        assert_eq!(g.now(), s.now() + fastest);
    }
    println!("one beat: 49 turns before the drop allow a Mini, 50 force an early lock");
    let z = setup(
        5101,
        Piece::Z,
        &[
            (0, "RRRRR"),
            (1, "CLLLL"),
            (0, "ALL"),
            (0, "FLLLLLsFL"),
            (0, "ALLLA"),
            (0, "LLLLC"),
            (0, "HL"),
            (0, "CRRR"),
            (0, "FL"),
            (0, "ARRRRR"),
            (0, "FRRRRR"),
            (0, "ARRRRR"),
            (0, ""),
            (5, "FL"),
            (0, "LLLC"),
            (1, "ALLsCR"),
            (0, "CRR"),
            (8, "FsFACRC"),
            (4, "RR"),
        ],
    );
    check_minimum(
        z,
        28,
        [(1, 29), (1, 30), (2, 30), (2, 31)],
        "CAFFLARCRRFLFLLFFRRRFARCFRFAAAAFLFFLFFLFFLCLDDDLDLDADC",
    );
}
