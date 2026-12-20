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
