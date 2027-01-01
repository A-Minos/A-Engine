use std::fmt;

use serde::{Deserialize, Serialize};

use crate::attack::Spin;
use crate::game::{Game, GameSnapshotError, GameSnapshotV1, MoveError, PlaceResult};
use crate::movegen::{CollisionMap, Placement};
use crate::movement::{Rotation, fall, hard_drop, rotate_with, shift};
use crate::rules::{
    GARBAGE_TRAVEL, GarbageInteraction, Pending, ZeroPassthrough, ZeroPassthroughSnapshotError,
    ZeroPassthroughSnapshotV1,
};
use crate::time::Time;

mod first_lock;
pub use first_lock::{FirstLock, FirstLockTable};

struct Verified<I> {
    lock: FirstLock<I>,
    // Pose and prefix length immediately after the final soft release.
    arrival: Option<(crate::PieceState, usize)>,
}

pub const REALTIME_RULES_VERSION: u8 = 2;
const LOCK_DELAY_FRAMES: f64 = 30.0;
pub(crate) const MAX_LOCK_RESETS: u8 = 15;

fn legacy_rules_version() -> u8 {
    1
}

fn default_gravity() -> f64 {
    crate::rules::INITIAL_GRAVITY
}

pub(crate) fn height_origin(piece: crate::Piece) -> f64 {
    if piece == crate::Piece::I { 37.0 } else { 38.0 }
}

// ComputeKick tries the current raw height first. The remaining tests
// restart at floor(y) + .1 through turn 30. With ceil projection this
// changes the tested row exactly when the starting height is integral.
fn kick_row(pose: crate::PieceState, y: f64, total: u64) -> i8 {
    pose.y - i8::from(total <= 30 && y.fract() == 0.)
}

fn turn_height(from: crate::PieceState, y: f64, total: u64, rotation: Rotation) -> f64 {
    if rotation.test > 1 && total <= 30 {
        let row = kick_row(from, y, total);
        y.floor() + 0.1 + f64::from(row - rotation.state.y)
    } else {
        y + f64::from(from.y - rotation.state.y)
    }
}

// The client rounds absolute height after each step, including whole
// rows, then nudges exact integers across the ceil boundary.
fn fall_step_y(raw_y: f64, step: f64) -> f64 {
    let y = ((raw_y + step) * 1_000_000.0 + 0.5).floor() / 1_000_000.0;
    if y.fract() == 0.0 { y + 0.000001 } else { y }
}

pub(crate) fn free_fall_y(mut y: f64, mut distance: f64) -> f64 {
    // The first step rounds even a restored height to a millionth.
    // Further whole rows preserve that nonzero fraction.
    if distance >= 1.0 {
        y = fall_step_y(y, 1.0);
        let rows = distance.floor();
        if rows > 1.0 {
            y = fall_step_y(y, rows - 1.0);
        }
        distance -= rows;
    }
    if distance > 0.0 {
        fall_step_y(y, distance)
    } else {
        y
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InputKey {
    MoveLeft,
    MoveRight,
    SoftDrop,
    RotateCw,
    RotateCcw,
    Rotate180,
    Hold,
    HardDrop,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KeyEdge {
    Down,
    Up,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InputEvent {
    pub at: Time,
    pub edge: KeyEdge,
    pub key: InputKey,
}

// Keep a charge packed while choosing a route. Only the final input
// buffer needs all the individual presses and releases.
#[inline(always)]
pub(crate) fn turn_pairs(
    inputs: &mut Vec<InputEvent>,
    at: Time,
    pair: [InputKey; 2],
    pairs: usize,
) {
    let [a, b] = pair.map(|key| first_lock::tap(at, key));
    let start = inputs.len();
    let batch = [[a[0], a[1], b[0], b[1]]; 4];
    let mut written = pairs.min(batch.len());
    inputs.extend_from_slice(batch[..written].as_flattened());
    while written < pairs {
        let count = written.min(pairs - written);
        inputs.extend_from_within(start..start + 4 * count);
        written += count;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum IgeEvent {
    Interaction {
        at: Time,
        interaction: GarbageInteraction,
    },
    InteractionConfirm {
        at: Time,
        iid: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InitialActionMode {
    Off,
    Tap,
    Hold,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Handling {
    pub arr: f32,
    pub das: f32,
    pub dcd: f32,
    pub sdf: f32,
    pub safelock: bool,
    pub cancel: bool,
    pub may_20g: bool,
    pub irs: InitialActionMode,
    pub ihs: InitialActionMode,
}

impl Handling {
    pub(crate) fn instant(&self, gravity: f64, soft: bool) -> bool {
        gravity >= 20.0
            || (soft && self.may_20g && (self.sdf == 41. || gravity * f64::from(self.sdf) >= 20.0))
    }
}

impl Default for Handling {
    fn default() -> Self {
        Self {
            arr: 2.0,
            das: 10.0,
            dcd: 0.0,
            sdf: 6.0,
            safelock: true,
            cancel: true,
            may_20g: false,
            irs: InitialActionMode::Off,
            ihs: InitialActionMode::Off,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KeyChargeSnapshotV2 {
    pub held: bool,
    pub das: Option<f64>,
    pub arr: Option<f64>,
    #[serde(default, rename = "das_ticks", skip_serializing_if = "Option::is_none")]
    pub legacy_das_ticks: Option<u64>,
    #[serde(default, rename = "arr_ticks", skip_serializing_if = "Option::is_none")]
    pub legacy_arr_ticks: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InactiveGarbageSnapshotV1 {
    pub iid: u32,
    pub lines: u32,
    pub confirmed_at: Option<Time>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealtimeSnapshotV2 {
    #[serde(default = "legacy_rules_version")]
    pub rules_version: u8,
    pub falling_y: Option<f64>,
    /// Current base gravity at `now`, including all completed frame increments.
    #[serde(default = "default_gravity")]
    pub gravity: f64,
    #[serde(default)]
    pub total_rotations: u64,
    pub game: GameSnapshotV1,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tint: Option<Vec<[u8; 10]>>,
    pub handling: Handling,
    pub now: Time,
    pub spin: Spin,
    pub left: KeyChargeSnapshotV2,
    pub right: KeyChargeSnapshotV2,
    pub last_horizontal: Option<InputKey>,
    /// Read-only legacy accumulator; V1 cannot recover the official fractional height.
    #[serde(
        default,
        rename = "fall_units",
        skip_serializing_if = "Option::is_none"
    )]
    pub legacy_fall_units: Option<u64>,
    pub soft_drop_held: bool,
    pub grounded: bool,
    pub locking: Option<f64>,
    #[serde(
        default,
        rename = "lock_ticks",
        skip_serializing_if = "Option::is_none"
    )]
    pub legacy_lock_ticks: Option<u64>,
    pub lock_resets: u8,
    pub rotation_resets: u8,
    pub hit_wall: bool,
    pub safe_lock_steps: u8,
    pub lowest_y: i8,
    pub zero_passthrough: ZeroPassthroughSnapshotV1,
    pub inactive_garbage: Vec<InactiveGarbageSnapshotV1>,
    pub latest_confirmed_iid: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SnapshotError {
    IncompatibleRulesVersion(u8),
    InvalidHandling(HandlingError),
    InvalidGame(GameSnapshotError),
    InvalidZeroPassthrough(ZeroPassthroughSnapshotError),
    GameClockAhead,
    InvalidAccumulator,
    InvalidLastHorizontal,
    InvalidGroundedState,
    InvalidInactiveGarbage,
}

impl fmt::Display for SnapshotError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IncompatibleRulesVersion(version) => write!(
                formatter,
                "realtime rules version {version} is incompatible with version {REALTIME_RULES_VERSION}; legacy integer snapshots cannot resume under fractional-height rules"
            ),
            Self::InvalidHandling(error) => write!(formatter, "invalid handling: {error}"),
            Self::InvalidGame(error) => write!(formatter, "invalid game snapshot: {error}"),
            Self::InvalidZeroPassthrough(error) => {
                write!(formatter, "invalid zero-passthrough ledger: {error}")
            }
            Self::GameClockAhead => formatter.write_str("game lock clock exceeds runtime clock"),
            Self::InvalidAccumulator => formatter.write_str("runtime accumulator is out of range"),
            Self::InvalidLastHorizontal => {
                formatter.write_str("last horizontal key must be left or right")
            }
            Self::InvalidGroundedState => {
                formatter.write_str("grounded flag disagrees with active pose")
            }
            Self::InvalidInactiveGarbage => {
                formatter.write_str("inactive garbage ids must be new, ordered interactions")
            }
        }
    }
}

impl std::error::Error for SnapshotError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandlingError {
    NonFinite,
    OutOfRange,
    NotQuantized,
    UnsupportedInitialActions,
}

impl fmt::Display for HandlingError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::NonFinite => "handling values must be finite",
            Self::OutOfRange => "handling values are outside Tetra League bounds",
            Self::NotQuantized => {
                "ARR, DAS, and DCD require 0.1-frame increments; SDF must be an integer"
            }
            Self::UnsupportedInitialActions => {
                "IRS and IHS are not supported by this realtime runtime"
            }
        })
    }
}

impl std::error::Error for HandlingError {}

#[derive(Clone, Debug)]
pub enum RuntimeEvent {
    Locked {
        at: Time,
        placement: Placement,
        used_hold: bool,
        result: PlaceResult,
        interactions: Vec<GarbageInteraction>,
    },
    InteractionReceived {
        at: Time,
        iid: u32,
        lines: u32,
    },
    InteractionConfirmed {
        at: Time,
        iid: u32,
        lines: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RealtimeError {
    InvalidHandling(HandlingError),
    TimeReversed { previous: Time, now: Time },
    Move(MoveError),
    NoCanonicalMove,
    UnknownInteraction(u32),
    InvalidInteraction,
}

impl fmt::Display for RealtimeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHandling(error) => write!(formatter, "invalid handling: {error}"),
            Self::TimeReversed { previous, now } => {
                write!(
                    formatter,
                    "runtime time moved backwards from {previous:?} to {now:?}"
                )
            }
            Self::Move(error) => write!(formatter, "canonical move failed: {error:?}"),
            Self::NoCanonicalMove => formatter.write_str("active pose is not a legal lock"),
            Self::InvalidInteraction => {
                formatter.write_str("garbage interaction requires non-zero iid and lines")
            }
            Self::UnknownInteraction(iid) => {
                write!(
                    formatter,
                    "interaction_confirm references unknown iid {iid}"
                )
            }
        }
    }
}

impl std::error::Error for RealtimeError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum HorizontalDirection {
    Left,
    Right,
}

impl HorizontalDirection {
    const fn dx(self) -> i8 {
        match self {
            Self::Left => -1,
            Self::Right => 1,
        }
    }

    const fn opposite(self) -> Self {
        match self {
            Self::Left => Self::Right,
            Self::Right => Self::Left,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct KeyCharge {
    held: bool,
    das: f64,
    arr: f64,
}

#[derive(Clone, Copy, Debug)]
struct HandlingFrames {
    arr: f64,
    das: f64,
    dcd: f64,
    sdf: u64,
}

impl HandlingFrames {
    fn from_handling(handling: Handling) -> Self {
        let frames = |value: f32| f64::from((value * 10.0).round()) / 10.0;
        Self {
            arr: frames(handling.arr),
            das: frames(handling.das),
            dcd: frames(handling.dcd),
            sdf: handling.sdf.round() as u64,
        }
    }
}

#[derive(Clone)]
pub struct RealtimeGame {
    game: Game,
    handling: Handling,
    timing: HandlingFrames,
    now: Time,
    spin: Spin,
    left: KeyCharge,
    right: KeyCharge,
    last_horizontal: Option<HorizontalDirection>,
    falling_y: f64,
    gravity: f64,
    total_rotations: u64,
    soft_drop_held: bool,
    grounded: bool,
    locking: f64,
    lock_resets: u8,
    rotation_resets: u8,
    hit_wall: bool,
    safe_lock_steps: u8,
    lowest_y: i8,
    zero_passthrough: ZeroPassthrough,
    inactive_garbage: Vec<InactiveGarbageSnapshotV1>,
    latest_confirmed_iid: u32,
}
impl RealtimeGame {
    pub fn new(seed: u64, handling: Handling) -> Result<Self, RealtimeError> {
        validate_handling(handling).map_err(RealtimeError::InvalidHandling)?;
        let mut game = Game::new(seed);
        game.enable_tint();
        let lowest_y = game.active().y;
        Ok(Self {
            game,
            handling,
            timing: HandlingFrames::from_handling(handling),
            now: Time::ZERO,
            spin: Spin::None,
            left: KeyCharge::default(),
            right: KeyCharge::default(),
            last_horizontal: None,
            falling_y: 17.96,
            gravity: default_gravity(),
            total_rotations: 0,
            soft_drop_held: false,
            grounded: false,
            locking: 0.0,
            lock_resets: 0,
            rotation_resets: 0,
            hit_wall: false,
            safe_lock_steps: 0,
            lowest_y,
            zero_passthrough: ZeroPassthrough::default(),
            inactive_garbage: Vec::new(),
            latest_confirmed_iid: 0,
        })
    }

    pub fn advance_to(&mut self, now: Time) -> Result<Vec<RuntimeEvent>, RealtimeError> {
        self.advance_on(now, None)
    }

    // A witness on a regular column can reuse its collision rays up to
    // the first lock. Afterwards both board and piece may have changed.
    fn advance_on(
        &mut self,
        now: Time,
        mut columns: Option<&CollisionMap>,
    ) -> Result<Vec<RuntimeEvent>, RealtimeError> {
        if now < self.now {
            return Err(RealtimeError::TimeReversed {
                previous: self.now,
                now,
            });
        }
        if self.game.is_dead() {
            self.now = now;
            return Ok(Vec::new());
        }
        let mut events = Vec::new();
        while self.now < now {
            let ticks = (50 - self.now.ticks() % 50).min((now - self.now).ticks());
            let end = Time::from_ticks(self.now.ticks() + ticks);
            let clearance = columns.map(|map| {
                let p = self.game.active();
                (p.y - map.drop_y(&p)) as u8
            });
            if self.advance_motion(end, clearance) {
                columns = None;
                events.push(self.lock_active(end, true)?);
            }
            if end.ticks().is_multiple_of(50) {
                crate::rules::finish_gravity_frame(&mut self.gravity, end.logic_frame_floor());
            }
            if self.game.is_dead() {
                self.now = now;
            }
        }
        Ok(events)
    }

    // A search with no held horizontal keys can supply the known number
    // of clear rows. The live controller still probes after auto-repeat.
    fn advance_motion(&mut self, end: Time, clearance: Option<u8>) -> bool {
        let subframe_end = if end.ticks().is_multiple_of(50) {
            1.0
        } else {
            (end.ticks() % 50) as f64 / 50.0
        };
        let frames = subframe_end - (self.now.ticks() % 50) as f64 / 50.0;
        if clearance.is_none() {
            self.process_shift(frames);
        }
        let locked = self.process_gravity(frames, clearance);
        self.now = end;
        locked
    }

    pub fn input(&mut self, event: InputEvent) -> Result<Vec<RuntimeEvent>, RealtimeError> {
        let mut events = self.advance_to(event.at)?;
        if self.apply_edge(event.key, event.edge, None) {
            events.push(self.lock_active(event.at, false)?);
        }
        Ok(events)
    }

    // Apply a key at the current clock. A hard drop ends motion; the live
    // game also resolves the clear, garbage and next spawn at this cut.
    fn apply_edge(&mut self, key: InputKey, edge: KeyEdge, columns: Option<&CollisionMap>) -> bool {
        use InputKey::*;
        if self.game.is_dead() {
            return false;
        }
        match key {
            MoveLeft | MoveRight => {
                let direction = if key == MoveLeft {
                    HorizontalDirection::Left
                } else {
                    HorizontalDirection::Right
                };
                match edge {
                    KeyEdge::Down => self.press_horizontal(direction),
                    KeyEdge::Up => self.release_horizontal(direction),
                }
            }
            SoftDrop => self.soft_drop_held = edge == KeyEdge::Down,
            _ if edge == KeyEdge::Up => {}
            Hold => {
                if self.game.hold_active() {
                    self.spin = Spin::None;
                    self.reset_piece_timing();
                }
            }
            RotateCw | Rotate180 | RotateCcw => {
                let turns = match key {
                    RotateCw => 1,
                    Rotate180 => 2,
                    _ => 3,
                };
                self.rotate_to((self.game.active().rot + turns) % 4, columns);
            }
            HardDrop => return self.safe_lock_steps == 0,
        }
        false
    }

    pub fn receive_ige(&mut self, event: IgeEvent) -> Result<Vec<RuntimeEvent>, RealtimeError> {
        let at = match event {
            IgeEvent::Interaction { at, .. } | IgeEvent::InteractionConfirm { at, .. } => at,
        };
        let mut events = self.advance_to(at)?;
        if self.game.is_dead() {
            return Ok(events);
        }
        match event {
            IgeEvent::Interaction { interaction, .. } => {
                if interaction.iid == 0 || interaction.lines == 0 {
                    return Err(RealtimeError::InvalidInteraction);
                }
                let Some(lines) = self.zero_passthrough.incoming_once(interaction) else {
                    return Ok(events);
                };
                self.inactive_garbage.push(InactiveGarbageSnapshotV1 {
                    iid: interaction.iid,
                    lines,
                    confirmed_at: None,
                });
                events.push(RuntimeEvent::InteractionReceived {
                    at,
                    iid: interaction.iid,
                    lines,
                });
            }
            IgeEvent::InteractionConfirm { iid, .. } => {
                let Some(index) = self
                    .inactive_garbage
                    .iter()
                    .position(|packet| packet.iid == iid)
                else {
                    if iid <= self.latest_confirmed_iid {
                        return Ok(events);
                    }
                    return Err(RealtimeError::UnknownInteraction(iid));
                };
                if self.inactive_garbage[index].confirmed_at.is_some() {
                    return Ok(events);
                }
                let lines = self.inactive_garbage[index].lines;
                self.inactive_garbage[index].confirmed_at = Some(at);
                self.latest_confirmed_iid = self.latest_confirmed_iid.max(iid);
                while self
                    .inactive_garbage
                    .first()
                    .is_some_and(|packet| packet.confirmed_at.is_some())
                {
                    let packet = self.inactive_garbage.remove(0);
                    if packet.lines > 0 {
                        self.game.receive_at(
                            &[packet.lines],
                            packet.confirmed_at.expect("checked confirmed") + GARBAGE_TRAVEL,
                        );
                    }
                }
                events.push(RuntimeEvent::InteractionConfirmed { at, iid, lines });
            }
        }
        Ok(events)
    }
    fn press_horizontal(&mut self, direction: HorizontalDirection) {
        let charge = match direction {
            HorizontalDirection::Left => &mut self.left,
            HorizontalDirection::Right => &mut self.right,
        };
        *charge = KeyCharge {
            held: true,
            das: 0.0,
            arr: self.timing.arr,
        };
        self.last_horizontal = Some(direction);
        self.shift_once(direction);
    }

    fn release_horizontal(&mut self, direction: HorizontalDirection) {
        match direction {
            HorizontalDirection::Left => {
                self.left.held = false;
                self.left.das = 0.0;
                if self.handling.cancel {
                    self.right.arr = self.timing.arr;
                    self.right.das = 0.0;
                }
            }
            HorizontalDirection::Right => {
                self.right.held = false;
                self.right.das = 0.0;
                if self.handling.cancel {
                    self.left.arr = self.timing.arr;
                    self.left.das = 0.0;
                }
            }
        }
        if self.last_horizontal == Some(direction) {
            let opposite = direction.opposite();
            let opposite_held = match opposite {
                HorizontalDirection::Left => self.left.held,
                HorizontalDirection::Right => self.right.held,
            };
            if opposite_held {
                self.last_horizontal = Some(opposite);
            }
        }
    }

    fn process_shift(&mut self, frames: f64) {
        let Some(direction) = self.last_horizontal else {
            return;
        };
        let timing = self.timing;
        let charge = match direction {
            HorizontalDirection::Left => &mut self.left,
            HorizontalDirection::Right => &mut self.right,
        };
        if !charge.held || frames == 0.0 {
            return;
        }

        let remaining = (frames - (timing.das - charge.das).max(0.0)).max(0.0);
        charge.das = (charge.das + frames).min(timing.das);
        if charge.das < timing.das {
            return;
        }
        charge.arr += remaining;
        if charge.arr < timing.arr {
            return;
        }
        let shifts = if timing.arr == 0.0 {
            10
        } else {
            (charge.arr / timing.arr).floor() as u64
        };
        charge.arr -= timing.arr * shifts as f64;

        for _ in 0..shifts {
            self.shift_once(direction);
        }
    }

    // TL enables natural 20G. With May20G, held soft drop can also
    // trigger a same-timestamp slam on a successful shift or new piece.
    fn is_20g(&self, soft: bool) -> bool {
        self.handling.instant(self.gravity, soft)
    }

    fn shift_once(&mut self, direction: HorizontalDirection) -> bool {
        let Some(active) = shift(self.game.board(), self.game.active(), direction.dx()) else {
            self.hit_wall = true;
            return false;
        };
        self.hit_wall = false;
        self.shift_motion(active, None);
        self.grounded = self.is_grounded();
        true
    }

    // A restored height can skip a row on the first probe. Once that
    // step succeeds the phase is regular and every whole step crosses
    // one row. A search on a regular column already knows the bottom.
    fn slam(&mut self, bottom: Option<i8>) {
        let y = match bottom {
            Some(y) => y,
            None if self.internal_fall(1.0) => self.ghost().y,
            None => return,
        };
        let active = self.game.active();
        if y < active.y {
            let raw = free_fall_y(self.falling_y, f64::from(active.y - y));
            self.record_fall(crate::PieceState { y, ..active }, raw);
        }
    }

    #[inline(always)]
    fn shift_motion(&mut self, active: crate::PieceState, bottom: Option<i8>) {
        self.game.active = active;
        self.spin = Spin::None;
        self.lock_resets = (self.lock_resets + 1).min(31);
        if self.is_20g(self.soft_drop_held) {
            self.slam(bottom);
        }
        if self.lock_resets < MAX_LOCK_RESETS {
            self.locking = 0.0;
        }
    }

    // Natural and soft-drop distances before the rotation bonus.
    fn fall_rates(&self, gravity: f64, frames: f64) -> [f64; 2] {
        let natural = gravity * frames;
        let soft = if self.timing.sdf == 41 {
            400.0 * frames
        } else {
            natural.max(0.05) * self.timing.sdf as f64
        };
        [natural, soft]
    }

    fn process_gravity(&mut self, frames: f64, clearance: Option<u8>) -> bool {
        self.safe_lock_steps = self.safe_lock_steps.saturating_sub(1);
        let mut distance = self.fall_rates(self.gravity, frames)[self.soft_drop_held as usize];
        let force_lock = self.lock_resets >= MAX_LOCK_RESETS
            && clearance.map_or_else(|| self.is_grounded(), |rows| rows == 0);
        if force_lock {
            distance = 20.0;
        }
        if self.rotation_resets > 30 {
            distance += 0.5 * frames * f64::from(self.rotation_resets - 30);
        }
        // The charge is sampled once. The last successful step alone
        // determines the new low; any excess still probes support below.
        if let Some(rows) = clearance {
            let old_y = self.game.active().y;
            if rows != 0 && distance > 0.0 {
                let step = distance.min(f64::from(rows));
                let y = free_fall_y(self.falling_y, step);
                let mut p = self.game.active();
                p.y = (height_origin(p.piece) - y.ceil()) as i8;
                if p.y != old_y {
                    self.spin = Spin::None;
                }
                self.record_fall(p, y);
                distance -= step;
            }
            self.grounded = old_y - self.game.active().y == rows as i8;
        } else {
            while distance > 0.0 {
                let step = distance.min(1.0);
                let old_y = self.game.active().y;
                if !self.internal_fall(step) {
                    break;
                }
                if self.game.active().y != old_y {
                    self.spin = Spin::None;
                }
                distance -= step;
            }
            self.grounded = self.is_grounded();
        }
        if distance > 0.0 {
            self.locking += frames;
            return self.locking > LOCK_DELAY_FRAMES
                || force_lock
                || self.lock_resets >= MAX_LOCK_RESETS;
        }
        false
    }

    fn internal_fall(&mut self, distance: f64) -> bool {
        let y = fall_step_y(self.falling_y, distance);
        let origin = height_origin(self.game.active().piece);
        let mut probe = self.falling_y + 1.0;
        if probe.fract() == 0.0 {
            probe -= 0.000002;
        }
        let project = |y: f64| crate::PieceState {
            y: (origin - y.ceil()) as i8,
            ..self.game.active()
        };
        let active = project(y);
        if self.game.board().collides_active(&active)
            || self.game.board().collides_active(&project(probe))
        {
            return false;
        }
        self.record_fall(active, y);
        true
    }

    fn record_fall(&mut self, active: crate::PieceState, y: f64) {
        let historic_y = height_origin(active.piece) - f64::from(self.lowest_y);
        if y > historic_y {
            self.lowest_y = active.y;
            self.lock_resets = 0;
            self.rotation_resets = 0;
        }
        self.falling_y = y;
        self.game.active = active;
    }

    fn is_grounded(&self) -> bool {
        fall(self.game.board(), self.game.active()).is_none()
    }

    fn rotate_to(&mut self, target: u8, columns: Option<&CollisionMap>) -> bool {
        let board = self.game.board();
        let blocked = |p: &crate::PieceState| match columns {
            Some(map) => map.collides(p),
            None => board.collides_active(p),
        };
        let p = self.game.active();
        let row = kick_row(p, self.falling_y, self.total_rotations);
        let Some(rotation) = rotate_with(board, p, target, row, blocked) else {
            return false;
        };
        self.grounded = blocked(&rotation.state.offset(0, -1));
        self.turn_motion(rotation);
        self.apply_dcd();
        true
    }

    #[inline(always)]
    fn turn_motion(&mut self, rotation: Rotation) {
        self.falling_y = turn_height(
            self.game.active(),
            self.falling_y,
            self.total_rotations,
            rotation,
        );
        self.game.active = rotation.state;
        self.spin = rotation.spin;
        self.count_turns(1);
    }

    // A batch of in-place turns clears the delay iff its first turn does.
    fn count_turns(&mut self, turns: u8) {
        if self.lock_resets + 1 < MAX_LOCK_RESETS {
            self.locking = 0.0;
        }
        self.lock_resets = (self.lock_resets + turns).min(31);
        self.rotation_resets = (self.rotation_resets + turns).min(63);
        self.total_rotations = self.total_rotations.saturating_add(u64::from(turns));
    }

    fn lock_placement(&mut self) -> Result<Placement, RealtimeError> {
        self.slam(None);
        let state = self.game.active();
        if self.game.board().collides_active(&state) {
            return Err(RealtimeError::NoCanonicalMove);
        }
        Ok(Placement {
            state,
            spin: self.spin,
            steps: 1,
        })
    }

    fn lock_active(&mut self, at: Time, natural: bool) -> Result<RuntimeEvent, RealtimeError> {
        let placement = self.lock_placement()?;
        // The inputs already reached this pose. Searching again from the
        // endpoint loses the kick that established the spin, e.g. test 5.
        let canonical = self.game.move_token(placement, false);
        let used_hold = self.game.hold_used();
        // The wire suffix starts at the first missing confirmation. Settle it
        // together with the confirmed prefix: all lines can cancel, and a later
        // packet may already be ready. The temporary ids index the wire suffix.
        let base = self.game.next_packet_id;
        for (index, packet) in self.inactive_garbage.iter().enumerate() {
            if packet.lines > 0 {
                let arrival = packet
                    .confirmed_at
                    .map_or(Time::from_ticks(u64::MAX), |t| t + GARBAGE_TRAVEL);
                self.game
                    .pending
                    .push(Pending::new(base + index as u32, packet.lines, arrival));
            }
        }
        let result = self
            .game
            .apply_move(canonical, at)
            .map_err(RealtimeError::Move)?;
        if !self.inactive_garbage.is_empty() {
            // On a blocking clear the suffix stays in receipt order. After
            // entry, keep ready remainders (including revealed holes) in Game.
            for packet in &mut self.inactive_garbage {
                packet.lines = 0;
            }
            self.game.pending.retain(|p| {
                if p.id < base {
                    return true;
                }
                if result.lines == 0 && p.arrives_at <= at {
                    p.id = self.game.next_packet_id;
                    self.game.next_packet_id += 1;
                    return true;
                }
                self.inactive_garbage[(p.id - base) as usize].lines = p.lines;
                false
            });
            self.inactive_garbage
                .retain(|p| p.lines > 0 || p.confirmed_at.is_none());
        }
        let interactions = result
            .outcome
            .packets
            .iter()
            .filter_map(|&lines| self.zero_passthrough.outgoing(lines))
            .collect();
        self.spin = Spin::None;
        self.reset_piece_timing();
        if natural && self.handling.safelock {
            self.safe_lock_steps = 7;
        }
        Ok(RuntimeEvent::Locked {
            at,
            placement,
            used_hold,
            result,
            interactions,
        })
    }

    fn apply_dcd(&mut self) {
        if !self.hit_wall || self.timing.dcd == 0.0 {
            return;
        }
        let reduced = self.timing.das - self.timing.dcd;
        for charge in [&mut self.left, &mut self.right] {
            charge.das = charge.das.min(reduced);
            charge.arr = self.timing.arr;
        }
    }

    fn reset_piece_timing(&mut self) {
        self.apply_dcd();
        self.falling_y =
            height_origin(self.game.active().piece) - f64::from(self.game.active().y) - 0.04;
        self.total_rotations = 0;
        self.grounded = self.is_grounded();
        self.locking = 0.0;
        self.lock_resets = 0;
        self.rotation_resets = 0;
        self.hit_wall = false;
        self.lowest_y = self.game.active().y;
        if !self.game.is_dead() && self.is_20g(self.soft_drop_held) {
            self.slam(None);
            self.grounded = self.is_grounded();
        }
    }

    pub fn snapshot(&self) -> RealtimeSnapshotV2 {
        RealtimeSnapshotV2 {
            rules_version: REALTIME_RULES_VERSION,
            falling_y: Some(self.falling_y),
            gravity: self.gravity,
            total_rotations: self.total_rotations,
            game: self.game.canonical_snapshot_v1(),
            tint: self.game.board().tint.as_deref().map(|tint| {
                (0..40)
                    .map(|y| std::array::from_fn(|x| tint[x][y]))
                    .collect()
            }),
            handling: self.handling,
            now: self.now,
            spin: self.spin,
            left: KeyChargeSnapshotV2 {
                held: self.left.held,
                das: Some(self.left.das),
                arr: Some(self.left.arr),
                legacy_das_ticks: None,
                legacy_arr_ticks: None,
            },
            right: KeyChargeSnapshotV2 {
                held: self.right.held,
                das: Some(self.right.das),
                arr: Some(self.right.arr),
                legacy_das_ticks: None,
                legacy_arr_ticks: None,
            },
            last_horizontal: self.last_horizontal.map(|direction| match direction {
                HorizontalDirection::Left => InputKey::MoveLeft,
                HorizontalDirection::Right => InputKey::MoveRight,
            }),
            legacy_fall_units: None,
            soft_drop_held: self.soft_drop_held,
            grounded: self.grounded,
            locking: Some(self.locking),
            legacy_lock_ticks: None,
            lock_resets: self.lock_resets,
            rotation_resets: self.rotation_resets,
            hit_wall: self.hit_wall,
            safe_lock_steps: self.safe_lock_steps,
            lowest_y: self.lowest_y,
            zero_passthrough: self.zero_passthrough.snapshot_v1(),
            inactive_garbage: self.inactive_garbage.clone(),
            latest_confirmed_iid: self.latest_confirmed_iid,
        }
    }

    pub fn restore(snapshot: RealtimeSnapshotV2) -> Result<Self, SnapshotError> {
        if snapshot.rules_version != REALTIME_RULES_VERSION {
            return Err(SnapshotError::IncompatibleRulesVersion(
                snapshot.rules_version,
            ));
        }
        let falling_y = snapshot
            .falling_y
            .ok_or(SnapshotError::InvalidAccumulator)?;
        let locking = snapshot.locking.ok_or(SnapshotError::InvalidAccumulator)?;
        validate_handling(snapshot.handling).map_err(SnapshotError::InvalidHandling)?;
        let tint = snapshot.tint.clone();
        if snapshot.game.observable.time > snapshot.now.ticks() {
            return Err(SnapshotError::GameClockAhead);
        }
        let dead = snapshot.game.observable.dead;
        let timing = HandlingFrames::from_handling(snapshot.handling);
        let charge = |charge: KeyChargeSnapshotV2| -> Result<KeyCharge, SnapshotError> {
            let das = charge.das.ok_or(SnapshotError::InvalidAccumulator)?;
            let arr = charge.arr.ok_or(SnapshotError::InvalidAccumulator)?;
            if !das.is_finite()
                || !arr.is_finite()
                || charge.legacy_das_ticks.is_some()
                || charge.legacy_arr_ticks.is_some()
                || (!dead && (das > timing.das || (timing.arr != 0.0 && arr > timing.arr)))
            {
                return Err(SnapshotError::InvalidAccumulator);
            }
            Ok(KeyCharge {
                held: charge.held,
                das,
                arr,
            })
        };
        let left = charge(snapshot.left)?;
        let right = charge(snapshot.right)?;
        if !dead
            && (!falling_y.is_finite()
                || !snapshot.gravity.is_finite()
                || snapshot.gravity < 0.0
                || snapshot.legacy_fall_units.is_some()
                || snapshot.legacy_lock_ticks.is_some()
                || !(0.0..=LOCK_DELAY_FRAMES).contains(&locking)
                || snapshot.lock_resets > 31
                || snapshot.rotation_resets > 63
                || height_origin(snapshot.game.observable.active.piece) - falling_y.ceil()
                    != f64::from(snapshot.game.observable.active.y)
                || snapshot.safe_lock_steps > 7)
        {
            return Err(SnapshotError::InvalidAccumulator);
        }
        let last_horizontal = match snapshot.last_horizontal {
            None => None,
            Some(InputKey::MoveLeft) => Some(HorizontalDirection::Left),
            Some(InputKey::MoveRight) => Some(HorizontalDirection::Right),
            Some(_) => return Err(SnapshotError::InvalidLastHorizontal),
        };
        let zero_snapshot = &snapshot.zero_passthrough;
        let inactive_valid = snapshot.latest_confirmed_iid <= zero_snapshot.latest_incoming_iid
            && snapshot.inactive_garbage.iter().all(|packet| {
                packet.iid > 0
                    && packet.iid <= zero_snapshot.latest_incoming_iid
                    && packet
                        .confirmed_at
                        .is_none_or(|confirmed_at| confirmed_at <= snapshot.now)
            })
            && snapshot
                .inactive_garbage
                .windows(2)
                .all(|packets| packets[0].iid < packets[1].iid);
        if !inactive_valid {
            return Err(SnapshotError::InvalidInactiveGarbage);
        }
        let zero_passthrough = ZeroPassthrough::from_snapshot_v1(snapshot.zero_passthrough.clone())
            .map_err(SnapshotError::InvalidZeroPassthrough)?;
        let mut game =
            Game::from_canonical_snapshot_v1(snapshot.game).map_err(SnapshotError::InvalidGame)?;
        game.restore_tint(tint);
        let runtime = Self {
            game,
            handling: snapshot.handling,
            timing,
            now: snapshot.now,
            spin: snapshot.spin,
            left,
            right,
            last_horizontal,
            falling_y,
            gravity: snapshot.gravity,
            total_rotations: snapshot.total_rotations,
            soft_drop_held: snapshot.soft_drop_held,
            grounded: snapshot.grounded,
            locking,
            lock_resets: snapshot.lock_resets,
            rotation_resets: snapshot.rotation_resets,
            hit_wall: snapshot.hit_wall,
            safe_lock_steps: snapshot.safe_lock_steps,
            lowest_y: snapshot.lowest_y,
            zero_passthrough,
            inactive_garbage: snapshot.inactive_garbage,
            latest_confirmed_iid: snapshot.latest_confirmed_iid,
        };
        if !runtime.game.is_dead() && runtime.grounded != runtime.is_grounded() {
            return Err(SnapshotError::InvalidGroundedState);
        }
        Ok(runtime)
    }

    pub fn game(&self) -> &Game {
        &self.game
    }

    pub fn now(&self) -> Time {
        self.now
    }

    pub fn ghost(&self) -> crate::PieceState {
        hard_drop(self.game.board(), self.game.active())
    }

    pub fn pending_total(&self) -> u32 {
        self.game.pending_total()
            + self
                .inactive_garbage
                .iter()
                .map(|packet| packet.lines)
                .sum::<u32>()
    }

    fn clock(&self) -> crate::movegen::timed::Clock {
        crate::movegen::timed::Clock {
            now: self.now,
            gravity: self.gravity,
        }
    }

    fn fall_state(&self) -> crate::movegen::timed::FallState {
        crate::movegen::timed::FallState {
            raw_y: self.falling_y,
            low: self.lowest_y,
            total: self.total_rotations.min(31) as u8,
            turns: self.rotation_resets,
            resets: self.lock_resets,
        }
    }

    /// SDF ∞ first-lock bounds at the current clock, gravity and subrow height.
    pub fn timed_moves(&self) -> Vec<crate::TimedMove> {
        self.game.timed_moves_at(
            self.handling.may_20g,
            crate::movegen::timed::Start::live(self.clock(), self.fall_state()),
        )
    }

    fn releases(&self) -> smallvec::SmallVec<[InputEvent; 3]> {
        let mut releases = smallvec::SmallVec::new();
        for (key, held) in [
            (InputKey::SoftDrop, self.soft_drop_held),
            (InputKey::MoveLeft, self.left.held),
            (InputKey::MoveRight, self.right.held),
        ] {
            if held {
                releases.push(InputEvent {
                    at: self.now,
                    edge: KeyEdge::Up,
                    key,
                });
            }
        }
        releases
    }

    /// Return absolute input events only if replay from this exact state
    /// locks the requested cells, Hold branch and Spin at the planned time.
    /// Assumes SDF ∞. Consume in order without intervening
    /// inputs or garbage events. A missing witness does not rule out a move.
    pub fn timed_input_path(&self, mv: crate::LegalMove) -> Option<Vec<InputEvent>> {
        self.timed_input_paths([mv]).next()?
    }

    /// Lazily recover one [`Self::timed_input_path`] result per move, in order.
    /// Invalid or unreachable targets yield `None` without ending the iterator.
    /// Each branch shares its search and any alternative routes explored.
    /// Each path starts from this same state, not the previous path's end.
    pub fn timed_input_paths(
        &self,
        moves: impl IntoIterator<Item = crate::LegalMove>,
    ) -> impl Iterator<Item = Option<Vec<InputEvent>>> {
        let supported = self.timing.sdf == 41 && self.now.ticks().is_multiple_of(5);
        let releases = self.releases();
        let mut plan = crate::movegen::timed::planner(
            &self.game,
            self.clock(),
            self.fall_state(),
            self.handling.may_20g,
        );
        moves.into_iter().map(move |mv| {
            if !supported {
                return None;
            }
            let p = mv.placement();
            let key = crate::movegen::output_key(&p.state, p.spin);
            let (events, charges) = plan(mv, &releases)?;
            let held = self.game.hold_used() || mv.uses_hold();
            let lock = self.verify_path(key, held, events, None, &charges)?.lock;
            (lock.state.piece == p.state.piece).then_some(lock.inputs)
        })
    }

    fn verify_path<I: AsRef<[InputEvent]>>(
        &self,
        target: crate::movegen::OutputKey,
        held: bool,
        events: I,
        columns: Option<&CollisionMap>,
        charges: &[(usize, u8)],
    ) -> Option<Verified<I>> {
        let mut arrival = None;
        let mut remaining = events.as_ref();
        let deadline = remaining.last()?.at;
        let mut runtime = self.clone();
        let mut result = None;
        while let Some((&event, tail)) = remaining.split_first() {
            let mut map = columns.filter(|_| result.is_none() && runtime.game.hold_used() == held);
            if runtime.now != event.at {
                let rays = map.filter(|_| !runtime.left.held && !runtime.right.held);
                for outcome in runtime.advance_on(event.at, rays).ok()? {
                    if let RuntimeEvent::Locked {
                        at,
                        placement,
                        used_hold,
                        ..
                    } = outcome
                    {
                        if result.is_some() || at != deadline || used_hold != held {
                            return None;
                        }
                        result = Some(placement);
                        map = None;
                    }
                }
                // An unheld fall reaches the cut before its first tap.
                // A held fall also needs the release in the shared prefix.
                let release = event.key == InputKey::SoftDrop && event.edge == KeyEdge::Up;
                if event.at == deadline
                    && result.is_none()
                    && runtime.safe_lock_steps == 0
                    && runtime.game.hold_used() == held
                    && (release || !runtime.soft_drop_held)
                {
                    arrival = Some((
                        runtime.game.active(),
                        events.as_ref().len() - remaining.len() + usize::from(release),
                    ));
                }
            }
            // A flight may use a different inverse pair from the one
            // preferred at this height. Play its first pair for Spin,
            // kick phase and DCD; only identical repetitions can batch.
            use InputKey::{Rotate180, RotateCcw, RotateCw};
            if remaining.len() >= 8
                && event == remaining[4]
                && matches!(
                    (event.key, remaining[2].key),
                    (Rotate180, Rotate180) | (RotateCw, RotateCcw) | (RotateCcw, RotateCw)
                )
                && remaining[..2] == first_lock::tap(event.at, event.key)
                && remaining[2..4] == first_lock::tap(event.at, remaining[2].key)
            {
                let (pair, rest) = remaining.split_at(4);
                let from = runtime.game.active();
                let kick = kick_row(from, runtime.falling_y, runtime.total_rotations);
                runtime.apply_edge(event.key, KeyEdge::Down, map);
                let via = runtime.game.active();
                runtime.apply_edge(pair[2].key, KeyEdge::Down, map);
                remaining = rest;
                if from.rot != via.rot
                    && from.y == via.y
                    && runtime.game.active() == from
                    && (from.x == via.x || kick == from.y && runtime.total_rotations > 30)
                {
                    // The compiler knows the length of each charge it
                    // expanded. Scan only unmarked runs, e.g. copied flights.
                    let start = events.as_ref().len() - rest.len() - pair.len();
                    let n = match charges.binary_search_by_key(&start, |c| c.0) {
                        Ok(i) => usize::from(charges[i].1 - 1),
                        Err(_) => rest
                            .chunks_exact(4)
                            .take(31)
                            .take_while(|keys| *keys == pair)
                            .count(),
                    };
                    if n != 0 {
                        runtime.count_turns(2 * n as u8);
                        remaining = &rest[4 * n..];
                    }
                }
                continue;
            }
            remaining = tail;
            if runtime.apply_edge(event.key, event.edge, map) {
                // Every generated tape ends with a hard-drop tap. A
                // natural lock at this cut may already have used it up.
                if result.is_some() || event.at != deadline || runtime.game.hold_used() != held {
                    return None;
                }
                result = Some(runtime.lock_placement().ok()?);
                break;
            }
        }
        let p = result?;
        if crate::movegen::output_key(&p.state, p.spin) != target {
            return None;
        }
        Some(Verified {
            lock: FirstLock {
                at: deadline,
                state: p.state,
                spin: p.spin,
                used_hold: held,
                inputs: events,
            },
            arrival,
        })
    }

    pub fn handling(&self) -> Handling {
        self.handling
    }
}

fn validate_handling(handling: Handling) -> Result<(), HandlingError> {
    let values = [handling.arr, handling.das, handling.dcd, handling.sdf];
    if values.iter().any(|value| !value.is_finite()) {
        return Err(HandlingError::NonFinite);
    }
    if handling.arr < 0.0
        || handling.arr > 5.0
        || handling.das < 1.0
        || handling.das > 20.0
        || handling.dcd < 0.0
        || handling.dcd > 20.0
        || handling.sdf < 5.0
        || handling.sdf > 41.0
    {
        return Err(HandlingError::OutOfRange);
    }
    if [handling.arr, handling.das, handling.dcd]
        .iter()
        .any(|value| (value * 10.0).fract() != 0.0)
        || handling.sdf.fract() != 0.0
    {
        return Err(HandlingError::NotQuantized);
    }
    if handling.irs != InitialActionMode::Off || handling.ihs != InitialActionMode::Off {
        return Err(HandlingError::UnsupportedInitialActions);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_representable_replay_cut_keeps_kick_immunity() {
        let mut snap = RealtimeGame::new(42, Handling::default())
            .unwrap()
            .snapshot();
        snap.now = Time::from_ticks(u64::MAX - 5);
        snap.total_rotations = u64::MAX;
        let mut game = RealtimeGame::restore(snap).unwrap();
        let end = Time::from_ticks(u64::MAX);
        assert!(
            game.input(InputEvent {
                at: end,
                key: InputKey::RotateCw,
                edge: KeyEdge::Down,
            })
            .unwrap()
            .is_empty()
        );
        assert_eq!(game.now(), end);
        assert_eq!(game.game().active().rot, 1);
        assert_eq!(game.snapshot().total_rotations, u64::MAX);
        assert_eq!(game.snapshot().gravity, 0.02);
    }

    #[test]
    fn hard_drop_locks_canonical_move_at_input_time() {
        let mut runtime = RealtimeGame::new(7, Handling::default()).expect("valid handling");
        let at = Time::from_frame_subframe(12, 3);

        let events = runtime
            .input(InputEvent {
                at,
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .expect("hard drop");

        assert!(
            matches!(events.as_slice(), [RuntimeEvent::Locked { at: locked_at, .. }] if *locked_at == at)
        );
        assert_eq!(runtime.game().pieces_placed(), 1);
        assert_eq!(runtime.game().time(), at);
    }

    #[test]
    fn timed_input_paths_preserve_branch_order_and_validate_each_token() {
        use InputKey::*;
        let mut runtime = RealtimeGame::new(
            42,
            Handling {
                sdf: 41.0,
                may_20g: true,
                safelock: false,
                ..Handling::default()
            },
        )
        .unwrap();
        // Identical piece and target cells: only the Hold branch differs.
        *runtime.game.test_state().hold = Some(runtime.game.current());
        let at = Time::from_frame_subframe(1, 3);
        for key in [MoveLeft, MoveRight, SoftDrop] {
            runtime
                .input(InputEvent {
                    at,
                    key,
                    edge: KeyEdge::Down,
                })
                .unwrap();
        }
        let target = Placement {
            state: runtime.ghost(),
            spin: Spin::None,
            steps: 1,
        };
        let current = runtime.game.resolve_move(target, false).unwrap();
        let hold = runtime.game.resolve_move(target, true).unwrap();
        let left = Placement {
            state: target.state.offset(-1, 0),
            ..target
        };
        let shifted = runtime.game.resolve_move(left, false).unwrap();
        let other = RealtimeGame::restore(runtime.snapshot()).unwrap();
        let foreign = other.game.resolve_move(target, false).unwrap();
        let paths: Vec<_> = runtime
            .timed_input_paths([hold, current, foreign, shifted, hold])
            .collect();
        assert_eq!(paths[2], None);
        assert_eq!(paths[0], paths[4]);
        let releases = [SoftDrop, MoveLeft, MoveRight].map(|key| InputEvent {
            at,
            key,
            edge: KeyEdge::Up,
        });
        for (index, expected) in [(0, hold), (1, current), (3, shifted)] {
            let path = paths[index].as_ref().unwrap();
            assert!(path.starts_with(&releases));
            let mut replay = runtime.clone();
            let mut locks = Vec::new();
            for &input in path {
                for event in replay.input(input).unwrap() {
                    if let RuntimeEvent::Locked {
                        at,
                        placement,
                        used_hold,
                        ..
                    } = event
                    {
                        locks.push((at, placement.state, placement.spin, used_hold));
                    }
                }
            }
            let p = expected.placement();
            assert_eq!(locks, [(at, p.state, p.spin, expected.uses_hold())]);
        }
    }

    #[test]
    fn may20g_shift_into_fifth_kick_keeps_full_spin_at_lock() {
        use InputKey::*;
        let mut snapshot = RealtimeGame::new(
            42,
            Handling {
                sdf: 41.0,
                may_20g: true,
                safelock: false,
                ..Handling::default()
            },
        )
        .unwrap()
        .snapshot();
        let state = &mut snapshot.game.observable;
        state.board = [0, 0b10100, 0b1000010, 0b10000, 0b10000, 0b10000, 0, 0, 0, 0];
        state.queue[0] = crate::Piece::T;
        state.active = crate::Piece::T.spawn();
        snapshot.lowest_y = state.active.y;
        let mut runtime = RealtimeGame::restore(snapshot).unwrap();
        let mut locked = Vec::new();
        for key in [
            MoveLeft, SoftDrop, MoveRight, SoftDrop, MoveLeft, RotateCw, HardDrop,
        ] {
            let edge = if key == SoftDrop && runtime.soft_drop_held {
                KeyEdge::Up
            } else {
                KeyEdge::Down
            };
            locked.extend(
                runtime
                    .input(InputEvent {
                        at: Time::ZERO,
                        key,
                        edge,
                    })
                    .unwrap(),
            );
            if key != SoftDrop {
                runtime
                    .input(InputEvent {
                        at: Time::ZERO,
                        key,
                        edge: KeyEdge::Up,
                    })
                    .unwrap();
            }
            if key == RotateCw {
                assert_eq!(runtime.spin, Spin::Full);
                assert_eq!(runtime.game.active().y, 2);
            }
        }
        assert!(
            matches!(locked.as_slice(),[RuntimeEvent::Locked{placement,..}] if placement.spin==Spin::Full)
        );
    }

    #[test]
    fn held_soft_drop_slams_the_hold_replacement_only_with_effective_20g() {
        for (sdf, may_20g, grounded) in [
            (41.0, true, true),
            (41.0, false, false),
            (40.0, true, false),
        ] {
            let mut runtime = RealtimeGame::new(
                42,
                Handling {
                    sdf,
                    may_20g,
                    ..Handling::default()
                },
            )
            .unwrap();
            for key in [InputKey::SoftDrop, InputKey::Hold] {
                runtime
                    .input(InputEvent {
                        at: Time::ZERO,
                        key,
                        edge: KeyEdge::Down,
                    })
                    .unwrap();
            }
            assert_eq!(runtime.game().active() == runtime.ghost(), grounded);
            assert_eq!(runtime.game().pieces_placed(), 0);
            let restored = RealtimeGame::restore(runtime.snapshot()).unwrap();
            assert!(
                restored
                    .game()
                    .timed_moves(may_20g)
                    .iter()
                    .all(|m| !m.action.uses_hold())
            );
        }
    }

    #[test]
    fn unsupported_initial_action_settings_fail_closed() {
        for handling in [
            Handling {
                irs: InitialActionMode::Tap,
                ..Handling::default()
            },
            Handling {
                ihs: InitialActionMode::Hold,
                ..Handling::default()
            },
        ] {
            assert!(matches!(
                RealtimeGame::new(7, handling),
                Err(RealtimeError::InvalidHandling(
                    HandlingError::UnsupportedInitialActions
                ))
            ));
        }
    }

    #[test]
    fn handling_rejects_values_the_official_client_would_clamp() {
        for handling in [
            Handling {
                arr: 5.1,
                ..Handling::default()
            },
            Handling {
                das: 0.9,
                ..Handling::default()
            },
            Handling {
                das: 20.1,
                ..Handling::default()
            },
            Handling {
                dcd: 20.1,
                ..Handling::default()
            },
        ] {
            assert!(matches!(
                RealtimeGame::new(7, handling),
                Err(RealtimeError::InvalidHandling(HandlingError::OutOfRange))
            ));
        }
        RealtimeGame::new(
            7,
            Handling {
                arr: 5.0,
                das: 20.0,
                dcd: 20.0,
                ..Handling::default()
            },
        )
        .unwrap();
    }

    #[test]
    fn frame_aligned_advances_preserve_the_frame_loop() {
        let handling = Handling {
            sdf: 41.0,
            ..Handling::default()
        };
        let mut coarse = RealtimeGame::new(71, handling).unwrap();
        let mut fine = RealtimeGame::new(71, handling).unwrap();
        for runtime in [&mut coarse, &mut fine] {
            runtime
                .input(InputEvent {
                    at: Time::ZERO,
                    edge: KeyEdge::Down,
                    key: InputKey::SoftDrop,
                })
                .unwrap();
        }
        coarse.advance_to(Time::from_ticks(800)).unwrap();
        for tick in (50..=800).step_by(50) {
            fine.advance_to(Time::from_ticks(tick)).unwrap();
        }
        assert_eq!(coarse.snapshot(), fine.snapshot());
    }

    #[test]
    fn safelock_counts_fall_calls_not_logic_frames() {
        let mut runtime = RealtimeGame::new(
            72,
            Handling {
                sdf: 41.0,
                ..Handling::default()
            },
        )
        .unwrap();
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::SoftDrop,
            })
            .unwrap();
        let locked_at = (1..=4_000)
            .find_map(|tick| {
                runtime
                    .advance_to(Time::from_ticks(tick))
                    .unwrap()
                    .into_iter()
                    .find_map(|event| match event {
                        RuntimeEvent::Locked { at, .. } => Some(at),
                        _ => None,
                    })
            })
            .expect("natural lock");
        assert_eq!(runtime.snapshot().safe_lock_steps, 7);

        let next = Time::from_ticks(locked_at.ticks() + 1);
        runtime.advance_to(next).unwrap();
        assert_eq!(runtime.snapshot().safe_lock_steps, 6);
        runtime
            .input(InputEvent {
                at: next,
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .unwrap();
        assert_eq!(runtime.snapshot().safe_lock_steps, 6);
        assert_eq!(runtime.game().pieces_placed(), 1);
        for offset in 2..=7 {
            runtime
                .advance_to(Time::from_ticks(locked_at.ticks() + offset))
                .unwrap();
        }
        assert_eq!(runtime.snapshot().safe_lock_steps, 0);
        runtime
            .input(InputEvent {
                at: runtime.now(),
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .unwrap();
        assert_eq!(runtime.game().pieces_placed(), 2);
    }

    #[test]
    fn locked_piece_colors_survive_snapshot_roundtrip() {
        let mut runtime = RealtimeGame::new(70, Handling::default()).expect("valid handling");
        let color = runtime.game().current().index() as u8 + 1;
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .expect("hard drop");

        let tint = runtime
            .game()
            .board()
            .tint
            .as_deref()
            .expect("display tint");
        for (column, tint_column) in runtime.game().board().cols.iter().zip(tint) {
            for (y, &cell_tint) in tint_column.iter().enumerate() {
                if *column >> y & 1 == 1 {
                    assert_eq!(cell_tint, color);
                }
            }
        }

        let encoded = serde_json::to_string(&runtime.snapshot()).expect("serialize snapshot");
        let snapshot = serde_json::from_str(&encoded).expect("deserialize snapshot");
        let restored = RealtimeGame::restore(snapshot).expect("restore snapshot");
        assert_eq!(restored.game().board().tint, runtime.game().board().tint);

        let mut legacy = runtime.snapshot();
        legacy.tint = None;
        let restored = RealtimeGame::restore(legacy).expect("restore legacy snapshot");
        let tint = restored
            .game()
            .board()
            .tint
            .as_deref()
            .expect("fallback tint");
        for (column, tint_column) in restored.game().board().cols.iter().zip(tint) {
            for (y, &cell_tint) in tint_column.iter().enumerate() {
                if *column >> y & 1 == 1 {
                    assert_eq!(cell_tint, 10);
                }
            }
        }
    }

    #[test]
    fn legacy_snapshot_field_names_and_missing_cosmetics_restore() {
        let runtime = RealtimeGame::new(73, Handling::default()).unwrap();
        let mut legacy = serde_json::to_value(runtime.snapshot()).unwrap();
        let root = legacy.as_object_mut().unwrap();
        root.remove("tint");
        let game = root.get("game").unwrap().as_object().unwrap();
        assert!(game.contains_key("bag"));
        assert!(game.contains_key("bag_first"));
        assert!(!game.contains_key("bag_remaining"));
        assert!(!game.contains_key("bag_first_bag"));
        assert!(!game.contains_key("refill_budget"));
        assert!(!game.contains_key("hole_source_canonical"));
        let snapshot = serde_json::from_value(legacy.clone()).expect("legacy snapshot");
        RealtimeGame::restore(snapshot).expect("legacy restore");

        let game = legacy
            .as_object_mut()
            .unwrap()
            .get_mut("game")
            .unwrap()
            .as_object_mut()
            .unwrap();
        let bag = game.remove("bag").unwrap();
        game.insert("bag_remaining".to_owned(), bag);
        let first = game.remove("bag_first").unwrap();
        game.insert("bag_first_bag".to_owned(), first);
        game.insert("refill_budget".to_owned(), serde_json::Value::Null);
        game.insert(
            "hole_source_canonical".to_owned(),
            serde_json::Value::Bool(true),
        );
        let snapshot = serde_json::from_value(legacy.clone()).expect("modern snapshot aliases");
        RealtimeGame::restore(snapshot).expect("modern restore");

        let fields = legacy.as_object_mut().unwrap();
        for name in [
            "rules_version",
            "falling_y",
            "locking",
            "gravity",
            "total_rotations",
        ] {
            fields.remove(name);
        }
        fields.insert("fall_units".to_owned(), serde_json::json!(2_499));
        fields.insert("lock_ticks".to_owned(), serde_json::json!(0));
        for name in ["left", "right"] {
            let charge = fields.get_mut(name).unwrap().as_object_mut().unwrap();
            charge.remove("das");
            charge.remove("arr");
            charge.insert("das_ticks".to_owned(), serde_json::json!(0));
            charge.insert("arr_ticks".to_owned(), serde_json::json!(0));
        }
        let snapshot: RealtimeSnapshotV2 =
            serde_json::from_value(legacy).expect("legacy archives remain readable");
        assert_eq!(snapshot.rules_version, 1);
        let error = RealtimeGame::restore(snapshot).err().unwrap();
        assert_eq!(error, SnapshotError::IncompatibleRulesVersion(1));
        assert!(
            error
                .to_string()
                .contains("rules version 1 is incompatible")
        );
    }

    #[test]
    fn sdf_40_keeps_intermediate_rows_while_41_is_instant() {
        let soft_drop_once = |sdf| {
            let mut runtime = RealtimeGame::new(
                7,
                Handling {
                    sdf,
                    ..Handling::default()
                },
            )
            .expect("valid handling");
            let spawn_y = runtime.game().active().y;
            runtime
                .input(InputEvent {
                    at: Time::ZERO,
                    edge: KeyEdge::Down,
                    key: InputKey::SoftDrop,
                })
                .expect("hold soft drop");
            runtime
                .advance_to(Time::from_ticks(25))
                .expect("advance one SDF 40 row");
            (spawn_y, runtime.game().active().y, runtime.ghost().y)
        };

        let (spawn_y, controllable_y, floor_y) = soft_drop_once(40.0);
        assert_eq!(controllable_y, spawn_y - 2);
        assert!(controllable_y > floor_y);

        let (_, instant_y, instant_floor_y) = soft_drop_once(41.0);
        assert_eq!(instant_y, instant_floor_y);
    }
    #[test]
    fn same_timestamp_inputs_keep_caller_order() {
        let mut runtime = RealtimeGame::new(8, Handling::default()).expect("valid handling");
        let at = Time::from_frame_subframe(1, 0);

        runtime
            .input(InputEvent {
                at,
                edge: KeyEdge::Down,
                key: InputKey::MoveLeft,
            })
            .expect("left");
        assert_eq!(runtime.game().active().x, 2);

        runtime
            .input(InputEvent {
                at,
                edge: KeyEdge::Down,
                key: InputKey::MoveRight,
            })
            .expect("right");
        assert_eq!(runtime.game().active().x, 3);
    }

    #[test]
    fn held_direction_repeats_after_das_at_arr_cadence() {
        let handling = Handling {
            das: 2.0,
            arr: 1.0,
            ..Handling::default()
        };
        let mut runtime = RealtimeGame::new(9, handling).expect("valid handling");
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::MoveLeft,
            })
            .expect("initial shift");
        assert_eq!(runtime.game().active().x, 2);

        runtime
            .advance_to(Time::from_logic_frame(1))
            .expect("before DAS");
        assert_eq!(runtime.game().active().x, 2);
        runtime
            .advance_to(Time::from_logic_frame(2))
            .expect("DAS threshold");
        assert_eq!(runtime.game().active().x, 1);
        runtime
            .advance_to(Time::from_logic_frame(3))
            .expect("ARR repeat");
        assert_eq!(runtime.game().active().x, 0);
    }

    #[test]
    fn dcd_only_reduces_charge_after_a_wall_hit() {
        let handling = Handling {
            das: 2.0,
            arr: 1.0,
            dcd: 1.0,
            ..Handling::default()
        };
        let mut runtime = RealtimeGame::new(10, handling).expect("valid handling");
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::MoveLeft,
            })
            .expect("press left");
        runtime
            .advance_to(Time::from_logic_frame(1))
            .expect("partial DAS");
        runtime
            .input(InputEvent {
                at: Time::from_logic_frame(1),
                edge: KeyEdge::Down,
                key: InputKey::RotateCw,
            })
            .expect("open-space rotation");

        assert_eq!(runtime.snapshot().left.das, Some(1.0));
        assert_eq!(runtime.snapshot().left.arr, Some(1.0));
    }

    #[test]
    fn spawn_fraction_crosses_one_row_after_two_frames() {
        let mut runtime = RealtimeGame::new(10, Handling::default()).expect("valid handling");
        let spawn_y = runtime.game().active().y;

        runtime
            .advance_to(Time::from_logic_frame(1))
            .expect("before gravity threshold");
        assert_eq!(runtime.game().active().y, spawn_y);
        runtime
            .advance_to(Time::from_logic_frame(2))
            .expect("gravity threshold");
        assert_eq!(runtime.game().active().y, spawn_y - 1);
    }

    #[test]
    fn held_soft_drop_uses_configured_sdf_without_network_roundtrip() {
        let handling = Handling {
            sdf: 5.0,
            ..Handling::default()
        };
        let mut runtime = RealtimeGame::new(11, handling).expect("valid handling");
        let spawn_y = runtime.game().active().y;
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::SoftDrop,
            })
            .expect("press soft drop");
        runtime
            .advance_to(Time::from_logic_frame(1))
            .expect("first local frame");
        assert_eq!(runtime.game().active().y, spawn_y - 1);
        runtime
            .advance_to(Time::from_logic_frame(5))
            .expect("five local frames");
        assert_eq!(runtime.game().active().y, spawn_y - 2);
    }

    #[test]
    fn soft_drop_minimum_distance_is_per_positive_fall() {
        let handling = Handling {
            sdf: 5.0,
            ..Handling::default()
        };
        let mut whole = RealtimeGame::new(11, handling).expect("whole runtime");
        let mut sliced = RealtimeGame::new(11, handling).expect("sliced runtime");
        for runtime in [&mut whole, &mut sliced] {
            runtime
                .input(InputEvent {
                    at: Time::ZERO,
                    edge: KeyEdge::Down,
                    key: InputKey::SoftDrop,
                })
                .expect("press soft drop");
        }
        whole
            .advance_to(Time::from_logic_frame(4))
            .expect("whole advance");
        for subframe in 1..=40 {
            sliced
                .advance_to(Time::from_ticks(subframe * 5))
                .expect("subframe advance");
        }

        assert_eq!(whole.falling_y, 18.96);
        assert_eq!(sliced.falling_y, 27.96);
    }

    #[test]
    fn rotation_input_uses_shared_srs_primitive() {
        let mut runtime = RealtimeGame::new(12, Handling::default()).expect("valid handling");
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::RotateCw,
            })
            .expect("rotate");
        assert_eq!(runtime.game().active().rot, 1);

        runtime
            .input(InputEvent {
                at: Time::from_frame_subframe(1, 0),
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .expect("lock rotated piece");
        assert_eq!(runtime.game().pieces_placed(), 1);
    }

    #[test]
    fn hold_swaps_immediately_and_only_once_per_piece() {
        let mut runtime = RealtimeGame::new(13, Handling::default()).expect("valid handling");
        let first = runtime.game().current();
        let second = runtime.game().queue()[1];
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::Hold,
            })
            .expect("first hold");
        assert_eq!(runtime.game().hold(), Some(first));
        assert_eq!(runtime.game().current(), second);

        runtime
            .input(InputEvent {
                at: Time::from_frame_subframe(0, 1),
                edge: KeyEdge::Down,
                key: InputKey::Hold,
            })
            .expect("second hold is ignored");
        assert_eq!(runtime.game().hold(), Some(first));
        assert_eq!(runtime.game().current(), second);
    }

    #[test]
    fn grounded_piece_naturally_locks_after_thirty_frames() {
        let handling = Handling {
            sdf: 41.0,
            ..Handling::default()
        };
        let mut runtime = RealtimeGame::new(14, handling).expect("valid handling");
        runtime
            .input(InputEvent {
                at: Time::ZERO,
                edge: KeyEdge::Down,
                key: InputKey::SoftDrop,
            })
            .expect("press soft drop");
        runtime
            .advance_to(Time::from_logic_frame(1))
            .expect("reach floor");
        runtime
            .input(InputEvent {
                at: Time::from_logic_frame(1),
                edge: KeyEdge::Up,
                key: InputKey::SoftDrop,
            })
            .expect("release soft drop");

        let early = runtime
            .advance_to(Time::from_logic_frame(30))
            .expect("29 grounded frames");
        assert!(early.is_empty());
        let locked = runtime
            .advance_to(Time::from_logic_frame(31))
            .expect("30 grounded frames");
        assert!(matches!(locked.as_slice(), [RuntimeEvent::Locked { .. }]));
        assert_eq!(runtime.game().pieces_placed(), 1);
        let repeated = runtime
            .input(InputEvent {
                at: Time::from_logic_frame(31),
                edge: KeyEdge::Down,
                key: InputKey::HardDrop,
            })
            .expect("same-frame hard drop is safely ignored");
        assert!(repeated.is_empty());
        assert_eq!(runtime.game().pieces_placed(), 1);
    }

    #[test]
    fn snapshot_restore_preserves_held_keys_and_timing_accumulators() {
        let handling = Handling {
            das: 2.0,
            arr: 1.0,
            sdf: 5.0,
            ..Handling::default()
        };
        let mut original = RealtimeGame::new(15, handling).expect("valid handling");
        for key in [InputKey::MoveLeft, InputKey::SoftDrop] {
            original
                .input(InputEvent {
                    at: Time::ZERO,
                    edge: KeyEdge::Down,
                    key,
                })
                .expect("press key");
        }
        original
            .advance_to(Time::from_logic_frame(1))
            .expect("partial charges");

        let snapshot = original.snapshot();
        let mut restored = RealtimeGame::restore(snapshot.clone()).expect("valid snapshot");
        assert_eq!(restored.snapshot(), snapshot);

        for frame in 2..=4 {
            original
                .advance_to(Time::from_logic_frame(frame))
                .expect("original advance");
            restored
                .advance_to(Time::from_logic_frame(frame))
                .expect("restored advance");
            assert_eq!(restored.snapshot(), original.snapshot());
        }
    }

    #[test]
    fn dead_runtime_snapshot_remains_restorable_after_clock_advances() {
        let mut runtime = RealtimeGame::new(17, Handling::default()).expect("valid handling");
        *runtime.game.test_state().dead = true;
        runtime
            .advance_to(Time::from_logic_frame(2_000))
            .expect("dead runtime clock advances");

        let snapshot = runtime.snapshot();
        let restored = RealtimeGame::restore(snapshot.clone()).expect("restorable dead snapshot");
        assert_eq!(restored.snapshot(), snapshot);

        let mut legacy = snapshot;
        legacy.locking = Some(28_224.0);
        legacy.grounded = true;
        let restored =
            RealtimeGame::restore(legacy.clone()).expect("legacy dead snapshot is inert");
        assert_eq!(restored.snapshot(), legacy);
    }

    fn second_confirmed_first(first: u32, second: u32) -> RealtimeGame {
        let mut runtime = RealtimeGame::new(16, Handling::default()).unwrap();
        for (iid, lines) in [(1, first), (2, second)] {
            runtime
                .receive_ige(IgeEvent::Interaction {
                    at: Time::ZERO,
                    interaction: GarbageInteraction {
                        iid,
                        ackiid: 0,
                        lines,
                    },
                })
                .unwrap();
        }
        runtime
            .receive_ige(IgeEvent::InteractionConfirm {
                at: Time::ZERO,
                iid: 2,
            })
            .unwrap();
        runtime
    }

    #[test]
    fn later_confirmation_can_enter_before_the_first_confirmation() {
        let runtime = second_confirmed_first(4, 10);
        let mut runtime = RealtimeGame::restore(runtime.snapshot()).unwrap();
        let drop = |frame| InputEvent {
            at: Time::from_logic_frame(frame),
            key: InputKey::HardDrop,
            edge: KeyEdge::Down,
        };
        runtime.input(drop(19)).unwrap();
        assert_eq!(runtime.pending_total(), 14);
        runtime.input(drop(20)).unwrap();
        assert_eq!(runtime.pending_total(), 6);
        let remainder = runtime.game().pending()[0];
        assert_eq!(remainder.lines, 2);
        assert!(remainder.hole.is_some());

        let mut runtime = RealtimeGame::restore(runtime.snapshot()).unwrap();
        for iid in [2, 1] {
            runtime
                .receive_ige(IgeEvent::InteractionConfirm {
                    at: Time::from_logic_frame(21),
                    iid,
                })
                .unwrap();
        }
        assert_eq!(runtime.game().pending()[0], remainder);
        assert_eq!(runtime.game().pending()[1].lines, 4);
        runtime.input(drop(22)).unwrap();
        assert_eq!(runtime.pending_total(), 4);
        runtime.input(drop(41)).unwrap();
        assert_eq!(runtime.pending_total(), 0);
    }

    #[test]
    fn clear_cancels_unconfirmed_front_before_ready_packet() {
        let mut runtime = second_confirmed_first(6, 3);
        // Complete a double with an O, outside opener protection.
        let state = runtime.game.test_state();
        *state.pieces_placed = 20;
        state.queue[0] = crate::Piece::O;
        *state.active = crate::Piece::O.spawn();
        state.board.cols = [3, 3, 3, 3, 0, 0, 3, 3, 3, 7];
        let events = runtime
            .input(InputEvent {
                at: Time::from_logic_frame(21),
                key: InputKey::HardDrop,
                edge: KeyEdge::Down,
            })
            .unwrap();
        let [RuntimeEvent::Locked { result, .. }] = events.as_slice() else {
            panic!()
        };
        assert_eq!(
            (result.lines, result.canceled, result.garbage_in),
            (2, 1, 0)
        );
        runtime
            .receive_ige(IgeEvent::InteractionConfirm {
                at: Time::from_logic_frame(22),
                iid: 1,
            })
            .unwrap();
        let pending = runtime.game().pending();
        assert_eq!((pending[0].lines, pending[1].lines), (5, 3));
        assert_eq!(pending[1].arrives_at, Time::from_logic_frame(20));
    }

    #[test]
    fn interaction_stays_inactive_until_confirm_then_waits_twenty_frames() {
        let mut runtime = RealtimeGame::new(16, Handling::default()).expect("valid handling");
        let interaction = GarbageInteraction {
            iid: 1,
            ackiid: 0,
            lines: 4,
        };
        runtime
            .receive_ige(IgeEvent::Interaction {
                at: Time::from_logic_frame(10),
                interaction,
            })
            .expect("interaction");
        assert_eq!(runtime.game().pending_total(), 0);
        runtime
            .receive_ige(IgeEvent::Interaction {
                at: Time::from_logic_frame(11),
                interaction,
            })
            .expect("duplicate is idempotent");
        assert_eq!(runtime.game().pending_total(), 0);

        runtime
            .receive_ige(IgeEvent::InteractionConfirm {
                at: Time::from_logic_frame(12),
                iid: 1,
            })
            .expect("confirm");
        assert_eq!(runtime.game().pending_total(), 4);
        assert_eq!(
            runtime.game().pending()[0].arrives_at,
            Time::from_logic_frame(32)
        );
    }
}
