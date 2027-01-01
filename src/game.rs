//! Single-player game state: queue, hold, damage meta, garbage queue.

use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::attack::{LockClear, Meta, MetaSnapshotV1, Outcome, Spin, resolve_lock};
use crate::bag::{BagStream, BagStreamSnapshot};
use crate::board::Board;
use crate::movegen::{Placement, conservative_placements_from, placements_from};
use crate::piece::{Piece, PieceState};
use crate::rng::ParkMillerRng;
use crate::rules::{
    GARBAGE_TRAVEL, PendingQueue, Spawn, advance_garbage, cancel_against_pending, enter_garbage,
    enter_unknown_garbage, resolve_spawn,
};
use crate::time::Time;

pub use crate::rules::Pending;

static NEXT_GAME_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug)]
enum HoleSource {
    Canonical,
    Unavailable,
}

impl HoleSource {
    fn is_canonical(&self) -> bool {
        matches!(self, Self::Canonical)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PendingSnapshotV2 {
    pub lines: u32,
    pub arrives_at: u64,
    pub id: u32,
    pub hole: Option<u8>,
    #[serde(default)]
    pub revealed_at: Option<u64>,
    pub ends_packet: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservableGameV2 {
    pub board: [u64; 10],
    pub garbage: [u64; 10],
    /// Rows containing public garbage whose single hole is unresolved.
    pub unknown_garbage_rows: u64,
    pub hold: Option<Piece>,
    pub hold_used: bool,
    pub queue: Vec<Piece>,
    pub meta: MetaSnapshotV1,
    pub pending: Vec<PendingSnapshotV2>,
    pub pieces_placed: u32,
    pub gross_attack: u32,
    pub garbage_cleared: u32,
    pub sent_total: u32,
    pub time: u64,
    pub last_was_clear: bool,
    pub active: PieceState,
    pub next_packet_id: u32,
    pub dead: bool,
}
fn canonical_source_default() -> bool {
    true
}

fn is_canonical_source(value: &bool) -> bool {
    *value
}

/// Lossless snapshot for an authoritative game runtime.
///
/// `observable` preserves every V108 observable field; the remaining fields
/// are canonical hidden state and must not be exposed as a public observation.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GameSnapshotV1 {
    pub observable: ObservableGameV2,
    #[serde(rename = "bag", alias = "bag_remaining")]
    pub bag_remaining: Vec<Piece>,
    pub bag_rng_state: u32,
    pub bag_rng_draws: u64,
    pub bag_no_szo: bool,
    #[serde(rename = "bag_first", alias = "bag_first_bag")]
    pub bag_first_bag: bool,
    pub hole_rng_state: u32,
    pub hole_rng_draws: u64,
    pub last_column: Option<u8>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refill_budget: Option<u8>,
    #[serde(
        default = "canonical_source_default",
        skip_serializing_if = "is_canonical_source"
    )]
    pub hole_source_canonical: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GameSnapshotError {
    Observable(ObservableGameError),
    InvalidBag,
    InvalidBagRng,
    InvalidHoleRng,
    InvalidLastColumn,
    NonCanonicalSource,
}

impl fmt::Display for GameSnapshotError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Observable(error) => write!(formatter, "invalid observable state: {error}"),
            Self::InvalidBag => formatter.write_str("remaining bag must contain unique pieces"),
            Self::InvalidBagRng => formatter.write_str("invalid piece RNG state"),
            Self::InvalidHoleRng => formatter.write_str("invalid garbage-hole RNG state"),
            Self::InvalidLastColumn => formatter.write_str("last garbage column must be in 0..10"),
            Self::NonCanonicalSource => {
                formatter.write_str("snapshot is not an authoritative canonical source")
            }
        }
    }
}

impl std::error::Error for GameSnapshotError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObservableGameError {
    BoardOutOfRange,
    GarbageOutsideBoard,
    UnknownGarbageOutOfRange,
    UnknownGarbageOverlapsBoard,
    QueueTooLong,
    MissingCurrent,
    ActivePieceMismatch,
    InvalidRotation,
    InvalidMeta,
    MetaTimeAhead,
    EmptyPendingPacket,
    InvalidPendingHole,
    InvalidPendingReveal,
    InvalidPendingId,
    InvalidPendingBoundary,
}
impl fmt::Display for ObservableGameError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::BoardOutOfRange => "board contains cells above row 39",
            Self::GarbageOutsideBoard => "garbage plane must be a subset of occupancy",
            Self::UnknownGarbageOutOfRange => "unknown-garbage plane contains rows above row 39",
            Self::UnknownGarbageOverlapsBoard => {
                "unknown-garbage rows must not overlap known occupancy"
            }
            Self::QueueTooLong => "observable queue exceeds current plus five previews",
            Self::MissingCurrent => "live observable game must contain a current piece",
            Self::ActivePieceMismatch => "active piece must match the current queue piece",
            Self::InvalidRotation => "active rotation must be in 0..4",
            Self::InvalidMeta => "damage metadata is invalid",
            Self::MetaTimeAhead => "damage metadata advances past the game clock",
            Self::EmptyPendingPacket => "pending packets must contain at least one line",
            Self::InvalidPendingHole => "pending hole must be in 0..10",
            Self::InvalidPendingReveal => {
                "pending reveal time must accompany a revealed hole and not exceed the game clock"
            }
            Self::InvalidPendingId => "pending packet id must precede next_packet_id",
            Self::InvalidPendingBoundary => {
                "pending packet fragments must be ordered and end exactly once"
            }
        };
        formatter.write_str(message)
    }
}

impl std::error::Error for ObservableGameError {}

#[derive(Clone, Debug)]
pub struct Game {
    pub(crate) board: Board,
    pub(crate) hold: Option<Piece>,
    pub(crate) hold_used: bool,
    pub(crate) queue: Vec<Piece>,
    pub(crate) meta: Meta,
    pub(crate) pending: PendingQueue,
    pub(crate) pieces_placed: u32,
    /// Cumulative attack before cancellation.
    pub(crate) gross_attack: u32,
    /// Cumulative garbage rows removed by line clears.
    pub(crate) garbage_cleared: u32,
    /// Cumulative net lines sent (opener-phase cancel condition).
    pub(crate) sent_total: u32,
    /// Absolute time of the most recent lock. Garbage arrival and the
    /// post-margin damage multiplier both follow this wall clock.
    pub(crate) time: Time,
    /// Whether the PREVIOUS lock cleared lines, i.e. Clutch Clear
    /// eligibility. The asset writes this only in `ClearLines` and reads
    /// it in `ConsiderBlockout`, so it survives a hold: the swapped-in
    /// piece can still be rescued.
    pub(crate) last_was_clear: bool,
    /// Where the active piece actually starts. Normally its spawn pose,
    /// but a Clutch Clear lifts it above a blocked spawn and the rescued
    /// piece must START there, otherwise it has no legal moves.
    pub(crate) active: PieceState,
    game_id: u64,
    generation: u64,
    /// Next garbage packet id; identities must stay unique so a packet
    /// split by the entry cap can be tracked back to its own hole.
    pub(crate) next_packet_id: u32,
    pub(crate) dead: bool,
    /// `None` is an unlimited canonical stream; `Some(n)` permits exactly `n`
    /// publicly determined draws.
    refill_budget: Option<u8>,
    hole_source: HoleSource,
    /// Piece sequence stream (Park-Miller MINSTD). TETR.IO uses `rng`.
    bag_stream: BagStream,
    /// Garbage hole column stream (Park-Miller MINSTD). TETR.IO uses `rngex`.
    /// Consumed per-line during TakeAllDamage and per-packet at boundaries.
    hole_rng: ParkMillerRng,
    /// The receiver's current hole column, reused across packets until one
    /// is exhausted. `None` before the first packet ever enters.
    pub(crate) last_column: Option<u8>,
}

#[cfg(any(test, feature = "test-utils"))]
pub struct TestGameState<'a> {
    pub board: &'a mut Board,
    pub hold: &'a mut Option<Piece>,
    pub queue: &'a mut Vec<Piece>,
    pub meta: &'a mut Meta,
    pub pending: &'a mut PendingQueue,
    pub pieces_placed: &'a mut u32,
    pub gross_attack: &'a mut u32,
    pub garbage_cleared: &'a mut u32,
    pub sent_total: &'a mut u32,
    pub time: &'a mut Time,
    pub last_was_clear: &'a mut bool,
    pub active: &'a mut PieceState,
    pub dead: &'a mut bool,
}

#[derive(Clone, Copy, Debug)]
pub struct LegalMove {
    placement: Placement,
    hold: bool,
    game_id: u64,
    generation: u64,
}

impl LegalMove {
    pub fn placement(self) -> Placement {
        self.placement
    }

    pub fn uses_hold(self) -> bool {
        self.hold
    }
}

/// A legal move and the earliest possible delay in the relaxed input model.
#[derive(Clone, Copy, Debug)]
pub struct TimedMove {
    pub action: LegalMove,
    pub lower_bound: crate::Duration,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MoveError {
    Stale,
    Dead,
    TimeReversed { previous: Time, now: Time },
    UnresolvedBelief,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlaceResult {
    pub outcome: Outcome,
    pub lines: u32,
    /// Bit `y` is set when row `y` was cleared by this placement.
    pub cleared_rows: u64,
    pub spin: Spin,
    pub garbage_cleared: u32,
    /// Pending garbage lines cancelled by this placement's attack.
    pub canceled: u32,
    /// Attack produced before cancellation (APP accounting).
    pub gross: u32,
    /// Garbage rows that entered the board on this move.
    pub garbage_in: u32,
    pub b2b_after: i32,
    pub combo_after: i32,
}

const PREVIEWS: usize = 5;

impl Game {
    /// Create a game from a replay seed. Both piece and hole streams are
    /// Park-Miller MINSTD initialized from the same seed, matching TETR.IO's
    /// `rng = new C(seed); rngex = new C(seed)`.
    pub fn new(seed: u64) -> Self {
        let mut g = Self {
            board: Board::default(),
            hold: None,
            hold_used: false,
            queue: Vec::new(),
            meta: Meta::default(),
            pending: PendingQueue::new(),
            pieces_placed: 0,
            gross_attack: 0,
            garbage_cleared: 0,
            sent_total: 0,
            time: Time::ZERO,
            last_was_clear: false,
            active: Piece::I.spawn(),
            game_id: NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed),
            generation: 0,
            next_packet_id: 0,
            dead: false,
            refill_budget: None,
            hole_source: HoleSource::Canonical,
            bag_stream: BagStream::new(seed, false),
            hole_rng: ParkMillerRng::new(seed),
            last_column: None,
        };
        g.refill();
        g.enter_piece();
        g
    }

    pub fn snapshot_v2(&self) -> ObservableGameV2 {
        ObservableGameV2 {
            board: self.board.cols,
            garbage: self.board.garbage,
            unknown_garbage_rows: self.board.unknown_garbage_rows,
            hold: self.hold,
            hold_used: self.hold_used,
            queue: self.queue.iter().copied().take(PREVIEWS + 1).collect(),
            meta: self.meta.snapshot_v1(),
            pending: self
                .pending
                .iter()
                .map(|packet| PendingSnapshotV2 {
                    lines: packet.lines,
                    arrives_at: packet.arrives_at.ticks(),
                    id: packet.id,
                    hole: packet.hole,
                    revealed_at: packet.revealed_at.map(Time::ticks),
                    ends_packet: packet.ends_packet,
                })
                .collect(),
            pieces_placed: self.pieces_placed,
            gross_attack: self.gross_attack,
            garbage_cleared: self.garbage_cleared,
            sent_total: self.sent_total,
            time: self.time.ticks(),
            last_was_clear: self.last_was_clear,
            active: self.active,
            next_packet_id: self.next_packet_id,
            dead: self.dead,
        }
    }
    pub fn canonical_snapshot_v1(&self) -> GameSnapshotV1 {
        assert!(
            self.refill_budget.is_none() && self.hole_source.is_canonical(),
            "only authoritative games have canonical snapshots"
        );
        let bag = self.bag_stream.snapshot();
        GameSnapshotV1 {
            observable: self.snapshot_v2(),
            bag_remaining: bag.remaining,
            bag_rng_state: bag.rng_state,
            bag_rng_draws: bag.rng_draws,
            bag_no_szo: bag.no_szo,
            bag_first_bag: bag.first_bag,
            hole_rng_state: self.hole_rng.state(),
            hole_rng_draws: self.hole_rng.draws(),
            last_column: self.last_column,
            refill_budget: self.refill_budget,
            hole_source_canonical: self.hole_source.is_canonical(),
        }
    }

    pub fn from_canonical_snapshot_v1(snapshot: GameSnapshotV1) -> Result<Self, GameSnapshotError> {
        if !snapshot.hole_source_canonical || snapshot.refill_budget.is_some() {
            return Err(GameSnapshotError::NonCanonicalSource);
        }
        if snapshot.last_column.is_some_and(|column| column >= 10) {
            return Err(GameSnapshotError::InvalidLastColumn);
        }
        if ParkMillerRng::from_state(snapshot.bag_rng_state, snapshot.bag_rng_draws).is_none() {
            return Err(GameSnapshotError::InvalidBagRng);
        }
        let bag_stream = BagStream::from_snapshot(BagStreamSnapshot {
            remaining: snapshot.bag_remaining,
            rng_state: snapshot.bag_rng_state,
            rng_draws: snapshot.bag_rng_draws,
            no_szo: snapshot.bag_no_szo,
            first_bag: snapshot.bag_first_bag,
        })
        .ok_or(GameSnapshotError::InvalidBag)?;
        let hole_rng = ParkMillerRng::from_state(snapshot.hole_rng_state, snapshot.hole_rng_draws)
            .ok_or(GameSnapshotError::InvalidHoleRng)?;
        let mut game =
            Self::from_snapshot_v2(snapshot.observable).map_err(GameSnapshotError::Observable)?;
        game.refill_budget = None;
        game.hole_source = HoleSource::Canonical;
        game.bag_stream = bag_stream;
        game.hole_rng = hole_rng;
        game.last_column = snapshot.last_column;
        Ok(game)
    }

    pub fn from_snapshot_v2(snapshot: ObservableGameV2) -> Result<Self, ObservableGameError> {
        const ROW_MASK: u64 = (1 << 40) - 1;
        if snapshot.board.iter().any(|column| column & !ROW_MASK != 0)
            || snapshot
                .garbage
                .iter()
                .any(|column| column & !ROW_MASK != 0)
        {
            return Err(ObservableGameError::BoardOutOfRange);
        }
        if snapshot.unknown_garbage_rows & !ROW_MASK != 0 {
            return Err(ObservableGameError::UnknownGarbageOutOfRange);
        }
        if snapshot
            .board
            .iter()
            .any(|column| column & snapshot.unknown_garbage_rows != 0)
        {
            return Err(ObservableGameError::UnknownGarbageOverlapsBoard);
        }
        if snapshot
            .garbage
            .iter()
            .zip(snapshot.board)
            .any(|(garbage, board)| garbage & !board != 0)
        {
            return Err(ObservableGameError::GarbageOutsideBoard);
        }
        if snapshot.queue.len() > PREVIEWS + 1 {
            return Err(ObservableGameError::QueueTooLong);
        }
        if !snapshot.dead && snapshot.queue.is_empty() {
            return Err(ObservableGameError::MissingCurrent);
        }
        if snapshot.active.rot >= 4 {
            return Err(ObservableGameError::InvalidRotation);
        }
        if snapshot
            .queue
            .first()
            .is_some_and(|&piece| piece != snapshot.active.piece)
        {
            return Err(ObservableGameError::ActivePieceMismatch);
        }
        if snapshot.meta.multiplier_logic_frame
            > Time::from_ticks(snapshot.time).logic_frame_floor()
        {
            return Err(ObservableGameError::MetaTimeAhead);
        }
        let meta = Meta::from_snapshot_v1(snapshot.meta).ok_or(ObservableGameError::InvalidMeta)?;
        // Packet ids are stable across overtaking. Only fragments of the
        // same packet must be contiguous, with exactly one end marker.
        let mut ended = std::collections::HashSet::new();
        let mut fragment = None;
        for packet in &snapshot.pending {
            if packet.lines == 0 {
                return Err(ObservableGameError::EmptyPendingPacket);
            }
            if packet.hole.is_some_and(|hole| hole >= 10) {
                return Err(ObservableGameError::InvalidPendingHole);
            }
            if packet.hole.is_some() != packet.revealed_at.is_some()
                || packet
                    .revealed_at
                    .is_some_and(|revealed_at| revealed_at > snapshot.time)
            {
                return Err(ObservableGameError::InvalidPendingReveal);
            }
            if packet.id >= snapshot.next_packet_id {
                return Err(ObservableGameError::InvalidPendingId);
            }
            if fragment.is_some_and(|id| id != packet.id)
                || (packet.ends_packet && !ended.insert(packet.id))
            {
                return Err(ObservableGameError::InvalidPendingBoundary);
            }
            fragment = (!packet.ends_packet).then_some(packet.id);
        }
        if fragment.is_some() {
            return Err(ObservableGameError::InvalidPendingBoundary);
        }
        let pending = snapshot
            .pending
            .into_iter()
            .map(|packet| Pending {
                lines: packet.lines,
                arrives_at: Time::from_ticks(packet.arrives_at),
                id: packet.id,
                hole: packet.hole,
                revealed_at: packet.revealed_at.map(Time::from_ticks),
                ends_packet: packet.ends_packet,
            })
            .collect();

        Ok(Self {
            board: Board {
                cols: snapshot.board,
                garbage: snapshot.garbage,
                unknown_garbage_rows: snapshot.unknown_garbage_rows,
                tint: None,
            },
            hold: snapshot.hold,
            hold_used: snapshot.hold_used,
            queue: snapshot.queue,
            meta,
            pending,
            pieces_placed: snapshot.pieces_placed,
            gross_attack: snapshot.gross_attack,
            garbage_cleared: snapshot.garbage_cleared,
            sent_total: snapshot.sent_total,
            time: Time::from_ticks(snapshot.time),
            last_was_clear: snapshot.last_was_clear,
            active: snapshot.active,
            game_id: NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed),
            generation: 0,
            next_packet_id: snapshot.next_packet_id,
            dead: snapshot.dead,
            refill_budget: Some(0),
            hole_source: HoleSource::Unavailable,
            bag_stream: BagStream::new(1, false),
            hole_rng: ParkMillerRng::new(1),
            last_column: None,
        })
    }

    pub fn observable_snapshot(&self) -> Self {
        let mut snapshot = self.clone();
        snapshot.queue.truncate(PREVIEWS + 1);
        snapshot.refill_budget = Some(0);
        snapshot.hole_source = HoleSource::Unavailable;
        snapshot.bag_stream = BagStream::new(1, false);
        snapshot.hole_rng = ParkMillerRng::new(1);
        snapshot.last_column = None;
        snapshot.board.tint = None;
        snapshot.game_id = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
        snapshot.generation = 0;
        snapshot
    }
    pub(crate) fn enable_offline_branch_scenario(
        &mut self,
        seed: u64,
        possible_mask: u8,
        remaining_count: usize,
        last_column: Option<u8>,
    ) -> bool {
        let Some(bag_stream) = BagStream::from_public_belief(seed, possible_mask, remaining_count)
        else {
            return false;
        };
        self.refill_budget = None;
        self.hole_source = HoleSource::Canonical;
        self.bag_stream = bag_stream;
        self.hole_rng = ParkMillerRng::new(seed);
        self.last_column = last_column;
        self.game_id = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
        self.generation = 0;
        true
    }

    pub(crate) fn enable_public_singleton_refill(&mut self, piece: Piece) {
        if self.refill_budget != Some(0) {
            return;
        }
        let mask = 1 << piece.index();
        self.bag_stream = BagStream::from_remaining_mask(1, mask)
            .expect("one canonical piece is a valid remaining bag");
        self.refill_budget = Some(1);
    }

    fn refill(&mut self) {
        while self.queue.len() < PREVIEWS + 1 {
            if self.refill_budget == Some(0) {
                break;
            }
            self.queue.push(self.bag_stream.draw());
            if let Some(remaining) = &mut self.refill_budget {
                *remaining -= 1;
            }
        }
    }

    pub fn current_opt(&self) -> Option<Piece> {
        self.queue.first().copied()
    }

    pub fn current(&self) -> Piece {
        self.current_opt()
            .expect("seeded game queue is never empty")
    }

    fn enter_piece(&mut self) {
        let Some(piece) = self.current_opt() else {
            return;
        };
        if let Some(active) = self.spawn_pose(piece) {
            self.active = active;
        } else {
            self.active = piece.spawn();
            self.dead = true;
        }
    }

    fn spawn_pose(&self, piece: Piece) -> Option<PieceState> {
        match resolve_spawn(&self.board, piece, self.last_was_clear, true) {
            Spawn::Clear => Some(piece.spawn()),
            Spawn::Clutched(lift) => Some(piece.spawn().offset(0, lift as i8)),
            Spawn::BlockedOut => None,
        }
    }

    pub fn hold_piece_opt(&self) -> Option<Piece> {
        self.hold
            .or_else(|| self.queue.get(1).copied())
            .or_else(|| {
                // With a one-piece queue, swapping into an empty Hold draws
                // the replacement during refill. Respect public preview limits.
                (self.queue.len() == 1 && self.refill_budget != Some(0))
                    .then(|| self.bag_stream.clone().draw())
            })
    }

    pub fn hold_piece(&self) -> Piece {
        self.hold_piece_opt()
            .expect("seeded game always has a hold replacement")
    }

    pub(crate) fn hold_active(&mut self) -> bool {
        if self.dead || self.hold_used || self.queue.is_empty() {
            return false;
        }
        self.swap_hold();
        true
    }

    fn swap_hold(&mut self) {
        let cur = self.queue[0];
        match self.hold {
            Some(h) => {
                self.queue[0] = h;
            }
            None => {
                self.queue.remove(0);
            }
        }
        self.hold = Some(cur);
        self.hold_used = true;
        self.refill();
        self.enter_piece();
    }

    pub fn board(&self) -> &Board {
        &self.board
    }

    /// Fill or empty one cell of the board for deterministic contract fixtures.
    /// Callers own board legality and attack-state consistency.
    pub fn set_cell(&mut self, x: usize, y: usize, filled: bool) {
        assert!(
            x < 10 && y < 40,
            "cell ({x}, {y}) is outside the 40x10 field"
        );
        if filled {
            self.board.cols[x] |= 1 << y;
        } else {
            self.board.cols[x] &= !(1 << y);
        }
        self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
    }

    pub fn hold(&self) -> Option<Piece> {
        self.hold
    }

    pub fn queue(&self) -> &[Piece] {
        &self.queue
    }
    pub fn hold_used(&self) -> bool {
        self.hold_used
    }

    /// Swap two visible preview slots while preserving the canonical hidden
    /// piece and garbage streams for deterministic causal fixtures.
    ///
    /// Slot zero is the active piece and cannot be moved. Callers must keep
    /// the swap inside one public bag support.
    pub fn swap_preview_slots(&mut self, first: usize, second: usize) {
        assert!(
            first > 0 && second > 0 && first < self.queue.len() && second < self.queue.len(),
            "preview slots must be inside 1..{}",
            self.queue.len()
        );
        self.queue.swap(first, second);
        self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
    }

    pub fn meta(&self) -> Meta {
        self.meta
    }

    pub fn pending(&self) -> &[Pending] {
        &self.pending
    }

    pub fn pieces_placed(&self) -> u32 {
        self.pieces_placed
    }
    pub fn gross_attack(&self) -> u32 {
        self.gross_attack
    }

    pub fn garbage_cleared(&self) -> u32 {
        self.garbage_cleared
    }

    pub fn sent_total(&self) -> u32 {
        self.sent_total
    }

    pub fn time(&self) -> Time {
        self.time
    }

    pub fn last_was_clear(&self) -> bool {
        self.last_was_clear
    }

    pub fn active(&self) -> PieceState {
        self.active
    }

    pub fn is_dead(&self) -> bool {
        self.dead
    }

    pub fn last_column(&self) -> Option<u8> {
        self.last_column
    }

    pub fn canonical_rng_draws(&self) -> (u64, u64) {
        (self.bag_stream.draws(), self.hole_rng.draws())
    }

    pub fn enable_tint(&mut self) {
        self.board.tint = Some(Box::new([[0; 40]; 10]));
    }

    pub(crate) fn restore_tint(&mut self, rows: Option<Vec<[u8; 10]>>) {
        let mut tint = Box::new([[0; 40]; 10]);
        if let Some(rows) = rows.filter(|rows| rows.len() == 40) {
            for (y, row) in rows.into_iter().enumerate() {
                for (x, color) in row.into_iter().enumerate() {
                    tint[x][y] = color;
                }
            }
        }
        for (x, column) in tint.iter_mut().enumerate() {
            for (y, color) in column.iter_mut().enumerate() {
                let occupied = self.board.cols[x] >> y & 1 == 1;
                if !occupied {
                    *color = 0;
                } else if !(1..=10).contains(color) {
                    *color = if self.board.garbage[x] >> y & 1 == 1 {
                        8
                    } else {
                        10
                    };
                }
            }
        }
        self.board.tint = Some(tint);
    }
    #[cfg(any(test, feature = "test-utils"))]
    pub fn test_state(&mut self) -> TestGameState<'_> {
        self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
        TestGameState {
            board: &mut self.board,
            hold: &mut self.hold,
            queue: &mut self.queue,
            meta: &mut self.meta,
            pending: &mut self.pending,
            pieces_placed: &mut self.pieces_placed,
            gross_attack: &mut self.gross_attack,
            garbage_cleared: &mut self.garbage_cleared,
            sent_total: &mut self.sent_total,
            time: &mut self.time,
            last_was_clear: &mut self.last_was_clear,
            active: &mut self.active,
            dead: &mut self.dead,
        }
    }

    // A Hold branch has the same terrain and last-clear flag. Only the
    // entering piece changes; generating moves need not draw from the bag.
    pub(crate) fn branch_start(&self, hold: bool) -> Option<PieceState> {
        if self.dead || self.current_opt().is_none() {
            return None;
        }
        if !hold {
            return Some(self.active);
        }
        if self.hold_used {
            return None;
        }
        self.spawn_pose(self.hold_piece_opt()?)
    }

    pub(crate) fn move_token(&self, placement: Placement, hold: bool) -> LegalMove {
        LegalMove {
            placement,
            hold,
            game_id: self.game_id,
            generation: self.generation,
        }
    }

    pub fn legal_moves(&self) -> Vec<LegalMove> {
        self.moves_with(placements_from)
    }

    fn moves_with(&self, generate: fn(&Board, PieceState) -> Vec<Placement>) -> Vec<LegalMove> {
        let mut moves = Vec::new();
        for hold in [false, true] {
            if let Some(spawn) = self.branch_start(hold) {
                moves.extend(
                    generate(&self.board, spawn)
                        .into_iter()
                        .map(|p| self.move_token(p, hold)),
                );
            }
        }
        moves
    }

    /// SDF ∞ lower bounds at the last lock time under the league schedule.
    /// Use `RealtimeGame::timed_moves` for a live or restored active piece.
    pub fn timed_moves(&self, may_20g: bool) -> Vec<TimedMove> {
        self.timed_moves_at(
            may_20g,
            crate::movegen::timed::Start::fresh(crate::movegen::timed::Clock::league(self.time)),
        )
    }

    pub(crate) fn timed_moves_at(
        &self,
        may_20g: bool,
        start: crate::movegen::timed::Start,
    ) -> Vec<TimedMove> {
        let mut moves = Vec::new();
        for hold in [false, true] {
            let Some(spawn) = self.branch_start(hold) else {
                continue;
            };
            let menu = crate::movegen::timed_landings_at(&self.board, spawn, hold, may_20g, start);
            if menu.landings.is_empty() {
                continue;
            }
            let placements = crate::movegen::with_steps(&self.board, spawn, menu.landings.len());
            moves.extend(placements.into_iter().map(|p| TimedMove {
                action: self.move_token(p, hold),
                lower_bound: menu.delay(p.state, p.spin),
            }));
        }
        moves
    }

    pub(crate) fn conservative_public_legal_moves(&self) -> Vec<LegalMove> {
        if self.board.unknown_garbage_rows == 0 {
            self.legal_moves()
        } else {
            self.moves_with(conservative_placements_from)
        }
    }

    pub fn resolve_move(&self, placement: Placement, hold: bool) -> Option<LegalMove> {
        let mut expected_cells = placement.state.cells();
        expected_cells.sort_unstable();
        self.legal_moves().into_iter().find(|mv| {
            let candidate = mv.placement;
            let mut cells = candidate.state.cells();
            cells.sort_unstable();
            mv.hold == hold
                && candidate.state.piece == placement.state.piece
                && cells == expected_cells
                && candidate.spin == placement.spin
        })
    }

    pub(crate) fn validate_move(&self, mv: LegalMove, now: Time) -> Result<(), MoveError> {
        if self.dead {
            return Err(MoveError::Dead);
        }
        if mv.game_id != self.game_id || mv.generation != self.generation {
            return Err(MoveError::Stale);
        }
        if now < self.time {
            return Err(MoveError::TimeReversed {
                previous: self.time,
                now,
            });
        }
        Ok(())
    }

    pub fn apply_move(&mut self, mv: LegalMove, now: Time) -> Result<PlaceResult, MoveError> {
        self.validate_move(mv, now)?;
        let rollback = matches!(&self.hole_source, HoleSource::Unavailable).then(|| self.clone());
        if mv.hold {
            self.swap_hold();
        }
        match self.place(&mv.placement, now) {
            Ok(result) => {
                self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
                Ok(result)
            }
            Err(error) => {
                if let Some(original) = rollback {
                    *self = original;
                }
                Err(error)
            }
        }
    }

    /// Lock `placement` of the current piece; returns damage outcome.
    fn place(&mut self, placement: &Placement, now: Time) -> Result<PlaceResult, MoveError> {
        debug_assert!(!self.dead);
        self.time = now;
        self.board.lock(&placement.state);
        let cleared_rows = self.board.full_rows();
        let (lines, garbage_cleared) = self.board.clear_lines();
        let all_clear = self.board.is_empty();
        let clear = LockClear {
            lines,
            spin: if lines > 0 {
                placement.spin
            } else {
                Spin::None
            },
            all_clear,
            cleared_garbage: garbage_cleared > 0,
        };
        let mut outcome = resolve_lock(&mut self.meta, &clear, now);
        let gross = outcome.total;
        self.gross_attack += gross;
        self.garbage_cleared += garbage_cleared;

        let canceled = cancel_against_pending(
            &mut outcome,
            &mut self.pending,
            self.pieces_placed,
            self.sent_total,
        );
        // Cancellation that drains a packet consumes rngex: chance check + reroll.
        // TL: messiness_change=1, so the chance always fires.
        if self.hole_source.is_canonical() {
            for _ in 0..canceled.drained {
                let _ = self.hole_rng.next_float();
                self.last_column = Some(self.hole_rng.below(10) as u8);
            }
        }
        self.sent_total += outcome.total;

        self.queue.remove(0);
        self.hold_used = false;
        self.pieces_placed += 1;
        self.refill();

        let mut garbage_in = 0;
        for batch in advance_garbage(&mut self.pending, lines, now) {
            if batch.hole.is_none() && !self.hole_source.is_canonical() {
                let entry = enter_unknown_garbage(&mut self.board, batch.lines);
                garbage_in += entry.inserted;
                if entry.smashed {
                    self.dead = true;
                    break;
                }
                continue;
            }
            let was_first_ever = self.last_column.is_none();
            let hole = match batch.hole {
                Some(c) => c,
                None => {
                    let c = self.select_unknown_hole(batch.lines)?;
                    for pending in &mut self.pending {
                        if pending.id == batch.id {
                            pending.hole = Some(c);
                            pending.revealed_at = Some(now);
                        }
                    }
                    c
                }
            };

            if self.hole_source.is_canonical() {
                // Per-line rngex consumption matching TakeAllDamage:
                // first-ever packets consume N-1 checks after their initial draw;
                // every later packet or split continuation consumes N checks.
                if was_first_ever {
                    for _ in 1..batch.lines {
                        let _ = self.hole_rng.next_float();
                    }
                } else {
                    for _ in 0..batch.lines {
                        let _ = self.hole_rng.next_float();
                    }
                }
            }

            let entry = enter_garbage(&mut self.board, batch.lines, hole as usize);
            garbage_in += entry.inserted;
            if entry.smashed {
                self.dead = true;
                break;
            }
            if batch.ends_packet && self.hole_source.is_canonical() {
                // Packet chain exhausted (drained): reroll for the next chain.
                let _ = self.hole_rng.next_float();
                self.last_column = Some(self.hole_rng.below(10) as u8);
            }
        }

        if !self.dead {
            self.last_was_clear = lines > 0;
            self.enter_piece();
        }

        Ok(PlaceResult {
            outcome,
            cleared_rows,
            lines,
            spin: clear.spin,
            garbage_cleared,
            canceled: canceled.lines,
            gross,
            garbage_in,
            b2b_after: self.meta.b2b,
            combo_after: self.meta.combo,
        })
    }

    /// Receive wire-level garbage at local time `now`. TL waits
    /// `GARBAGE_TRAVEL` from this interaction confirmation before the packet
    /// becomes active; network delivery time is owned by the caller.
    pub fn receive(&mut self, packets: &[u32], now: Time) {
        self.receive_at(packets, now + GARBAGE_TRAVEL);
    }

    /// Enqueue wire-level garbage with an authoritative activation time.
    pub fn receive_at(&mut self, packets: &[u32], arrives_at: Time) {
        let mut changed = false;
        for &lines in packets {
            if lines > 0 {
                changed = true;
                let id = self.next_packet_id;
                self.next_packet_id += 1;
                self.pending.push(Pending::new(id, lines, arrives_at));
            }
        }
        if changed {
            self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Draw a new column for the first entry of a new packet.
    /// If last_column is None (first packet ever), directly draw.
    /// If last_column is Some, the per-line inner check already consumed
    /// rngex (returning false with messiness_inner=0), so we just reuse.
    fn select_unknown_hole(&mut self, _lines: u32) -> Result<u8, MoveError> {
        if self.hole_source.is_canonical() {
            return Ok(self.entry_column_for_new_packet());
        }
        Err(MoveError::UnresolvedBelief)
    }

    fn entry_column_for_new_packet(&mut self) -> u8 {
        match self.last_column {
            None => {
                // First packet ever: a() directly
                let c = self.hole_rng.below(10) as u8;
                self.last_column = Some(c);
                c
            }
            Some(c) => c, // Use existing lastcolumn (inner checks consume rngex separately)
        }
    }

    pub fn pending_total(&self) -> u32 {
        self.pending.iter().map(|p| p.lines).sum()
    }

    /// Drop all pending packets. The no-foe tree drains the engine pending
    /// into its own packet tracking; callers own the arrival semantics.
    pub fn clear_pending(&mut self) {
        if !self.pending.is_empty() {
            self.pending.clear();
            self.generation = NEXT_GAME_ID.fetch_add(1, Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bag_generation_matches_tetrio() {
        // Replay seed 1484018779: first bag should be [L,O,Z,J,T,I,S]
        // (ZLOSIJT shuffled by Park-Miller, popped from end → reversed)
        let g = Game::new(1484018779);
        // Queue has 6 pieces (PREVIEWS+1)
        assert_eq!(g.queue.len(), 6);
        // First piece should be L (first of first bag after shuffle+pop)
        assert_eq!(g.queue[0], Piece::L);
        assert_eq!(g.queue[1], Piece::O);
        assert_eq!(g.queue[2], Piece::Z);
    }

    #[test]
    fn hole_rng_first_column() {
        // Seed 1484018779: first hole should be col 4
        let mut g = Game::new(1484018779);
        // Simulate receiving garbage
        g.pending.push(Pending {
            lines: 1,
            arrives_at: Time::ZERO,
            id: 0,
            hole: None,
            revealed_at: None,
            ends_packet: true,
        });
        // Place a piece that doesn't clear lines to trigger garbage entry
        // We'll manually call entry_column_for_new_packet
        let col = g.entry_column_for_new_packet();
        assert_eq!(col, 4);
    }

    #[test]
    fn legal_move_token_cannot_be_reused() {
        let mut game = Game::new(7);
        let mv = game.legal_moves()[0];
        game.apply_move(mv, Time::from_millis(1))
            .expect("first application");
        assert!(matches!(
            game.apply_move(mv, Time::from_millis(2)),
            Err(MoveError::Stale)
        ));
    }

    #[test]
    fn receiving_garbage_invalidates_precomputed_moves() {
        let mut game = Game::new(8);
        let mv = game.legal_moves()[0];
        game.receive(&[1], Time::ZERO);
        assert!(matches!(
            game.apply_move(mv, Time::from_millis(1)),
            Err(MoveError::Stale)
        ));
    }

    #[test]
    fn tokens_do_not_cross_diverged_clones() {
        let game = Game::new(9);
        let roots = game.legal_moves();
        let mut left = game.clone();
        let mut right = game;
        left.apply_move(roots[0], Time::from_millis(1))
            .expect("left branch");
        right
            .apply_move(roots[1], Time::from_millis(1))
            .expect("right branch");

        let left_next = left.legal_moves()[0];
        assert!(matches!(
            right.apply_move(left_next, Time::from_millis(2)),
            Err(MoveError::Stale)
        ));
    }

    #[test]
    fn canonical_clock_cannot_move_backwards() {
        let mut game = Game::new(10);
        *game.test_state().time = Time::from_millis(10);
        let mv = game.legal_moves()[0];
        assert!(matches!(
            game.apply_move(mv, Time::from_millis(9)),
            Err(MoveError::TimeReversed {
                previous,
                now,
            }) if previous == Time::from_millis(10) && now == Time::from_millis(9)
        ));
    }

    #[test]
    fn set_cell_flips_occupancy() {
        let mut game = Game::new(11);
        assert_eq!(game.board().cols[3] >> 7 & 1, 0);
        game.set_cell(3, 7, true);
        assert_eq!(game.board().cols[3] >> 7 & 1, 1);
        game.set_cell(3, 7, false);
        assert_eq!(game.board().cols[3] >> 7 & 1, 0);
    }

    #[test]
    fn preview_swap_preserves_hidden_streams_and_active_piece() {
        let mut game = Game::new(12);
        let before_queue = game.queue.clone();
        let before_active = game.active;
        let before_draws = game.canonical_rng_draws();

        game.swap_preview_slots(1, 2);

        assert_eq!(game.queue[0], before_queue[0]);
        assert_eq!(game.queue[1], before_queue[2]);
        assert_eq!(game.queue[2], before_queue[1]);
        assert_eq!(game.active, before_active);
        assert_eq!(game.canonical_rng_draws(), before_draws);
    }
    #[test]
    fn public_telemetry_counters_are_prefix_sums() {
        let mut game = Game::new(13);
        for column in &mut game.board.cols {
            *column |= 1;
        }
        game.board.garbage[0] |= 1;
        let first_move = game.legal_moves()[0];
        let first = game
            .apply_move(first_move, Time::from_logic_frame(1))
            .unwrap();
        let second_move = game.legal_moves()[0];
        let second = game
            .apply_move(second_move, Time::from_logic_frame(2))
            .unwrap();
        let public = game.public_state_v2().unwrap();

        assert_eq!(first.garbage_cleared, 1);
        assert_eq!(public.gross_attack, first.gross + second.gross);
        assert_eq!(
            public.garbage_cleared,
            first.garbage_cleared + second.garbage_cleared
        );
        assert_eq!(game.snapshot_v2().gross_attack, public.gross_attack);
        assert_eq!(game.snapshot_v2().garbage_cleared, public.garbage_cleared);
    }
}
