use std::collections::{HashMap, HashSet};
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::attack::{MetaSnapshotV1, Spin};
use crate::game::{
    Game, LegalMove, MoveError, ObservableGameError, ObservableGameV2, PendingSnapshotV2,
    PlaceResult,
};
use crate::movegen::Placement;
use crate::piece::{PIECES, Piece, PieceState};
use crate::time::{Duration, Time};
use crate::versus::Move;

const BAG_SIZE: u64 = 7;
const ALL_PIECES: u8 = (1 << BAG_SIZE) - 1;
const ALL_HOLES: u16 = (1 << 10) - 1;
const PUBLIC_QUEUE_LEN: usize = 6;
pub const PUBLIC_BOARD_WIDTH: usize = 10;
pub const PUBLIC_BOARD_HEIGHT: usize = 40;
pub const PUBLIC_CELL_COUNT: usize = PUBLIC_BOARD_WIDTH * PUBLIC_BOARD_HEIGHT;
const PUBLIC_ROW_MASK: u64 = (1 << PUBLIC_BOARD_HEIGHT) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum CellKindV2 {
    Empty = 0,
    Locked = 1,
    Garbage = 2,
    Active = 3,
    UnknownGarbage = 4,
}

impl CellKindV2 {
    pub const fn code(self) -> u8 {
        self as u8
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicCellGridV2 {
    pub width: u8,
    pub height: u8,
    /// Row-major, bottom row first.
    pub cells: [CellKindV2; PUBLIC_CELL_COUNT],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BagSlotRefV2 {
    pub bag_id: u64,
    pub offset: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicBagV2 {
    pub bag_id: u64,
    /// Exact hidden suffix when known. Zero means the consumed prefix makes
    /// this partial bag's remaining set unresolved; it never means an empty bag.
    pub remaining_mask: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicPendingV2 {
    pub lines: u32,
    pub arrives_at: u64,
    pub packet_id: u32,
    pub hole_mask: u16,
    pub revealed_at: Option<u64>,
    pub ends_packet: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicGameV2 {
    pub board: [u64; 10],
    pub garbage: [u64; 10],
    /// Rows containing garbage whose one-hole column is unresolved.
    pub unknown_garbage_rows: u64,
    pub hold: Option<Piece>,
    pub hold_used: bool,
    /// Known visible prefix: current piece followed by up to five previews.
    pub queue: Vec<Piece>,
    pub queue_bag_refs: Vec<BagSlotRefV2>,
    pub bags: Vec<PublicBagV2>,
    pub next_unrevealed: BagSlotRefV2,
    pub meta: MetaSnapshotV1,
    pub pending: Vec<PublicPendingV2>,
    pub pieces_placed: u32,
    pub gross_attack: u32,
    pub garbage_cleared: u32,
    pub sent_total: u32,
    pub next_packet_id: u32,
    pub time: u64,
    pub last_was_clear: bool,
    pub active: PieceState,
    pub dead: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicObservationError {
    IncompleteQueue { actual: usize },
    InvalidPendingHole { packet_id: u32, hole: u8 },
    MissingRevealTime { packet_id: u32 },
    OccupiedOutsideBoard { x: u8, rows: u64 },
    GarbageOutsideBoard { x: u8, rows: u64 },
    UnknownGarbageOutsideBoard { rows: u64 },
    UnknownGarbageOverlapsBoard { x: u8, rows: u64 },
    InvalidActiveRotation { rot: u8 },
    ActiveOutsideBoard { x: i8, y: i8 },
    ActiveOverlapsBoard { x: i8, y: i8 },
}

impl fmt::Display for PublicObservationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::IncompleteQueue { actual } => write!(
                formatter,
                "public observation requires 1..={PUBLIC_QUEUE_LEN} visible pieces, got {actual}"
            ),
            Self::InvalidPendingHole { packet_id, hole } => {
                write!(
                    formatter,
                    "pending packet {packet_id} has invalid hole {hole}"
                )
            }
            Self::MissingRevealTime { packet_id } => write!(
                formatter,
                "pending packet {packet_id} has a revealed hole without reveal time"
            ),
            Self::OccupiedOutsideBoard { x, rows } => {
                write!(
                    formatter,
                    "column {x} has occupancy outside the board: {rows:#x}"
                )
            }
            Self::GarbageOutsideBoard { x, rows } => {
                write!(
                    formatter,
                    "column {x} has garbage outside occupancy: {rows:#x}"
                )
            }
            Self::UnknownGarbageOutsideBoard { rows } => {
                write!(
                    formatter,
                    "unknown garbage lies outside the board: {rows:#x}"
                )
            }
            Self::UnknownGarbageOverlapsBoard { x, rows } => write!(
                formatter,
                "column {x} overlaps unknown-garbage rows: {rows:#x}"
            ),
            Self::InvalidActiveRotation { rot } => {
                write!(formatter, "active piece has invalid rotation {rot}")
            }
            Self::ActiveOutsideBoard { x, y } => {
                write!(
                    formatter,
                    "active piece cell ({x}, {y}) is outside the board"
                )
            }
            Self::ActiveOverlapsBoard { x, y } => {
                write!(formatter, "active piece cell ({x}, {y}) overlaps occupancy")
            }
        }
    }
}

impl std::error::Error for PublicObservationError {}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OfflineBranchGameError {
    Observation(PublicObservationError),
    InvalidQueueBelief,
    InvalidBagBelief,
    InvalidPendingBelief,
    Snapshot(ObservableGameError),
}

impl fmt::Display for OfflineBranchGameError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Observation(error) => write!(formatter, "invalid public game: {error}"),
            Self::InvalidQueueBelief => formatter.write_str("invalid public queue provenance"),
            Self::InvalidBagBelief => formatter.write_str("invalid public bag belief"),
            Self::InvalidPendingBelief => formatter.write_str("invalid public pending belief"),
            Self::Snapshot(error) => write!(formatter, "invalid offline branch snapshot: {error}"),
        }
    }
}

impl std::error::Error for OfflineBranchGameError {}

#[derive(Clone, Debug, PartialEq)]
pub struct CandidateTransition {
    pub result: PlaceResult,
    pub post: ObservableGameV2,
    pub public_post: Option<PublicGameV2>,
}

#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)] // Exact is common; boxing would allocate per candidate.
pub enum PlacementConsequence {
    Exact(CandidateTransition),
    /// The action is public and legal for at least one state represented by
    /// an unresolved garbage row, but its concrete transition is not public.
    BeliefLeaf,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PlacementCandidate {
    pub action: Move,
    pub consequence: PlacementConsequence,
}

impl PlacementCandidate {
    pub fn exact_transition(&self) -> Option<&CandidateTransition> {
        match &self.consequence {
            PlacementConsequence::Exact(transition) => Some(transition),
            PlacementConsequence::BeliefLeaf => None,
        }
    }

    pub fn is_belief_leaf(&self) -> bool {
        matches!(self.consequence, PlacementConsequence::BeliefLeaf)
    }

    pub fn equivalence_key(&self) -> Option<TransitionEquivalenceKey> {
        self.exact_transition()
            .map(CandidateTransition::equivalence_key)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct PublicMoveKey {
    piece: Piece,
    cells: [(i8, i8); 4],
    spin: Spin,
    hold: bool,
}

impl PublicMoveKey {
    fn new(placement: Placement, hold: bool) -> Self {
        let mut cells = placement.state.cells();
        cells.sort_unstable();
        Self {
            piece: placement.state.piece,
            cells,
            spin: placement.spin,
            hold,
        }
    }
}

pub struct PreparedPublicMovePreview {
    base: Game,
    exact_moves: HashMap<PublicMoveKey, LegalMove>,
    belief_moves: HashMap<PublicMoveKey, Move>,
    ordered_moves: Vec<(PublicMoveKey, Move)>,
}

impl PreparedPublicMovePreview {
    pub fn preview_move(
        &self,
        mv: LegalMove,
        now: Time,
    ) -> Result<CandidateTransition, PreviewError> {
        let key = PublicMoveKey::new(mv.placement(), mv.uses_hold());
        let public_move = match self.exact_moves.get(&key).copied() {
            Some(public_move) => public_move,
            None if self.belief_moves.contains_key(&key) => {
                return Err(PreviewError::Move(MoveError::UnresolvedBelief));
            }
            None => return Err(PreviewError::Move(MoveError::Stale)),
        };
        let mut post = self.base.clone();
        let result = post.apply_move(public_move, now)?;
        let public_post = match post.public_state_v2() {
            Ok(public_post) => Some(public_post),
            Err(PublicObservationError::IncompleteQueue { .. }) => None,
            Err(error) => return Err(error.into()),
        };
        Ok(CandidateTransition {
            result,
            post: post.snapshot_v2(),
            public_post,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TransitionEquivalenceKey {
    board: [u64; 10],
    unknown_garbage_rows: u64,
    garbage: [u64; 10],
    hold: Option<Piece>,
    hold_used: bool,
    queue: Vec<Piece>,
    meta_b2b: i32,
    meta_combo: i32,
    garbage_multiplier_bits: u64,
    multiplier_logic_frame: u64,
    pending: Vec<PendingSnapshotV2>,
    pieces_placed: u32,
    gross_attack: u32,
    garbage_cleared: u32,
    sent_total: u32,
    next_packet_id: u32,
    time: u64,
    last_was_clear: bool,
    active: PieceState,
    dead: bool,
    outcome_packets: Vec<u32>,
    outcome_total: u32,
    outcome_surge: u32,
    lines: u32,
    cleared_rows: u64,
    spin: crate::attack::Spin,
    garbage_cleared_result: u32,
    canceled: u32,
    gross: u32,
    garbage_in: u32,
    b2b_after: i32,
    combo_after: i32,
}

impl PublicGameV2 {
    pub fn cell_grid_v2(&self) -> Result<PublicCellGridV2, PublicObservationError> {
        cell_grid_v2(
            &self.board,
            &self.garbage,
            self.unknown_garbage_rows,
            self.active,
            self.dead || self.queue.is_empty(),
        )
    }
}

impl ObservableGameV2 {
    pub fn cell_grid_v2(&self) -> Result<PublicCellGridV2, PublicObservationError> {
        cell_grid_v2(
            &self.board,
            &self.garbage,
            self.unknown_garbage_rows,
            self.active,
            self.dead || self.queue.is_empty(),
        )
    }
}

fn cell_grid_v2(
    board: &[u64; PUBLIC_BOARD_WIDTH],
    garbage: &[u64; PUBLIC_BOARD_WIDTH],
    unknown_garbage_rows: u64,
    active: PieceState,
    dead: bool,
) -> Result<PublicCellGridV2, PublicObservationError> {
    let unknown_outside = unknown_garbage_rows & !PUBLIC_ROW_MASK;
    if unknown_outside != 0 {
        return Err(PublicObservationError::UnknownGarbageOutsideBoard {
            rows: unknown_outside,
        });
    }
    let mut cells = [CellKindV2::Empty; PUBLIC_CELL_COUNT];
    for x in 0..PUBLIC_BOARD_WIDTH {
        let occupied_outside = board[x] & !PUBLIC_ROW_MASK;
        if occupied_outside != 0 {
            return Err(PublicObservationError::OccupiedOutsideBoard {
                x: x as u8,
                rows: occupied_outside,
            });
        }
        let garbage_outside = garbage[x] & !board[x];
        if garbage_outside != 0 {
            return Err(PublicObservationError::GarbageOutsideBoard {
                x: x as u8,
                rows: garbage_outside,
            });
        }
        let unknown_overlap = board[x] & unknown_garbage_rows;
        if unknown_overlap != 0 {
            return Err(PublicObservationError::UnknownGarbageOverlapsBoard {
                x: x as u8,
                rows: unknown_overlap,
            });
        }
        for y in 0..PUBLIC_BOARD_HEIGHT {
            if board[x] >> y & 1 == 1 {
                cells[y * PUBLIC_BOARD_WIDTH + x] = if garbage[x] >> y & 1 == 1 {
                    CellKindV2::Garbage
                } else {
                    CellKindV2::Locked
                };
            }
        }
    }
    for y in 0..PUBLIC_BOARD_HEIGHT {
        if unknown_garbage_rows >> y & 1 == 1 {
            cells[y * PUBLIC_BOARD_WIDTH..(y + 1) * PUBLIC_BOARD_WIDTH]
                .fill(CellKindV2::UnknownGarbage);
        }
    }

    if !dead {
        if active.rot >= 4 {
            return Err(PublicObservationError::InvalidActiveRotation { rot: active.rot });
        }
        for (x, y) in active.cells() {
            if !(0..PUBLIC_BOARD_WIDTH as i8).contains(&x)
                || !(0..PUBLIC_BOARD_HEIGHT as i8).contains(&y)
            {
                return Err(PublicObservationError::ActiveOutsideBoard { x, y });
            }
            let index = y as usize * PUBLIC_BOARD_WIDTH + x as usize;
            if cells[index] != CellKindV2::Empty {
                return Err(PublicObservationError::ActiveOverlapsBoard { x, y });
            }
            cells[index] = CellKindV2::Active;
        }
    }

    Ok(PublicCellGridV2 {
        width: PUBLIC_BOARD_WIDTH as u8,
        height: PUBLIC_BOARD_HEIGHT as u8,
        cells,
    })
}

impl CandidateTransition {
    pub fn equivalence_key(&self) -> TransitionEquivalenceKey {
        TransitionEquivalenceKey {
            board: self.post.board,
            garbage: self.post.garbage,
            unknown_garbage_rows: self.post.unknown_garbage_rows,
            hold: self.post.hold,
            hold_used: self.post.hold_used,
            queue: self.post.queue.clone(),
            meta_b2b: self.post.meta.b2b,
            meta_combo: self.post.meta.combo,
            garbage_multiplier_bits: self.post.meta.garbage_multiplier.to_bits(),
            multiplier_logic_frame: self.post.meta.multiplier_logic_frame,
            pending: self.post.pending.clone(),
            pieces_placed: self.post.pieces_placed,
            gross_attack: self.post.gross_attack,
            garbage_cleared: self.post.garbage_cleared,
            sent_total: self.post.sent_total,
            next_packet_id: self.post.next_packet_id,
            time: self.post.time,
            last_was_clear: self.post.last_was_clear,
            active: self.post.active,
            dead: self.post.dead,
            outcome_packets: self.result.outcome.packets.clone(),
            outcome_total: self.result.outcome.total,
            outcome_surge: self.result.outcome.surge,
            lines: self.result.lines,
            cleared_rows: self.result.cleared_rows,
            spin: self.result.spin,
            garbage_cleared_result: self.result.garbage_cleared,
            canceled: self.result.canceled,
            gross: self.result.gross,
            garbage_in: self.result.garbage_in,
            b2b_after: self.result.b2b_after,
            combo_after: self.result.combo_after,
        }
    }

    pub fn same_canonical_transition(&self, other: &Self) -> bool {
        self.equivalence_key() == other.equivalence_key()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreviewError {
    Move(MoveError),
    Observation(PublicObservationError),
}

impl fmt::Display for PreviewError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Move(error) => write!(formatter, "candidate move failed: {error:?}"),
            Self::Observation(error) => write!(formatter, "candidate observation failed: {error}"),
        }
    }
}

impl std::error::Error for PreviewError {}

impl From<MoveError> for PreviewError {
    fn from(error: MoveError) -> Self {
        Self::Move(error)
    }
}

impl From<PublicObservationError> for PreviewError {
    fn from(error: PublicObservationError) -> Self {
        Self::Observation(error)
    }
}

impl Game {
    pub fn public_state_v2(&self) -> Result<PublicGameV2, PublicObservationError> {
        if self.queue.is_empty() || self.queue.len() > PUBLIC_QUEUE_LEN {
            return Err(PublicObservationError::IncompleteQueue {
                actual: self.queue.len(),
            });
        }

        let queue_start = u64::from(self.pieces_placed) + u64::from(self.hold.is_some());
        let queue_bag_refs = (0..self.queue.len())
            .map(|index| bag_slot(queue_start + index as u64))
            .collect::<Vec<_>>();
        let next_unrevealed = bag_slot(queue_start + self.queue.len() as u64);
        let first_bag = queue_start / BAG_SIZE;
        let mut bags = (first_bag..=next_unrevealed.bag_id)
            .map(|bag_id| PublicBagV2 {
                bag_id,
                remaining_mask: ALL_PIECES,
            })
            .collect::<Vec<_>>();

        for (&piece, reference) in self.queue.iter().zip(&queue_bag_refs) {
            let bag = &mut bags[(reference.bag_id - first_bag) as usize];
            bag.remaining_mask &= !(1 << piece.index());
        }
        if queue_start % BAG_SIZE != 0 {
            bags[0].remaining_mask = 0;
        }

        let pending = self
            .pending
            .iter()
            .map(|packet| {
                let hole_mask = match packet.hole {
                    Some(hole) if hole < 10 => {
                        if packet.revealed_at.is_none() {
                            return Err(PublicObservationError::MissingRevealTime {
                                packet_id: packet.id,
                            });
                        }
                        1 << hole
                    }
                    Some(hole) => {
                        return Err(PublicObservationError::InvalidPendingHole {
                            packet_id: packet.id,
                            hole,
                        });
                    }
                    None => ALL_HOLES,
                };
                Ok(PublicPendingV2 {
                    lines: packet.lines,
                    arrives_at: packet.arrives_at.ticks(),
                    packet_id: packet.id,
                    hole_mask,
                    revealed_at: packet.revealed_at.map(Time::ticks),
                    ends_packet: packet.ends_packet,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;

        Ok(PublicGameV2 {
            board: self.board.cols,
            garbage: self.board.garbage,
            unknown_garbage_rows: self.board.unknown_garbage_rows,
            hold: self.hold,
            hold_used: self.hold_used,
            queue: self.queue.clone(),
            queue_bag_refs,
            bags,
            next_unrevealed,
            meta: self.meta.snapshot_v1(),
            pending,
            pieces_placed: self.pieces_placed,
            gross_attack: self.gross_attack,
            garbage_cleared: self.garbage_cleared,
            sent_total: self.sent_total,
            next_packet_id: self.next_packet_id,
            time: self.time.ticks(),
            last_was_clear: self.last_was_clear,
            active: self.active,
            dead: self.dead,
        })
    }
    pub fn from_offline_branch_public_v2(
        public: &PublicGameV2,
        scenario_seed: u64,
    ) -> Result<Self, OfflineBranchGameError> {
        public
            .cell_grid_v2()
            .map_err(OfflineBranchGameError::Observation)?;
        let queue_start = u64::from(public.pieces_placed) + u64::from(public.hold.is_some());
        let expected_refs = (0..public.queue.len())
            .map(|index| bag_slot(queue_start + index as u64))
            .collect::<Vec<_>>();
        let expected_next = bag_slot(queue_start + public.queue.len() as u64);
        if public.queue.len() > PUBLIC_QUEUE_LEN
            || public.queue_bag_refs != expected_refs
            || public.next_unrevealed != expected_next
        {
            return Err(OfflineBranchGameError::InvalidQueueBelief);
        }

        let first_bag = queue_start / BAG_SIZE;
        let mut expected_bags = (first_bag..=expected_next.bag_id)
            .map(|bag_id| PublicBagV2 {
                bag_id,
                remaining_mask: ALL_PIECES,
            })
            .collect::<Vec<_>>();
        for (&piece, reference) in public.queue.iter().zip(&expected_refs) {
            let bag = &mut expected_bags[(reference.bag_id - first_bag) as usize];
            let piece_mask = 1 << piece.index();
            if bag.remaining_mask & piece_mask == 0 {
                return Err(OfflineBranchGameError::InvalidBagBelief);
            }
            bag.remaining_mask &= !piece_mask;
        }
        let next_bag_index = (expected_next.bag_id - first_bag) as usize;
        let inferred_possible_mask = expected_bags[next_bag_index].remaining_mask;
        if queue_start % BAG_SIZE != 0 {
            expected_bags[0].remaining_mask = 0;
        }
        if public.bags != expected_bags {
            return Err(OfflineBranchGameError::InvalidBagBelief);
        }
        let declared_remaining_mask = public.bags[next_bag_index].remaining_mask;
        let remaining_count = usize::from(7_u8 - expected_next.offset);
        let possible_mask = if declared_remaining_mask == 0 {
            inferred_possible_mask
        } else {
            if declared_remaining_mask.count_ones() as usize != remaining_count {
                return Err(OfflineBranchGameError::InvalidBagBelief);
            }
            declared_remaining_mask
        };

        let mut previous_packet = None;
        let mut previous_ended = true;
        let mut last_column = None;
        let pending = public
            .pending
            .iter()
            .map(|packet| {
                if packet.lines == 0
                    || packet.packet_id >= public.next_packet_id
                    || previous_packet.is_some_and(|id| packet.packet_id < id)
                    || (previous_packet == Some(packet.packet_id) && previous_ended)
                    || (previous_packet.is_some_and(|id| packet.packet_id > id) && !previous_ended)
                {
                    return Err(OfflineBranchGameError::InvalidPendingBelief);
                }
                previous_packet = Some(packet.packet_id);
                previous_ended = packet.ends_packet;
                let hole = match (packet.hole_mask, packet.revealed_at) {
                    (ALL_HOLES, None) => None,
                    (mask, Some(revealed_at))
                        if mask.count_ones() == 1 && revealed_at <= public.time =>
                    {
                        let hole = mask.trailing_zeros() as u8;
                        last_column = Some(hole);
                        Some(hole)
                    }
                    _ => return Err(OfflineBranchGameError::InvalidPendingBelief),
                };
                Ok(PendingSnapshotV2 {
                    lines: packet.lines,
                    arrives_at: packet.arrives_at,
                    id: packet.packet_id,
                    hole,
                    revealed_at: packet.revealed_at,
                    ends_packet: packet.ends_packet,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        if !public.pending.is_empty() && !previous_ended {
            return Err(OfflineBranchGameError::InvalidPendingBelief);
        }

        let snapshot = ObservableGameV2 {
            board: public.board,
            garbage: public.garbage,
            unknown_garbage_rows: public.unknown_garbage_rows,
            hold: public.hold,
            hold_used: public.hold_used,
            queue: public.queue.clone(),
            meta: public.meta,
            pending,
            pieces_placed: public.pieces_placed,
            gross_attack: public.gross_attack,
            garbage_cleared: public.garbage_cleared,
            sent_total: public.sent_total,
            time: public.time,
            last_was_clear: public.last_was_clear,
            active: public.active,
            next_packet_id: public.next_packet_id,
            dead: public.dead,
        };
        let mut game =
            Game::from_snapshot_v2(snapshot).map_err(OfflineBranchGameError::Snapshot)?;
        if !game.enable_offline_branch_scenario(
            scenario_seed,
            possible_mask,
            remaining_count,
            last_column,
        ) {
            return Err(OfflineBranchGameError::InvalidBagBelief);
        }
        Ok(game)
    }

    pub fn preview_move(
        &self,
        mv: LegalMove,
        now: Time,
    ) -> Result<CandidateTransition, PreviewError> {
        let mut post = self.clone();
        let result = post.apply_move(mv, now)?;
        let public_post = post.public_state_v2()?;
        Ok(CandidateTransition {
            result,
            post: post.snapshot_v2(),
            public_post: Some(public_post),
        })
    }

    pub fn placement_candidates(&self, now: Time) -> Result<Vec<PlacementCandidate>, PreviewError> {
        let prepared = self.prepare_public_move_preview()?;
        prepared
            .ordered_moves
            .iter()
            .map(|(key, action)| {
                let consequence = match prepared.exact_moves.get(key).copied() {
                    Some(legal_move) => {
                        PlacementConsequence::Exact(prepared.preview_move(legal_move, now)?)
                    }
                    None => PlacementConsequence::BeliefLeaf,
                };
                Ok(PlacementCandidate {
                    action: *action,
                    consequence,
                })
            })
            .collect()
    }

    pub fn prepare_public_deterministic_refill(&mut self) -> Result<(), PublicObservationError> {
        let public = self.public_state_v2()?;
        let remaining_mask = public
            .bags
            .iter()
            .find(|bag| bag.bag_id == public.next_unrevealed.bag_id)
            .map_or(0, |bag| bag.remaining_mask);
        if remaining_mask.count_ones() == 1 {
            self.enable_public_singleton_refill(PIECES[remaining_mask.trailing_zeros() as usize]);
        }
        Ok(())
    }

    pub fn prepare_public_move_preview(
        &self,
    ) -> Result<PreparedPublicMovePreview, PublicObservationError> {
        let mut base = self.observable_snapshot();
        base.prepare_public_deterministic_refill()?;

        let pessimistic_moves = base.legal_moves();
        let mut optimistic = base.clone();
        optimistic.board = optimistic.board.clone().without_unknown_garbage();
        let optimistic_moves = optimistic.legal_moves();
        let optimistic_keys = optimistic_moves
            .iter()
            .map(|legal_move| PublicMoveKey::new(legal_move.placement(), legal_move.uses_hold()))
            .collect::<HashSet<_>>();
        let mut exact_moves = HashMap::new();
        for legal_move in &pessimistic_moves {
            let key = PublicMoveKey::new(legal_move.placement(), legal_move.uses_hold());
            if optimistic_keys.contains(&key)
                && !placement_touches_unknown(&base, legal_move.placement())
            {
                exact_moves.entry(key).or_insert(*legal_move);
            }
        }
        let conservative_moves = base.conservative_public_legal_moves();
        let mut ordered_moves = Vec::new();
        let mut ordered_keys = HashSet::new();
        let mut belief_moves = HashMap::new();
        for legal_move in pessimistic_moves.iter().chain(&conservative_moves) {
            let key = PublicMoveKey::new(legal_move.placement(), legal_move.uses_hold());
            let action = Move {
                placement: legal_move.placement(),
                hold: legal_move.uses_hold(),
            };
            if (exact_moves.contains_key(&key) || belief_moves.insert(key, action).is_none())
                && ordered_keys.insert(key)
            {
                ordered_moves.push((key, action));
            }
        }
        belief_moves.retain(|key, _| !exact_moves.contains_key(key));

        Ok(PreparedPublicMovePreview {
            base,
            exact_moves,
            belief_moves,
            ordered_moves,
        })
    }

    pub fn preview_move_public(
        &self,
        mv: LegalMove,
        now: Time,
    ) -> Result<CandidateTransition, PreviewError> {
        self.prepare_public_move_preview()?.preview_move(mv, now)
    }
}

fn placement_touches_unknown(game: &Game, placement: Placement) -> bool {
    placement
        .state
        .cells()
        .into_iter()
        .chain(placement.state.offset(0, -1).cells())
        .any(|(_, y)| game.board.unknown_garbage_at(y))
}

fn bag_slot(index: u64) -> BagSlotRefV2 {
    BagSlotRefV2 {
        bag_id: index / BAG_SIZE,
        offset: (index % BAG_SIZE) as u8,
    }
}

pub fn source_age(clock: Time, observed_at: Time) -> Duration {
    clock.saturating_duration_since(observed_at)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prepared_public_move_preview_matches_individual_previews() {
        let game = Game::new(42);
        let prepared = game.prepare_public_move_preview().unwrap();

        for legal_move in game.legal_moves() {
            assert_eq!(
                prepared.preview_move(legal_move, Time::ZERO),
                game.preview_move_public(legal_move, Time::ZERO),
            );
        }
    }

    #[test]
    fn offline_branch_rehydrates_a_public_queue_at_the_information_boundary() {
        let game = Game::new(43);
        let mut public = game.public_state_v2().unwrap();
        let piece = public.queue.pop().unwrap();
        let reference = public.queue_bag_refs.pop().unwrap();
        public.next_unrevealed = reference;
        public
            .bags
            .iter_mut()
            .find(|bag| bag.bag_id == reference.bag_id)
            .unwrap()
            .remaining_mask |= 1 << piece.index();

        let branch = Game::from_offline_branch_public_v2(&public, 91).unwrap();
        assert_eq!(branch.snapshot_v2().queue, public.queue);
    }

    #[test]
    fn offline_branch_rehydrates_valid_partial_bag_after_visible_move() {
        let mut game = Game::new(43).observable_snapshot();
        let mv = game
            .legal_moves()
            .into_iter()
            .next()
            .expect("visible root has a non-hold move");
        game.apply_move(mv, Time::from_millis(1))
            .expect("visible move succeeds");
        let public = game.public_state_v2().expect("public state remains valid");

        for scenario_seed in 1..=64 {
            let mut branch = Game::from_offline_branch_public_v2(&public, scenario_seed)
                .expect("valid partial public bag belief rehydrates");
            assert_eq!(branch.snapshot_v2().queue, public.queue);

            let mv = branch.legal_moves()[0];
            branch
                .apply_move(mv, Time::from_millis(2))
                .expect("offline branch continues through the hidden slot");
            let continued_queue = branch.snapshot_v2().queue;
            let sampled = continued_queue[public.queue.len() - 1];
            assert!(
                !public.queue.contains(&sampled),
                "sampled hidden slot duplicates a visible piece for scenario {scenario_seed}",
            );
        }
    }
}
