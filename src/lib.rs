//! A-Engine: TETR.IO Season 2 Tetra League rules and realtime input simulation.
//!
//! Rule sources:
//! - Kick tables / attack tables / TL options extracted from the live
//!   `tetrio.js` asset (build 2026-05-04, via EdamAme-x/tetris-analyzes).
//! - Mechanics semantics: official patch notes (Beta 1.2.0, 1.5.0) and
//!   tetrio.wiki.gg (Spins, Mechanics).
#![forbid(unsafe_code)]

pub mod attack;
mod bag;
pub mod board;
pub mod game;
pub mod kicks;
pub mod movegen;
pub mod movement;
pub mod observation;
pub mod piece;
pub mod realtime;
pub mod replay;
pub mod rng;
pub mod rules;
pub mod time;
pub mod versus;

pub use attack::{LockClear, Meta, MetaSnapshotV1, Outcome, Spin};
pub use board::Board;
pub use game::{
    Game, GameSnapshotError, GameSnapshotV1, LegalMove, MoveError, ObservableGameError,
    ObservableGameV2, PendingSnapshotV2, PlaceResult, TimedMove,
};
pub use movegen::{
    InputPath, LandingSet, MAX_PLACEMENTS_PER_PIECE, Placement, Positions, TimedLandings, geometry,
    input_path, landings, placements, timed_landings,
};
pub use observation::{
    BagSlotRefV2, CandidateTransition, CellKindV2, OfflineBranchGameError, PUBLIC_BOARD_HEIGHT,
    PUBLIC_BOARD_WIDTH, PUBLIC_CELL_COUNT, PlacementCandidate, PreviewError, PublicBagV2,
    PublicCellGridV2, PublicGameV2, PublicObservationError, PublicPendingV2,
    TransitionEquivalenceKey,
};
pub use piece::{PIECES, Piece, PieceState};
pub use replay::{
    ReplayHandling, ReplayInput, ReplayKey, ReplayPieceStream, ReplayPlacement, replay_bag_codes,
};
pub use rules::Pending;
pub use time::{Duration, Rate, Time};
pub use versus::{Match, Move, SettlementError, Winner};
