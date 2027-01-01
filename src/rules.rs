//! Canonical Tetra League timing, damage and garbage transition rules.
//!
//! Unobservable future information, including unrevealed garbage holes,
//! remains unresolved in public snapshots until the canonical game reveals it.
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::attack::Outcome;
use crate::board::Board;
use crate::piece::Piece;
use crate::time::{Duration, Time};

/// Incoming garbage packet, not yet on the board.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pending {
    pub lines: u32,
    /// Absolute time at which this packet may enter the field.
    pub arrives_at: Time,
    /// Identity that survives being split by the entry cap. Several
    /// packets share an arrival frame (a Surge enqueues three segments at
    /// once), so the frame alone cannot tell them apart.
    pub id: u32,
    /// Hole column, resolved lazily at FIRST ENTRY rather than on
    /// arrival. The wire packet carries `column: null`; the receiver
    /// decides the column when rows actually enter the field, reusing its
    /// `last_column` and re-rolling only when the previous packet was
    /// exhausted (TL `messiness_change = 1`, `messiness_inner = 0`, both
    /// schema defaults). A packet only partially admitted by the entry cap
    /// keeps the SAME column for its remainder, so a big Surge lands as
    /// one aligned well rather than several staggered ones.
    /// `None` until first entry. A `Some` column is public fact and remains
    /// fixed until the packet drains; a never-entered `None` stays unresolved
    /// in observable snapshots.
    pub hole: Option<u8>,
    /// Canonical clock when the hole first became observable.
    pub revealed_at: Option<Time>,
    /// Set on an admitted batch that DRAINED its packet. The asset
    /// re-rolls the column at that exact point inside the entry loop
    /// (27001), so the next packet receives a fresh draw. With the default
    /// `messiness_nosame = false`, that draw may still match the old column.
    pub ends_packet: bool,
}

impl Pending {
    pub(crate) fn new(id: u32, lines: u32, arrives_at: Time) -> Self {
        Self {
            id,
            lines,
            arrives_at,
            hole: None,
            revealed_at: None,
            ends_packet: true,
        }
    }
}

/// Garbage queue. Unbounded by rule: garbage only enters on a
/// non-clearing placement, so a clearing streak lets packets pile up
/// without limit (see `pending_accumulates_without_bound_during_clear_streaks`).
pub type PendingQueue = smallvec::SmallVec<[Pending; 8]>;

pub(crate) const INITIAL_GRAVITY: f64 = 0.02;
pub(crate) const GRAVITY_MARGIN: u64 = 7200;
pub(crate) const GRAVITY_STEP: f64 = 0.0035 / 60.0;

// The client increments g after processing the completed frame, including
// any lock and spawn. Preserve its repeated floating-point additions.
pub(crate) fn finish_gravity_frame(gravity: &mut f64, frame: u64) {
    if frame > GRAVITY_MARGIN {
        *gravity += GRAVITY_STEP;
    }
}

/// TL opener phase: first 14 pieces cancel double while behind on damage.
pub const OPENER_PIECES: u32 = 14;

/// Time from interaction confirmation until garbage becomes active.
/// TL `garbagespeed = 20` is measured in 60 Hz logic frames.
pub const GARBAGE_TRAVEL: Duration = Duration::from_logic_frames(20);

/// Maximum garbage rows that may enter the field at once.
pub const GARBAGE_ENTRY_CAP: u32 = 8;

/// One wire-level garbage interaction under TL Zero Passthrough.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GarbageInteraction {
    pub iid: u32,
    pub ackiid: u32,
    pub lines: u32,
}

#[derive(Clone, Copy, Debug)]
struct OutstandingAttack {
    iid: u32,
    lines: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutstandingAttackSnapshotV1 {
    pub iid: u32,
    pub lines: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ZeroPassthroughSnapshotV1 {
    pub next_iid: u32,
    pub latest_incoming_iid: u32,
    pub outstanding: Vec<OutstandingAttackSnapshotV1>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroPassthroughSnapshotError {
    InvalidOutstanding,
}

impl fmt::Display for ZeroPassthroughSnapshotError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("outstanding attacks must be ordered, non-empty, and already issued")
    }
}

impl std::error::Error for ZeroPassthroughSnapshotError {}

/// Per-opponent ACK ledger for TL `passthrough = "zero"`.
///
/// Emitted attack remains counted as sent. When an interaction arrives,
/// its `ackiid` drops already acknowledged outgoing packets; the incoming
/// amount then cross-cancels only still-unacknowledged outgoing packets.
#[derive(Clone, Debug, Default)]
pub struct ZeroPassthrough {
    next_iid: u32,
    latest_incoming_iid: u32,
    outstanding: smallvec::SmallVec<[OutstandingAttack; 8]>,
}

impl ZeroPassthrough {
    /// Register one outgoing `FightLines` packet.
    pub fn outgoing(&mut self, lines: u32) -> Option<GarbageInteraction> {
        if lines == 0 {
            return None;
        }
        self.next_iid = self
            .next_iid
            .checked_add(1)
            .expect("garbage interaction id overflow");
        self.outstanding.push(OutstandingAttack {
            iid: self.next_iid,
            lines,
        });
        Some(GarbageInteraction {
            iid: self.next_iid,
            ackiid: self.latest_incoming_iid,
            lines,
        })
    }

    /// Apply an incoming interaction and return lines that survive protocol
    /// cross-cancellation and therefore become pending garbage. A duplicate
    /// or stale interaction is ignored.
    pub fn incoming(&mut self, interaction: GarbageInteraction) -> u32 {
        self.incoming_once(interaction).unwrap_or(0)
    }

    /// Idempotent incoming form. `None` means the iid was already observed.
    pub fn incoming_once(&mut self, interaction: GarbageInteraction) -> Option<u32> {
        if interaction.iid <= self.latest_incoming_iid {
            return None;
        }
        self.latest_incoming_iid = interaction.iid;
        let mut remaining = interaction.lines;
        let mut retained = 0;
        for index in 0..self.outstanding.len() {
            let mut packet = self.outstanding[index];
            if packet.iid <= interaction.ackiid {
                continue;
            }
            let canceled = packet.lines.min(remaining);
            packet.lines -= canceled;
            remaining -= canceled;
            if packet.lines > 0 {
                self.outstanding[retained] = packet;
                retained += 1;
            }
        }
        self.outstanding.truncate(retained);
        Some(remaining)
    }

    pub fn snapshot_v1(&self) -> ZeroPassthroughSnapshotV1 {
        ZeroPassthroughSnapshotV1 {
            next_iid: self.next_iid,
            latest_incoming_iid: self.latest_incoming_iid,
            outstanding: self
                .outstanding
                .iter()
                .map(|packet| OutstandingAttackSnapshotV1 {
                    iid: packet.iid,
                    lines: packet.lines,
                })
                .collect(),
        }
    }

    pub fn from_snapshot_v1(
        snapshot: ZeroPassthroughSnapshotV1,
    ) -> Result<Self, ZeroPassthroughSnapshotError> {
        let valid =
            snapshot.outstanding.iter().all(|packet| {
                packet.lines > 0 && packet.iid > 0 && packet.iid <= snapshot.next_iid
            }) && snapshot
                .outstanding
                .windows(2)
                .all(|packets| packets[0].iid < packets[1].iid);
        if !valid {
            return Err(ZeroPassthroughSnapshotError::InvalidOutstanding);
        }
        Ok(Self {
            next_iid: snapshot.next_iid,
            latest_incoming_iid: snapshot.latest_incoming_iid,
            outstanding: snapshot
                .outstanding
                .into_iter()
                .map(|packet| OutstandingAttack {
                    iid: packet.iid,
                    lines: packet.lines,
                })
                .collect(),
        })
    }
}

pub fn pending_total(pending: &PendingQueue) -> u32 {
    pending.iter().map(|p| p.lines).sum()
}

/// Asset `FightLines` enables opener credit when unshielded pending is
/// greater than OR EQUAL to cumulative sent attack (26868).
///
/// Its `piecesplaced <= 14` is equivalent to `< 14` here: the asset
/// increments before `FightLines` (28319), while Teronya passes the
/// pre-lock count.
pub fn opener_rate(pieces_placed: u32, sent_total: u32, pending: &PendingQueue) -> u32 {
    let qualifies = sent_total <= pending_total(pending);
    if pieces_placed < OPENER_PIECES && qualifies {
        2
    } else {
        1
    }
}

/// Result of cancelling an outgoing attack against pending garbage.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Canceled {
    /// Pending lines removed.
    pub lines: u32,
    /// Pending packets fully drained, each of which re-rolls the hole
    /// column just as an exhausted entering packet does.
    pub drained: u32,
}

/// Cancel each outgoing attack packet against our own pending queue, in
/// order, and mutate `outcome` down to the net remainder for the opponent.
///
/// Opener eligibility is re-evaluated before EVERY packet because Surge
/// segments, clear attack, and all-clear attack each call asset
/// `FightLines` separately (29914-29918, 30130, 30147). The cumulative
/// sent value therefore advances after each packet's net remainder.
///
/// Returns the lines cancelled and how many pending packets were DRAINED
/// doing so. A drained packet re-rolls the receiver's hole column exactly
/// like one that entered the field (asset `FightLines`, 26884), so
/// cancelling changes where later garbage lands.
pub fn cancel_against_pending(
    outcome: &mut Outcome,
    pending: &mut PendingQueue,
    pieces_placed: u32,
    sent_total: u32,
) -> Canceled {
    let mut canceled = 0;
    let mut drained = 0;
    let mut sent_after_previous = sent_total;
    let mut packets = std::mem::take(&mut outcome.packets);
    for sendable in &mut packets {
        let rate = opener_rate(pieces_placed, sent_after_previous, pending);
        let mut cancel_only = *sendable * (rate - 1);
        while (*sendable > 0 || cancel_only > 0) && !pending.is_empty() {
            let take = (*sendable + cancel_only).min(pending[0].lines);
            let from_sendable = (*sendable).min(take);
            *sendable -= from_sendable;
            cancel_only -= take - from_sendable;
            pending[0].lines -= take;
            canceled += take;
            if pending[0].lines == 0 {
                let ends_packet = pending[0].ends_packet;
                pending.remove(0);
                drained += u32::from(ends_packet);
            }
        }
        // Asset `FightLines` consumes sendable `s` before cancel-only `i`
        // (26877-26890); unused `i` is discarded rather than folded back
        // into outgoing attack.
        sent_after_previous += *sendable;
    }
    packets.retain(|&packet| packet > 0);
    outcome.packets = packets;
    outcome.total = outcome.packets.iter().sum();
    Canceled {
        lines: canceled,
        drained,
    }
}

/// Let travelling garbage enter the field, given the absolute time `now`
/// at which the placement locked.
///
/// Packets stay in `pending` while travelling and remain fully
/// cancellable the whole time: the "cannot cancel while in flight" rule
/// belongs to Passthrough, which TL disables (Zero Passthrough). Arrival
/// only gates entry to the field.
///
/// A clearing placement blocks entry entirely, and at most
/// `GARBAGE_ENTRY_CAP` rows enter per step; the remainder stays queued.
/// The client puts skipped packets back *after* all ready remainders,
/// including ready packets that the entry cap prevented us from reaching.
///
/// Admitted batches carry `hole` unresolved (`None`) unless the packet
/// already entered earlier. A drained packet is flagged `ends_packet` so
/// the caller can re-roll before admitting the next packet.
pub fn advance_garbage(pending: &mut PendingQueue, lines_cleared: u32, now: Time) -> PendingQueue {
    let mut spawned = PendingQueue::new();
    if lines_cleared > 0 {
        return spawned;
    }
    let mut budget = GARBAGE_ENTRY_CAP;
    for p in pending.iter_mut() {
        if budget == 0 {
            break;
        }
        if p.arrives_at > now {
            continue;
        }
        let take = p.lines.min(budget);
        if take > 0 {
            p.lines -= take;
            budget -= take;
            spawned.push(Pending {
                lines: take,
                arrives_at: p.arrives_at,
                id: p.id,
                hole: p.hole,
                revealed_at: p.revealed_at,
                ends_packet: p.ends_packet && p.lines == 0,
            });
        }
    }
    pending.retain(|p| p.lines > 0);
    if budget == 0 {
        pending.sort_by_key(|p| p.arrives_at > now);
    }
    spawned
}

/// Row where a piece spawns (`boardbuffer - 2`), i.e. two rows above the
/// visible field. Our boards are y-up with row 0 at the bottom, so the
/// asset's top-down row `r` is our `39 - r`.
pub const SPAWN_ROW_TOP_DOWN: u32 = 18;

/// Garbage smash: the very top row of the buffer is completely full.
/// The asset's `AreWeToppedYet` checks `board[0].every(cell => cell)`,
/// and `PushLine` refuses to shift once that row is full, so the stack
/// never overflows past it.
///
/// There is NO height-cap death in TETR.IO: a full search of the asset
/// found only `topout` and `garbagesmash`, and every height-related code
/// path (`PieceMayLockHere`'s `besty < B`, the skyline effect) is a
/// warning or a visual, never lethal.
pub fn garbage_smashed(board: &Board) -> bool {
    (0..10).all(|x| board.cols[x] >> 39 & 1 == 1)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GarbageEntry {
    pub inserted: u32,
    pub smashed: bool,
}

/// Enter an instant garbage batch, returning the number of rows inserted
/// before any garbage smash.
///
/// `TakeAllDamage` iterates one line at a time (asset 26947) and calls
/// `AreWeToppedYet` immediately before each `PushLine` (26990); `PushLine`
/// itself also rejects a full top row (27267). Checking per line matters:
/// an earlier line in this batch can make a later line lethal.
pub fn enter_garbage(board: &mut Board, rows: u32, hole: usize) -> GarbageEntry {
    let mut inserted = 0;
    for _ in 0..rows {
        if garbage_smashed(board) {
            return GarbageEntry {
                inserted,
                smashed: true,
            };
        }
        board.insert_garbage(1, hole);
        inserted += 1;
    }
    GarbageEntry {
        inserted,
        smashed: false,
    }
}
/// Enter public garbage without choosing its hidden one-hole column.
///
/// The same per-line garbage-smash boundary is retained, while the board
/// records a belief row rather than fabricating a concrete canonical row.
pub fn enter_unknown_garbage(board: &mut Board, rows: u32) -> GarbageEntry {
    let mut inserted = 0;
    for _ in 0..rows {
        if garbage_smashed(board) {
            return GarbageEntry {
                inserted,
                smashed: true,
            };
        }
        board.insert_unknown_garbage(1);
        inserted += 1;
    }
    GarbageEntry {
        inserted,
        smashed: false,
    }
}

/// Outcome of trying to bring the next piece in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spawn {
    /// The piece fits at its spawn position.
    Clear,
    /// Spawn was blocked but a Clutch Clear lifted the piece; the value
    /// is how many rows up it had to go.
    Clutched(u32),
    /// Blocked with no rescue available: block out.
    BlockedOut,
}

/// Resolve spawning `piece`, with Clutch Clear enabled (`clutch: 1` in
/// the TL preset). `last_was_clear` is the asset's `S.lastwasclear`:
/// written only by `ClearLines`, so it survives a hold.
///
/// Asset behaviour (`ConsiderBlockout`): if the spawn pose collides, and
/// the PREVIOUS lock cleared at least one row, the piece is walked one
/// row at a time toward the top of the buffer until it fits. There is no
/// horizontal movement and no rotation — a pure vertical lift.
///
/// The asset's `IsOccupied` tests the un-rounded `y`, which makes the
/// topmost board row out of bounds for a falling piece, so the highest
/// usable position leaves the piece one row below the very top.
pub fn resolve_spawn(board: &Board, piece: Piece, last_was_clear: bool, clutch: bool) -> Spawn {
    let spawn = piece.spawn();
    if !board.collides_active(&spawn) {
        return Spawn::Clear;
    }
    if !last_was_clear || !clutch {
        return Spawn::BlockedOut;
    }
    // Walk upward. `spawn.y` is the y-up anchor; the asset tests anchors
    // from just above spawn up to the top of the buffer.
    for lift in 1..=SPAWN_ROW_TOP_DOWN {
        let lifted = spawn.offset(0, lift as i8);
        if !board.collides_active(&lifted) {
            return Spawn::Clutched(lift);
        }
    }
    Spawn::BlockedOut
}

#[cfg(test)]
mod tests {
    use super::*;

    fn queue(lines: &[u32]) -> PendingQueue {
        lines
            .iter()
            .enumerate()
            .map(|(i, &lines)| Pending {
                lines,
                arrives_at: Time::ZERO,
                id: i as u32,
                hole: None,
                revealed_at: None,
                ends_packet: true,
            })
            .collect()
    }

    fn outcome(packets: &[u32]) -> Outcome {
        Outcome {
            packets: packets.to_vec(),
            total: packets.iter().sum(),
            surge: 0,
        }
    }

    /// One packet must keep cancelling across several pending entries.
    #[test]
    fn packet_cancels_across_pending_boundaries() {
        let mut out = outcome(&[5]);
        let mut pending = queue(&[2, 2]);
        let canceled = cancel_against_pending(&mut out, &mut pending, OPENER_PIECES, 0);
        assert_eq!(canceled.lines, 4, "must drain both pending entries");
        assert!(pending.is_empty());
        assert_eq!(out.total, 1, "remainder goes to the opponent");
    }

    /// Several packets must be consumed by one large pending entry.
    #[test]
    fn pending_absorbs_several_packets() {
        let mut out = outcome(&[2, 2, 2]);
        let mut pending = queue(&[5]);
        let canceled = cancel_against_pending(&mut out, &mut pending, OPENER_PIECES, 0);
        assert_eq!(canceled.lines, 5);
        assert_eq!(pending_total(&pending), 0);
        assert_eq!(out.total, 1, "6 attack vs 5 garbage leaves 1");
    }

    /// Opener phase cancels at double rate, so half the attack clears
    /// twice its own lines.
    #[test]
    fn opener_rate_doubles_cancellation() {
        let mut out = outcome(&[2]);
        let mut pending = queue(&[4]);
        let canceled = cancel_against_pending(&mut out, &mut pending, 0, 0);
        assert_eq!(canceled.lines, 4);
        assert_eq!(out.total, 0, "2 attack cancels 4 lines at opener rate");
    }

    /// A double-rate budget must span pending entries. Charging each
    /// entry a rounded-up attack line would lose the odd half.
    #[test]
    fn opener_budget_spans_split_pending_packets() {
        let mut out = outcome(&[1]);
        let mut pending = queue(&[1, 1]);
        let canceled = cancel_against_pending(&mut out, &mut pending, 0, 0);
        assert_eq!(
            canceled.lines, 2,
            "1 attack cancels 2 lines even when split"
        );
        assert!(pending.is_empty());
        assert_eq!(out.total, 0);
    }

    /// Asset `FightLines` (26867-26890) keeps sendable attack separate
    /// from opener-only cancellation credit; unused credit must not become
    /// extra outgoing attack.
    #[test]
    fn opener_credit_does_not_fold_back_into_attack() {
        let mut out = outcome(&[3]);
        let mut pending = queue(&[2]);
        let canceled = cancel_against_pending(&mut out, &mut pending, 0, 0);
        assert_eq!(canceled.lines, 2);
        assert_eq!(out.total, 1, "3 attack versus 2 pending must send 1");
    }

    /// Each asset `FightLines` call re-evaluates opener eligibility after
    /// the preceding packet has changed pending and sent totals
    /// (26867-26890, 29914-29918).
    #[test]
    fn opener_eligibility_is_recomputed_per_packet() {
        let mut out = outcome(&[1, 1]);
        let mut pending = queue(&[6]);
        let canceled = cancel_against_pending(&mut out, &mut pending, 0, 5);
        assert_eq!(canceled.lines, 3);
        assert_eq!(pending_total(&pending), 3);
        assert_eq!(out.total, 0);
    }

    #[test]
    fn opener_rate_includes_equal_pending_and_sent() {
        let mut out = outcome(&[1]);
        let mut pending = queue(&[3]);
        let canceled = cancel_against_pending(&mut out, &mut pending, 0, 3);
        assert_eq!(canceled.lines, 2, "equal totals must still cancel double");
        assert_eq!(pending_total(&pending), 1);
        assert_eq!(out.total, 0);
    }

    #[test]
    fn opener_rate_requires_being_behind() {
        let behind = queue(&[3]);
        assert_eq!(opener_rate(0, 0, &behind), 2);
        assert_eq!(
            opener_rate(0, 5, &behind),
            1,
            "ahead on damage: normal rate"
        );
        assert_eq!(
            opener_rate(OPENER_PIECES, 0, &behind),
            1,
            "past the opener phase: normal rate"
        );
    }

    #[test]
    fn zero_passthrough_cancels_crossing_attacks_without_reducing_sent() {
        let mut p0 = ZeroPassthrough::default();
        let mut p1 = ZeroPassthrough::default();

        let from_p0 = p0.outgoing(2).expect("P0 sends two lines");
        let from_p1 = p1.outgoing(2).expect("P1 sends two lines");

        assert_eq!(from_p0.iid, 1);
        assert_eq!(from_p1.iid, 1);
        assert_eq!(from_p0.ackiid, 0);
        assert_eq!(from_p1.ackiid, 0);
        assert_eq!(p1.incoming(from_p0), 0);
        assert_eq!(p0.incoming(from_p1), 0);
    }

    #[test]
    fn zero_passthrough_drops_acked_packets_before_cross_canceling() {
        let mut ledger = ZeroPassthrough::default();
        let first = ledger.outgoing(3).expect("first packet");
        let second = ledger.outgoing(4).expect("second packet");
        assert_eq!((first.iid, second.iid), (1, 2));

        assert_eq!(
            ledger.incoming(GarbageInteraction {
                iid: 1,
                ackiid: 1,
                lines: 2,
            }),
            0,
            "the acknowledged first packet is dropped; incoming cancels second"
        );
        assert_eq!(
            ledger.incoming(GarbageInteraction {
                iid: 2,
                ackiid: 1,
                lines: 3,
            }),
            1,
            "only two unacknowledged lines remain to cancel"
        );
    }

    #[test]
    fn outgoing_interaction_acknowledges_latest_incoming_iid() {
        let mut ledger = ZeroPassthrough::default();
        assert_eq!(
            ledger.incoming(GarbageInteraction {
                iid: 7,
                ackiid: 0,
                lines: 1,
            }),
            1
        );

        let outgoing = ledger.outgoing(1).expect("outgoing packet");
        assert_eq!(outgoing.ackiid, 7);
    }

    /// Clearing lines blocks garbage entry; packets stay queued.
    #[test]
    fn clearing_blocks_garbage_entry() {
        let mut pending = queue(&[2]);
        let spawned = advance_garbage(&mut pending, 1, Time::from_logic_frame(6));
        assert!(spawned.is_empty());
        assert_eq!(pending_total(&pending), 2);

        let spawned = advance_garbage(&mut pending, 0, Time::from_logic_frame(6));
        assert_eq!(spawned.len(), 1, "non-clearing placement lets it in");
        assert!(pending.is_empty());
    }

    /// Entry is gated by an ABSOLUTE arrival frame, so how many pieces
    /// fit inside the flight depends on the player's rate, not on a
    /// per-placement countdown.
    #[test]
    fn garbage_entry_is_gated_by_absolute_arrival_frame() {
        let sent_at = Time::from_logic_frame(6);
        let fresh = || {
            let mut q = PendingQueue::new();
            q.push(Pending {
                lines: 2,
                arrives_at: sent_at + GARBAGE_TRAVEL,
                id: 0,
                hole: None,
                revealed_at: None,
                ends_packet: true,
            });
            q
        };

        // Fast play: locks at 12, 18, 24... The packet arrives at 26, so
        // the first four locks after the send all pass it by.
        let mut fast = fresh();
        let mut locks = 0;
        let mut now = 6;
        loop {
            now += 6;
            locks += 1;
            if !advance_garbage(&mut fast, 0, Time::from_logic_frame(now)).is_empty() {
                break;
            }
            assert!(locks < 10, "must arrive eventually");
        }
        assert_eq!(
            locks, 4,
            "at 6 frames per piece, four locks fit before frame 26"
        );

        // Slow play: a single 30-frame placement already outlasts it.
        let mut slow = fresh();
        assert!(
            !advance_garbage(&mut slow, 0, sent_at + Duration::from_logic_frames(30)).is_empty(),
            "one slow placement outlasts the flight"
        );
    }

    #[test]
    fn ready_garbage_enters_around_in_flight_packets() {
        let mut pending = PendingQueue::new();
        pending.push(Pending {
            lines: 4,
            arrives_at: Time::from_logic_frame(10),
            id: 1,
            hole: Some(3),
            revealed_at: None,
            ends_packet: true,
        });
        pending.push(Pending {
            lines: 1,
            arrives_at: Time::ZERO,
            id: 2,
            hole: Some(4),
            revealed_at: None,
            ends_packet: true,
        });

        let spawned = advance_garbage(&mut pending, 0, Time::ZERO);

        assert_eq!(spawned.len(), 1);
        assert_eq!((spawned[0].id, spawned[0].lines), (2, 1));
        assert_eq!(pending.len(), 1);
        assert_eq!((pending[0].id, pending[0].lines), (1, 4));
    }

    #[test]
    fn capped_entry_keeps_all_ready_remainders_ahead_of_skipped_packets() {
        let mut pending = queue(&[5, 4, 4, 4, 6, 2]);
        for packet in &mut pending[1..4] {
            packet.arrives_at = Time::from_logic_frame(7);
        }
        let state = |q: &PendingQueue| q.iter().map(|p| (p.id, p.lines)).collect::<Vec<_>>();
        let before = pending.clone();
        assert!(advance_garbage(&mut pending, 1, Time::ZERO).is_empty());
        assert_eq!(pending, before);
        let entered = advance_garbage(&mut pending, 0, Time::ZERO);
        assert_eq!(state(&entered), [(0, 5), (4, 3)]);
        assert_eq!(state(&pending), [(4, 3), (5, 2), (1, 4), (2, 4), (3, 4)]);
        cancel_against_pending(&mut outcome(&[5]), &mut pending, OPENER_PIECES, 0);
        assert_eq!(state(&pending), [(1, 4), (2, 4), (3, 4)]);
    }

    /// In-flight packets stay cancellable: the "no cancel while flying"
    /// rule belongs to Passthrough, which TL disables.
    #[test]
    fn in_flight_garbage_is_still_cancellable() {
        let mut pending = PendingQueue::new();
        pending.push(Pending {
            lines: 4,
            arrives_at: Time::ZERO + GARBAGE_TRAVEL,
            id: 0,
            hole: None,
            revealed_at: None,
            ends_packet: true,
        });
        let mut out = outcome(&[3]);
        let canceled = cancel_against_pending(&mut out, &mut pending, OPENER_PIECES, 0);
        assert_eq!(canceled.lines, 3, "a travelling packet must be cancellable");
        assert_eq!(pending_total(&pending), 1);
        assert_eq!(out.total, 0);
    }

    /// A single huge Surge cannot bury the field at once; the excess
    /// stays queued for the next entry opportunity.
    #[test]
    fn garbage_entry_is_capped_per_step() {
        let mut pending = PendingQueue::new();
        pending.push(Pending {
            lines: 20,
            arrives_at: Time::ZERO,
            id: 0,
            hole: Some(3),
            revealed_at: Some(Time::ZERO),
            ends_packet: true,
        });
        let first: u32 = advance_garbage(&mut pending, 0, Time::from_logic_frame(0))
            .iter()
            .map(|p| p.lines)
            .sum();
        assert_eq!(first, GARBAGE_ENTRY_CAP, "entry is capped");
        assert_eq!(pending_total(&pending), 20 - GARBAGE_ENTRY_CAP);

        let second: u32 = advance_garbage(&mut pending, 0, Time::from_logic_frame(0))
            .iter()
            .map(|p| p.lines)
            .sum();
        assert_eq!(second, GARBAGE_ENTRY_CAP, "the rest follows next step");
    }

    /// A packet split by the entry cap keeps the SAME hole column, so a
    /// big Surge lands as one aligned well instead of staggered ones.
    /// Only a separate packet may use a different column.
    #[test]
    fn split_packet_keeps_its_hole_column() {
        let mut pending = PendingQueue::new();
        pending.push(Pending {
            lines: 20,
            arrives_at: Time::ZERO,
            id: 0,
            hole: Some(3),
            revealed_at: Some(Time::ZERO),
            ends_packet: true,
        });
        pending.push(Pending {
            lines: 4,
            arrives_at: Time::ZERO,
            id: 1,
            hole: Some(7),
            revealed_at: Some(Time::ZERO),
            ends_packet: true,
        });

        let first = advance_garbage(&mut pending, 0, Time::from_logic_frame(0));
        assert!(
            first.iter().all(|p| p.hole == Some(3)),
            "the first batch belongs to the 20-row packet"
        );
        assert!(
            first.iter().all(|p| !p.ends_packet),
            "20 rows cannot drain under an 8-row cap"
        );
        let second = advance_garbage(&mut pending, 0, Time::from_logic_frame(0));
        assert!(
            second.iter().all(|p| p.hole == Some(3)),
            "its remainder must reuse the same column"
        );
        // Drain the rest of the big packet, then the next one appears.
        let mut later = PendingQueue::new();
        while !pending.is_empty() {
            later = advance_garbage(&mut pending, 0, Time::from_logic_frame(0));
        }
        assert_eq!(
            later.last().map(|p| p.hole),
            Some(Some(7)),
            "a separate packet uses its own column"
        );
        assert!(
            later.iter().any(|p| p.ends_packet),
            "the final batch drains its packet"
        );
    }

    /// Clutch Clear is the difference between life and death at the same
    /// board: `clutch: 1` in the TL preset, and the asset gates it on the
    /// PREVIOUS lock having cleared at least one row.
    #[test]
    fn clearing_a_line_rescues_a_blocked_spawn() {
        // Fill the buffer up to just below the spawn pose so the spawn
        // collides but a lift of a few rows fits.
        let mut b = Board::default();
        for x in 0..10 {
            b.cols[x] = (1u64 << 22) - 1; // rows 0..21 solid
        }
        let piece = Piece::T;
        assert_ne!(
            resolve_spawn(&b, piece, true, true),
            Spawn::BlockedOut,
            "after a clear the piece must be lifted to safety"
        );
        assert_eq!(
            resolve_spawn(&b, piece, false, true),
            Spawn::BlockedOut,
            "without a clear the same board is lethal"
        );
        assert_eq!(
            resolve_spawn(&b, piece, true, false),
            Spawn::BlockedOut,
            "with clutch disabled the same board is lethal"
        );
    }

    #[test]
    fn clutch_lifts_an_i_only_to_the_last_active_row() {
        // This column blocks every I spawn candidate through anchor y=35.
        // Lift 17 puts the horizontal I on row 38; lift 18 would put it on
        // engine row 39, whose asset raw y is -0.04 and therefore illegal.
        let mut board = Board::default();
        for y in 21..=37 {
            board.cols[3] |= 1 << y;
        }

        assert_eq!(
            resolve_spawn(&board, Piece::I, true, true),
            Spawn::Clutched(17)
        );
    }

    /// An unobstructed spawn needs no rescue.
    #[test]
    fn open_spawn_is_clear() {
        let b = Board::default();
        for piece in crate::piece::PIECES {
            assert_eq!(resolve_spawn(&b, piece, false, true), Spawn::Clear);
        }
    }

    /// Even with a clear, a buffer filled to the top cannot be escaped.
    #[test]
    fn clutch_cannot_rescue_a_full_buffer() {
        let mut b = Board::default();
        for x in 0..10 {
            b.cols[x] = u64::MAX >> (64 - 40); // rows 0..39 solid
        }
        assert_eq!(resolve_spawn(&b, Piece::T, true, true), Spawn::BlockedOut);
    }

    /// Garbage smash: the top buffer row full. This is a distinct death
    /// from block out, and TETR.IO has no height-cap death at all.
    #[test]
    fn garbage_smash_needs_the_whole_top_row() {
        let mut b = Board::default();
        for x in 0..9 {
            b.cols[x] |= 1 << 39;
        }
        assert!(!garbage_smashed(&b), "one gap is still survivable");
        b.cols[9] |= 1 << 39;
        assert!(garbage_smashed(&b), "a full top row is a garbage smash");
    }
    /// Instant entry checks before every line (asset 26947, 26990). A
    /// lone top-row cell therefore gets shifted out and discarded:
    /// `AreWeToppedYet` requires the entire row (27172-27173).
    #[test]
    fn partial_top_row_does_not_smash() {
        let mut b = Board::default();
        b.cols[0] = 1 << 39;

        assert_eq!(
            enter_garbage(&mut b, 1, 5),
            GarbageEntry {
                inserted: 1,
                smashed: false,
            }
        );
        assert_eq!(b.cols[0] >> 39 & 1, 0, "the top cell is discarded");
        assert_eq!(b.garbage_rows(), 1, "the garbage line still enters");
    }

    /// `PushLine` refuses the shift when `AreWeToppedYet` sees a full
    /// top row (asset 27267), so garbage-smash must leave the board intact.
    #[test]
    fn full_top_row_smashes_without_pushing() {
        let mut b = Board::default();
        for x in 0..10 {
            b.cols[x] = 1 << 39;
        }
        let before = b.clone();

        assert_eq!(
            enter_garbage(&mut b, 1, 5),
            GarbageEntry {
                inserted: 0,
                smashed: true,
            }
        );
        assert_eq!(b, before, "the rejected garbage line must not enter");
    }

    /// The check is inside the asset's per-line loop (26947, 26990), not
    /// once per admitted batch. The first shift can therefore make the top
    /// row full, causing the second line to smash and the rest not to enter.
    #[test]
    fn garbage_batch_can_smash_after_an_earlier_line_enters() {
        let mut b = Board::default();
        b.cols[0] = 1 << 39;
        for x in 0..10 {
            b.cols[x] |= 1 << 38;
        }

        assert_eq!(
            enter_garbage(&mut b, 4, 5),
            GarbageEntry {
                inserted: 1,
                smashed: true,
            }
        );
        assert!(garbage_smashed(&b), "row 38 reaches the top after one push");
        assert_eq!(
            b.garbage_rows(),
            1,
            "only the line before the smash may enter"
        );
    }

    #[test]
    fn unknown_garbage_reports_only_rows_inserted_before_mid_batch_smash() {
        let mut board = Board::default();
        board.cols[0] = 1 << 39;
        for column in &mut board.cols {
            *column |= 1 << 38;
        }

        assert_eq!(
            enter_unknown_garbage(&mut board, 4),
            GarbageEntry {
                inserted: 1,
                smashed: true,
            }
        );
    }
}
