use crate::piece::Piece;
use crate::rng::ParkMillerRng;

pub(crate) const TETRIO_PIECES: [Piece; 7] = [
    Piece::Z,
    Piece::L,
    Piece::O,
    Piece::S,
    Piece::I,
    Piece::J,
    Piece::T,
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BagStreamSnapshot {
    pub remaining: Vec<Piece>,
    pub rng_state: u32,
    pub rng_draws: u64,
    pub no_szo: bool,
    pub first_bag: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct BagStream {
    remaining: Vec<Piece>,
    rng: ParkMillerRng,
    no_szo: bool,
    first_bag: bool,
}

impl BagStream {
    pub(crate) fn new(seed: u64, no_szo: bool) -> Self {
        Self {
            remaining: Vec::new(),
            rng: ParkMillerRng::new(seed),
            no_szo,
            first_bag: true,
        }
    }
    pub(crate) fn from_remaining_mask(seed: u64, remaining_mask: u8) -> Option<Self> {
        Self::from_public_belief(seed, remaining_mask, remaining_mask.count_ones() as usize)
    }

    /// Sample an ordered hidden suffix from a public bag posterior.
    ///
    /// `possible_mask` may also contain pieces from an omitted consumed prefix;
    /// exactly `remaining_count` pieces belong to the future suffix.
    pub(crate) fn from_public_belief(
        seed: u64,
        possible_mask: u8,
        remaining_count: usize,
    ) -> Option<Self> {
        if possible_mask == 0
            || possible_mask & !0x7f != 0
            || remaining_count == 0
            || remaining_count > possible_mask.count_ones() as usize
        {
            return None;
        }
        let mut rng = ParkMillerRng::new(seed);
        let mut remaining = TETRIO_PIECES
            .into_iter()
            .filter(|piece| possible_mask & (1 << piece.index()) != 0)
            .collect::<Vec<_>>();
        rng.shuffle(&mut remaining);
        remaining.truncate(remaining_count);
        remaining.reverse();
        Some(Self {
            remaining,
            rng,
            no_szo: false,
            first_bag: false,
        })
    }

    pub(crate) fn draw(&mut self) -> Piece {
        if self.remaining.is_empty() {
            self.refill();
        }
        self.remaining.pop().expect("refilled bag is non-empty")
    }

    pub(crate) fn draws(&self) -> u64 {
        self.rng.draws()
    }
    pub(crate) fn snapshot(&self) -> BagStreamSnapshot {
        BagStreamSnapshot {
            remaining: self.remaining.clone(),
            rng_state: self.rng.state(),
            rng_draws: self.rng.draws(),
            no_szo: self.no_szo,
            first_bag: self.first_bag,
        }
    }

    pub(crate) fn from_snapshot(snapshot: BagStreamSnapshot) -> Option<Self> {
        if snapshot.remaining.len() > TETRIO_PIECES.len() {
            return None;
        }
        let mut present = [false; 7];
        for piece in &snapshot.remaining {
            if present[piece.index()] {
                return None;
            }
            present[piece.index()] = true;
        }
        Some(Self {
            remaining: snapshot.remaining,
            rng: ParkMillerRng::from_state(snapshot.rng_state, snapshot.rng_draws)?,
            no_szo: snapshot.no_szo,
            first_bag: snapshot.first_bag,
        })
    }

    fn refill(&mut self) {
        let mut bag = TETRIO_PIECES.to_vec();
        self.rng.shuffle(&mut bag);
        if self.first_bag && self.no_szo {
            while matches!(bag[0], Piece::S | Piece::Z | Piece::O) {
                bag.rotate_left(1);
            }
        }
        self.first_bag = false;
        bag.reverse();
        self.remaining = bag;
    }
}

#[derive(Clone, Debug)]
pub struct ReplayPieceStream {
    bag: BagStream,
    current: Piece,
    hold: Option<Piece>,
    hold_locked: bool,
    placement_used_hold: bool,
}

impl ReplayPieceStream {
    pub fn new(seed: u64, no_szo: bool) -> Self {
        let mut bag = BagStream::new(seed, no_szo);
        let current = bag.draw();
        Self {
            bag,
            current,
            hold: None,
            hold_locked: false,
            placement_used_hold: false,
        }
    }

    pub fn current(&self) -> Piece {
        self.current
    }

    pub fn hold_piece(&self) -> Option<Piece> {
        self.hold
    }

    pub fn placement_used_hold(&self) -> bool {
        self.placement_used_hold
    }

    pub fn hold(&mut self) -> bool {
        if self.hold_locked {
            return false;
        }
        let outgoing = self.current;
        self.current = self
            .hold
            .replace(outgoing)
            .unwrap_or_else(|| self.bag.draw());
        self.hold_locked = true;
        self.placement_used_hold = true;
        true
    }

    pub fn lock(&mut self) -> Piece {
        let placed = self.current;
        self.current = self.bag.draw();
        self.hold_locked = false;
        self.placement_used_hold = false;
        placed
    }
}

pub fn replay_bag(seed: u64, no_szo: bool, count: usize) -> Vec<Piece> {
    let mut bag = BagStream::new(seed, no_szo);
    (0..count).map(|_| bag.draw()).collect()
}
