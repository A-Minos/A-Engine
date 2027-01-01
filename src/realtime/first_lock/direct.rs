//! Every open column uses the same taps for every piece that fits there.
//! The active piece can also use a suffix of a longer Hold program.
//! Only the timestamps depend on the current query.
use super::{InputEvent, InputKey, PieceState, Time, rotation_key, tap};
use crate::{
    PIECES, Piece,
    movegen::{Heights, OpenLandings},
};

#[derive(Clone, Copy, Debug)]
pub(super) struct Column {
    piece: Piece,
    rot: u8,
    x: i8,
    index: u8,
    pub start: u16,
    pub end: u16,
}

impl Column {
    pub(super) fn at(&self, heights: &[Heights; 2]) -> PieceState {
        PieceState {
            piece: self.piece,
            rot: self.rot,
            x: self.x,
            y: heights.as_flattened().as_flattened()[self.index as usize],
        }
    }
}

const REACH: i8 = 5;
type Paths = [(u16, u16); 2 * REACH as usize + 1];
const COLUMNS: usize = 34;
const TAPS: usize = 4 * (2 * REACH as usize + 1) * (REACH as usize + 3);

#[derive(Clone, Copy)]
pub(super) struct Plan {
    columns: [Column; COLUMNS * 2],
    pub active_count: usize,
    count: usize,
    end: u16,
}

const fn fits(piece: Piece, rot: u8, x: i8) -> bool {
    let cells = piece.cells(rot);
    let mut i = 0;
    while i < cells.len() {
        let col = x + cells[i].0;
        if col < 0 || col >= 10 {
            return false;
        }
        i += 1;
    }
    true
}

struct Keymap {
    active: [Paths; 4],
    held: [Paths; 4],
    taps: [[InputEvent; 2]; TAPS],
    len: u16,
}

impl Keymap {
    const fn tap(&mut self, key: InputKey) {
        self.taps[self.len as usize] = tap(Time::ZERO, key);
        self.len += 1;
    }

    const fn column(&mut self, rot: u8, dx: i8) {
        use InputKey::*;
        let mut needed = false;
        let mut turn_first = false;
        let mut i = 0;
        while i < PIECES.len() {
            let piece = PIECES[i];
            let x = piece.spawn().x + dx;
            if rot < OpenLandings::rotations(piece) && fits(piece, rot, x) {
                needed = true;
                turn_first |= !fits(piece, 0, x);
            }
            i += 1;
        }
        if !needed {
            return;
        }
        let start = 2 * self.len;
        self.tap(Hold);
        if turn_first {
            self.tap(rotation_key(0, rot));
        }
        let mut n = dx.abs();
        while n > 0 {
            self.tap(if dx < 0 { MoveLeft } else { MoveRight });
            n -= 1;
        }
        if rot != 0 && !turn_first {
            self.tap(rotation_key(0, rot));
        }
        self.tap(HardDrop);
        let end = 2 * self.len;
        self.held[rot as usize][(dx + REACH) as usize] = (start, end);

        // With the turn at the end, skipping lateral taps just selects
        // a closer column. Retain the first (lowest-addressed) program.
        let mut dx = dx;
        let mut at = start + 2;
        loop {
            let slot = &mut self.active[rot as usize][(dx + REACH) as usize];
            if slot.1 == 0 {
                *slot = (at, end);
            }
            if turn_first || dx == 0 {
                break;
            }
            dx -= dx.signum();
            at += 2;
        }
    }

    const fn compile() -> Self {
        let mut map = Self {
            active: [[(0, 0); 2 * REACH as usize + 1]; 4],
            held: [[(0, 0); 2 * REACH as usize + 1]; 4],
            taps: [tap(Time::ZERO, InputKey::HardDrop); TAPS],
            len: 0,
        };
        // One, two and four orientations are nested. Put the longest
        // programs first in each group so fewer timestamps need writing.
        let mut orientations = 1;
        while orientations <= 4 {
            let mut d = REACH;
            while d >= 0 {
                let mut rot = orientations / 2;
                while rot < orientations {
                    map.column(rot, d);
                    if d > 0 {
                        map.column(rot, -d);
                    }
                    rot += 1;
                }
                d -= 1;
            }
            orientations *= 2;
        }
        map
    }
}

static KEYMAP: Keymap = Keymap::compile();

pub(super) const PROGRAMS: &[InputEvent] =
    KEYMAP.taps.split_at(KEYMAP.len as usize).0.as_flattened();

impl Plan {
    const EMPTY: Self = Self {
        columns: [Column {
            piece: Piece::O,
            rot: 0,
            x: 0,
            index: 0,
            start: 0,
            end: 0,
        }; COLUMNS * 2],
        active_count: 0,
        count: 0,
        end: 0,
    };

    const fn branch(&mut self, piece: Piece, hold: bool) {
        let center = piece.spawn().x;
        let paths = if hold { &KEYMAP.held } else { &KEYMAP.active };
        let mut rot = 0;
        while rot < OpenLandings::rotations(piece) {
            let mut dx = -REACH;
            while dx <= REACH {
                let x = center + dx;
                if !fits(piece, rot, x) {
                    dx += 1;
                    continue;
                }
                let (start, end) = paths[rot as usize][(dx + REACH) as usize];
                self.end = if end > self.end { end } else { self.end };
                self.columns[self.count] = Column {
                    piece,
                    rot,
                    x,
                    index: OpenLandings::slot(hold, rot, x),
                    start,
                    end,
                };
                self.count += 1;
                dx += 1;
            }
            rot += 1;
        }
    }

    const fn compile(active: Piece, other: Option<Piece>) -> Self {
        let mut plan = Self::EMPTY;
        plan.branch(active, false);
        plan.active_count = plan.count;
        if let Some(piece) = other {
            plan.branch(piece, true);
        }
        plan
    }

    pub(super) fn stamp(&self, inputs: &mut [InputEvent], at: Time) {
        let (taps, _) = inputs[..self.end as usize].as_chunks_mut::<2>();
        for [press, release] in taps {
            press.at = at;
            release.at = at;
        }
    }

    pub(super) fn columns(&self) -> &[Column] {
        &self.columns[..self.count]
    }
}

pub(super) fn plan(active: Piece, other: Option<Piece>) -> &'static Plan {
    static PLANS: [[Plan; 8]; 7] = {
        let mut plans = [[Plan::EMPTY; 8]; 7];
        let mut i = 0;
        while i < PIECES.len() {
            let mut j = 0;
            while j <= PIECES.len() {
                let other = if j == PIECES.len() {
                    None
                } else {
                    Some(PIECES[j])
                };
                plans[i][j] = Plan::compile(PIECES[i], other);
                j += 1;
            }
            i += 1;
        }
        plans
    };
    &PLANS[active.index()][other.map_or(PIECES.len(), Piece::index)]
}
