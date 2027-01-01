use serde::{Deserialize, Serialize};

/// Tetromino kinds. Order is the canonical index order used across tables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub enum Piece {
    I,
    O,
    T,
    L,
    J,
    S,
    Z,
}

pub const PIECES: [Piece; 7] = [
    Piece::I,
    Piece::O,
    Piece::T,
    Piece::L,
    Piece::J,
    Piece::S,
    Piece::Z,
];

/// Rotation states: 0 = spawn, 1 = CW, 2 = 180, 3 = CCW.
///
/// Cells are (x, y) offsets inside the piece's SRS bounding box,
/// y-up, origin at the box's bottom-left. JLSTZ+O use a 3x3 box
/// (O occupies its right-top quadrant so it spawns in columns 4-5),
/// I uses a 4x4 box. These match guideline SRS true rotations, which
/// is what the TETR.IO kick tables are defined against.
const CELLS: [[[(i8, i8); 4]; 4]; 7] = [
    // I
    [
        [(0, 2), (1, 2), (2, 2), (3, 2)],
        [(2, 3), (2, 2), (2, 1), (2, 0)],
        [(0, 1), (1, 1), (2, 1), (3, 1)],
        [(1, 3), (1, 2), (1, 1), (1, 0)],
    ],
    // O
    [
        [(1, 1), (2, 1), (1, 2), (2, 2)],
        [(1, 1), (2, 1), (1, 2), (2, 2)],
        [(1, 1), (2, 1), (1, 2), (2, 2)],
        [(1, 1), (2, 1), (1, 2), (2, 2)],
    ],
    // T
    [
        [(0, 1), (1, 1), (2, 1), (1, 2)],
        [(1, 2), (1, 1), (1, 0), (2, 1)],
        [(0, 1), (1, 1), (2, 1), (1, 0)],
        [(1, 2), (1, 1), (1, 0), (0, 1)],
    ],
    // L
    [
        [(0, 1), (1, 1), (2, 1), (2, 2)],
        [(1, 2), (1, 1), (1, 0), (2, 0)],
        [(0, 1), (1, 1), (2, 1), (0, 0)],
        [(0, 2), (1, 2), (1, 1), (1, 0)],
    ],
    // J
    [
        [(0, 2), (0, 1), (1, 1), (2, 1)],
        [(1, 2), (2, 2), (1, 1), (1, 0)],
        [(0, 1), (1, 1), (2, 1), (2, 0)],
        [(1, 2), (1, 1), (1, 0), (0, 0)],
    ],
    // S
    [
        [(1, 2), (2, 2), (0, 1), (1, 1)],
        [(1, 2), (1, 1), (2, 1), (2, 0)],
        [(1, 1), (2, 1), (0, 0), (1, 0)],
        [(0, 2), (0, 1), (1, 1), (1, 0)],
    ],
    // Z
    [
        [(0, 2), (1, 2), (1, 1), (2, 1)],
        [(2, 2), (1, 1), (2, 1), (1, 0)],
        [(0, 1), (1, 1), (1, 0), (2, 0)],
        [(1, 2), (0, 1), (1, 1), (0, 0)],
    ],
];

impl Piece {
    pub const fn index(self) -> usize {
        match self {
            Piece::I => 0,
            Piece::O => 1,
            Piece::T => 2,
            Piece::L => 3,
            Piece::J => 4,
            Piece::S => 5,
            Piece::Z => 6,
        }
    }

    pub const fn cells(self, rot: u8) -> [(i8, i8); 4] {
        CELLS[self.index()][rot as usize]
    }

    /// Spawn pose. The asset spawns at top-down row `boardbuffer - 2`
    /// (= 18), so I occupies that row alone and the 3-wide pieces occupy
    /// rows 17-18. Our board is y-up with row 0 at the bottom, i.e.
    /// `engine_y = 39 - asset_row`, giving I row 21 and the others rows
    /// 21-22. Verified cell-by-cell against the asset's matrices.
    pub const fn spawn(self) -> PieceState {
        PieceState {
            piece: self,
            rot: 0,
            x: 3,
            y: if matches!(self, Piece::I) { 19 } else { 20 },
        }
    }
}

/// A positioned piece: bounding-box origin (x, y) in board coordinates.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub struct PieceState {
    pub piece: Piece,
    pub rot: u8,
    pub x: i8,
    pub y: i8,
}

impl PieceState {
    pub fn cells(&self) -> [(i8, i8); 4] {
        let rel = self.piece.cells(self.rot);
        let mut out = [(0i8, 0i8); 4];
        for (i, (dx, dy)) in rel.iter().enumerate() {
            out[i] = (self.x + dx, self.y + dy);
        }
        out
    }

    pub fn offset(&self, dx: i8, dy: i8) -> PieceState {
        PieceState {
            x: self.x + dx,
            y: self.y + dy,
            ..*self
        }
    }
}
