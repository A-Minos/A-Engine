//! SRS+ kick tables, transcribed verbatim from the live `tetrio.js` asset
//! (build 2026-05-04T210001, extracted by EdamAme-x/tetris-analyzes).
//!
//! IMPORTANT: entries are in TETR.IO's native convention (y positive =
//! DOWN) and exclude the implicit first (0, 0) test. `kick_offsets`
//! negates dy so the engine (y-up) applies them correctly.

use crate::piece::Piece;

type Table = &'static [(i8, i8)];

const EMPTY: Table = &[];

/// JLSTZ + O share this table (O never kicks in SRS+; rotation is a no-op
/// shape-wise, handled by identical cell tables).
const JLSTZ: [Table; 16] = kick_matrix([
    // from 0
    (
        EMPTY,                                          // 0->0 unused
        &[(-1, 0), (-1, -1), (0, 2), (-1, 2)],          // 0->1
        &[(0, -1), (1, -1), (-1, -1), (1, 0), (-1, 0)], // 0->2 (180)
        &[(1, 0), (1, -1), (0, 2), (1, 2)],             // 0->3
    ),
    // from 1
    (
        &[(1, 0), (1, 1), (0, -2), (1, -2)],           // 1->0
        EMPTY,                                         // 1->1
        &[(1, 0), (1, 1), (0, -2), (1, -2)],           // 1->2
        &[(1, 0), (1, -2), (1, -1), (0, -2), (0, -1)], // 1->3 (180)
    ),
    // from 2
    (
        &[(0, 1), (-1, 1), (1, 1), (-1, 0), (1, 0)], // 2->0 (180)
        &[(-1, 0), (-1, -1), (0, 2), (-1, 2)],       // 2->1
        EMPTY,                                       // 2->2
        &[(1, 0), (1, -1), (0, 2), (1, 2)],          // 2->3
    ),
    // from 3
    (
        &[(-1, 0), (-1, 1), (0, -2), (-1, -2)],           // 3->0
        &[(-1, 0), (-1, -2), (-1, -1), (0, -2), (0, -1)], // 3->1 (180)
        &[(-1, 0), (-1, 1), (0, -2), (-1, -2)],           // 3->2
        EMPTY,                                            // 3->3
    ),
]);

/// I piece (SRS+ symmetric variant).
const I: [Table; 16] = kick_matrix([
    (
        EMPTY,
        &[(1, 0), (-2, 0), (-2, 1), (1, -2)], // 0->1
        &[(0, -1)],                           // 0->2
        &[(-1, 0), (2, 0), (2, 1), (-1, -2)], // 0->3
    ),
    (
        &[(-1, 0), (2, 0), (-1, 2), (2, -1)], // 1->0
        EMPTY,
        &[(-1, 0), (2, 0), (-1, -2), (2, 1)], // 1->2
        &[(1, 0)],                            // 1->3
    ),
    (
        &[(0, 1)],                            // 2->0
        &[(-2, 0), (1, 0), (-2, -1), (1, 2)], // 2->1
        EMPTY,
        &[(2, 0), (-1, 0), (2, -1), (-1, 2)], // 2->3
    ),
    (
        &[(1, 0), (-2, 0), (1, 2), (-2, -1)], // 3->0
        &[(-1, 0)],                           // 3->1
        &[(1, 0), (-2, 0), (1, -2), (-2, 1)], // 3->2
        EMPTY,
    ),
]);

const fn kick_matrix(rows: [(Table, Table, Table, Table); 4]) -> [Table; 16] {
    let mut out: [Table; 16] = [EMPTY; 16];
    let mut from = 0;
    while from < 4 {
        let (a, b, c, d) = (rows[from].0, rows[from].1, rows[from].2, rows[from].3);
        out[from * 4] = a;
        out[from * 4 + 1] = b;
        out[from * 4 + 2] = c;
        out[from * 4 + 3] = d;
        from += 1;
    }
    out
}

/// Kick offsets to try after the implicit in-place test, y-up.
#[inline(always)]
pub fn kick_offsets(piece: Piece, from: u8, to: u8) -> impl Iterator<Item = (i8, i8)> {
    let table: Table = match piece {
        Piece::I => I[from as usize * 4 + to as usize],
        Piece::O => EMPTY,
        _ => JLSTZ[from as usize * 4 + to as usize],
    };
    table.iter().map(|&(dx, dy)| (dx, -dy))
}
