use std::hash::{Hash, Hasher};

use crate::piece::PieceState;

/// Display-only color plane: `[x][y]` = palette code, 0 = empty,
/// 1..=7 = piece (`Piece::index() + 1`), 8 = known garbage,
/// 9 = unknown garbage, 10 = neutral legacy cell.
pub type Tint = [[u8; 40]; 10];

/// 10-column playfield, column-major u64 bitboards, y-up.
/// Rows 0-19 are visible; rows 20-39 are the hidden buffer.
#[derive(Clone, Debug, Default)]
pub struct Board {
    /// Occupancy per column; bit y = cell (x, y) filled.
    pub cols: [u64; 10],
    /// Subset of `cols` that is garbage material (for Garbage Special Bonus).
    pub garbage: [u64; 10],
    /// Rows occupied by public garbage with one unresolved hole per row.
    ///
    /// The concrete hole is deliberately absent. This belief plane blocks
    /// exact move generation but is never folded into canonical occupancy.
    pub unknown_garbage_rows: u64,
    /// Piece colors for rendering. None outside visualization so search
    /// clones stay cheap. Deliberately excluded from equality/hashing.
    pub tint: Option<Box<Tint>>,
}

impl PartialEq for Board {
    fn eq(&self, other: &Self) -> bool {
        self.cols == other.cols
            && self.garbage == other.garbage
            && self.unknown_garbage_rows == other.unknown_garbage_rows
    }
}

impl Eq for Board {}

impl Hash for Board {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.cols.hash(state);
        self.garbage.hash(state);
        self.unknown_garbage_rows.hash(state);
    }
}

const ROW_LIMIT: u64 = (1 << 40) - 1;

impl Board {
    pub fn occupied(&self, x: i8, y: i8) -> bool {
        if !(0..10).contains(&x) || y < 0 {
            return true;
        }
        if y >= 40 {
            return false;
        }
        self.cols[x as usize] >> y & 1 == 1 || self.unknown_garbage_rows >> y & 1 == 1
    }

    /// Collision for a falling tetromino, matching the asset's
    /// `IsOccupied` (`tetrio.pretty.js:27168-27169`). It rejects x outside
    /// `[0, W)` and raw y outside `[0, T)` before applying `Math.ceil`.
    /// It then rounds y upward; a missing rounded row or non-null cell
    /// blocks as well.
    /// Consequently an active cell mapped to asset row 0 has raw y
    /// `-0.04` and is already out of bounds: engine row 39 and above block
    /// active pieces. `occupied` deliberately retains its different
    /// terrain/corner-query bounds.
    pub fn collides_active(&self, s: &PieceState) -> bool {
        s.cells().iter().any(|&(x, y)| {
            !(0..10).contains(&x)
                || !(0..39).contains(&y)
                || self.cols[x as usize] >> y & 1 == 1
                || self.unknown_garbage_rows >> y & 1 == 1
        })
    }

    pub fn lock(&mut self, s: &PieceState) {
        let color = s.piece.index() as u8 + 1;
        for (x, y) in s.cells() {
            if (0..10).contains(&x) && (0..40).contains(&y) {
                self.cols[x as usize] |= 1 << y;
                if let Some(t) = self.tint.as_deref_mut() {
                    t[x as usize][y as usize] = color;
                }
            }
        }
    }

    pub fn full_rows(&self) -> u64 {
        self.cols
            .iter()
            .copied()
            .fold(ROW_LIMIT, |full, column| full & column)
    }

    /// Remove full rows. Returns (total lines, lines containing garbage material).
    pub fn clear_lines(&mut self) -> (u32, u32) {
        let full = self.full_rows();
        if full == 0 {
            return (0, 0);
        }
        let lines = full.count_ones();
        let garbage_rows = self.garbage.iter().fold(0, |rows, column| rows | column) & full;
        let garbage_lines = garbage_rows.count_ones();
        for x in 0..10 {
            self.cols[x] = collapse(self.cols[x], full);
            self.garbage[x] = collapse(self.garbage[x], full);
        }
        self.unknown_garbage_rows = collapse(self.unknown_garbage_rows, full);
        if let Some(t) = self.tint.as_deref_mut() {
            for col in t.iter_mut() {
                let mut w = 0;
                for y in 0..40 {
                    if full >> y & 1 == 0 {
                        col[w] = col[y];
                        w += 1;
                    }
                }
                for c in col.iter_mut().skip(w) {
                    *c = 0;
                }
            }
        }
        (lines, garbage_lines)
    }

    /// Insert `rows` garbage lines at the bottom with a hole at column
    /// `hole`, discarding cells shifted past row 39.
    ///
    /// This is only the bitboard shift. The official lethal check is a
    /// full top row before each line, not whether any discarded bit was
    /// occupied; `rules::enter_garbage` owns that per-line decision.
    pub fn insert_garbage(&mut self, rows: u32, hole: usize) {
        if rows == 0 {
            return;
        }
        // A batch at least as tall as the field buries everything: shift
        // amounts >= 64 are not even expressible, so handle it directly.
        if rows >= 40 {
            for x in 0..10 {
                let filled = if x == hole { 0 } else { ROW_LIMIT };
                self.cols[x] = filled;
                self.garbage[x] = filled;
                self.unknown_garbage_rows = 0;
            }
            if let Some(t) = self.tint.as_deref_mut() {
                for (x, col) in t.iter_mut().enumerate() {
                    col.fill(if x == hole { 0 } else { 8 });
                }
            }
            return;
        }
        let mask = (1u64 << rows) - 1;
        for x in 0..10 {
            self.cols[x] = (self.cols[x] << rows) & ROW_LIMIT;
            self.garbage[x] = (self.garbage[x] << rows) & ROW_LIMIT;
            if x == 0 {
                self.unknown_garbage_rows = (self.unknown_garbage_rows << rows) & ROW_LIMIT;
            }
            if x != hole {
                self.cols[x] |= mask;
                self.garbage[x] |= mask;
            }
        }
        if let Some(t) = self.tint.as_deref_mut() {
            let r = rows as usize;
            for (x, col) in t.iter_mut().enumerate() {
                for y in (r..40).rev() {
                    col[y] = col[y - r];
                }
                for c in col.iter_mut().take(r) {
                    *c = if x == hole { 0 } else { 8 };
                }
            }
        }
    }
    /// Insert public garbage whose hole has not been revealed.
    ///
    /// No hole is sampled. Each inserted row remains one deterministic
    /// unknown-garbage marker until a later observed state replaces it.
    pub fn insert_unknown_garbage(&mut self, rows: u32) {
        if rows == 0 {
            return;
        }
        if rows >= 40 {
            self.cols.fill(0);
            self.garbage.fill(0);
            self.unknown_garbage_rows = ROW_LIMIT;
            if let Some(tint) = self.tint.as_deref_mut() {
                for column in tint {
                    column.fill(9);
                }
            }
            return;
        }
        let mask = (1u64 << rows) - 1;
        for x in 0..10 {
            self.cols[x] = (self.cols[x] << rows) & ROW_LIMIT;
            self.garbage[x] = (self.garbage[x] << rows) & ROW_LIMIT;
        }
        self.unknown_garbage_rows = ((self.unknown_garbage_rows << rows) & ROW_LIMIT) | mask;
        if let Some(tint) = self.tint.as_deref_mut() {
            let rows = rows as usize;
            for column in tint {
                for y in (rows..40).rev() {
                    column[y] = column[y - rows];
                }
                column[..rows].fill(9);
            }
        }
    }

    pub fn unknown_garbage_at(&self, y: i8) -> bool {
        (0..40).contains(&y) && self.unknown_garbage_rows >> y & 1 == 1
    }

    pub fn without_unknown_garbage(mut self) -> Self {
        self.unknown_garbage_rows = 0;
        self
    }

    pub fn height(&self, x: usize) -> u32 {
        64 - (self.cols[x] | self.unknown_garbage_rows).leading_zeros()
    }

    pub fn is_empty(&self) -> bool {
        self.unknown_garbage_rows == 0 && self.cols.iter().all(|&c| c == 0)
    }

    pub fn garbage_rows(&self) -> u32 {
        let mut any = 0u64;
        for g in self.garbage {
            any |= g;
        }
        any.count_ones()
    }
}

/// Drop the bits selected by `full`, shifting higher bits down.
fn collapse(col: u64, mut full: u64) -> u64 {
    let mut out = col;
    while full != 0 {
        let y = full.trailing_zeros();
        let below = (1u64 << y) - 1;
        out = (out & below) | (out >> 1 & !below);
        full = (full >> 1) & !below;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collapse_removes_selected_rows() {
        // col bits: rows 0,1,2,3 = 1,0,1,1 ; clear rows 0 and 2
        let col = 0b1101u64;
        let full = 0b0101u64;
        assert_eq!(collapse(col, full), 0b10u64);
    }

    #[test]
    fn garbage_insert_and_clear() {
        let mut b = Board::default();
        b.insert_garbage(2, 3);
        assert_eq!(b.height(0), 2);
        assert_eq!(b.height(3), 0);
        assert_eq!(b.garbage_rows(), 2);
        // fill the holes -> both rows clear, garbage flag reported
        b.cols[3] |= 0b11;
        let (lines, garbage_lines) = b.clear_lines();
        assert_eq!(lines, 2);
        assert_eq!(garbage_lines, 2);
        assert!(b.is_empty());
        assert_eq!(b.garbage_rows(), 0);
    }

    #[test]
    fn clear_lines_counts_only_rows_containing_garbage() {
        let mut board = Board::default();
        board.insert_garbage(1, 3);
        board.cols[3] |= 1;
        for column in &mut board.cols {
            *column |= 1 << 1;
        }

        assert_eq!(board.clear_lines(), (2, 1));
    }

    /// The old test treated any discarded top-row bit as lethal. That was
    /// stricter than the asset: `IsFull` requires every top-row cell, so a
    /// partial row is pushed normally and its shifted-out cells disappear.
    #[test]
    fn insert_garbage_discards_a_partial_top_row() {
        let mut b = Board::default();
        b.cols[0] = 1 << 39;

        b.insert_garbage(1, 5);

        assert_eq!(b.cols[0] >> 39 & 1, 0, "the shifted cell is discarded");
        assert_eq!(b.garbage_rows(), 1, "the incoming row is still inserted");
    }

    /// Batch sizes are not bounded by the field height, and shifts of 64+
    /// are undefined. Both boundaries must stay panic-free.
    #[test]
    fn oversized_garbage_batches_are_safe() {
        for rows in [40u32, 41, 63, 64, 200] {
            let mut b = Board::default();
            b.cols[7] = 0b101;
            b.insert_garbage(rows, 4);
            assert_eq!(b.height(4), 0, "the hole column stays open");
            assert_eq!(b.height(0), 40, "every other column is buried");
        }
    }

    #[test]
    fn tint_follows_garbage_and_collapse() {
        let mut b = Board {
            tint: Some(Box::new([[0; 40]; 10])),
            ..Default::default()
        };
        b.insert_garbage(2, 3);
        {
            let t = b.tint.as_deref().unwrap();
            assert_eq!(t[0][0], 8);
            assert_eq!(t[3][0], 0);
        }
        b.cols[3] |= 0b11;
        b.clear_lines();
        let t = b.tint.as_deref().unwrap();
        assert!(t.iter().all(|col| col.iter().all(|&c| c == 0)));
    }
    #[test]
    fn occupied_keeps_terrain_query_bounds_at_the_top() {
        let mut board = Board::default();
        assert!(
            !board.occupied(4, 39),
            "an empty top terrain cell stays empty for T-spin corner queries"
        );
        assert!(
            !board.occupied(4, 40),
            "terrain queries above the stored board stay empty"
        );

        board.cols[4] = 1 << 39;
        assert!(board.occupied(4, 39), "stored top-row terrain is occupied");
    }
}
