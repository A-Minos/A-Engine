//! cargo run --release --example lock-frontier -- reverse-z
//! Start empty, no incoming garbage. Keep the fixed Z route and its terrain.
use super::*;
use std::collections::{HashMap, VecDeque};

const ROUTE: &[u8] = b"ALLDDDDDDDDDDDADRDDRDDRDDRDRCRCFAAFAACCFLFFLAARFRFLFLFARRCAAFFRFAACDCFLFFLCFAAFAAFAAFAFCCCDAFDC";
const GOAL: Cells = [(5, 5), (5, 6), (6, 6), (6, 7)];
// The sixth cell can extend the original stack by one row.
const HEIGHT: usize = 24;
type Rows = [u16; HEIGHT];

fn step(board: &Board, p: PieceState, key: u8) -> Option<PieceState> {
    let delta = match key {
        b'A' => 3,
        b'C' => 1,
        b'F' => 2,
        b'L' | b'R' | b'D' => {
            let q = match key {
                b'L' => p.offset(-1, 0),
                b'R' => p.offset(1, 0),
                _ => p.offset(0, -1),
            };
            return (!board.collides_active(&q)).then_some(q);
        }
        _ => unreachable!(),
    };
    let rot = (p.rot + delta) % 4;
    std::iter::once((0, 0))
        .chain(kick_offsets(p.piece, p.rot, rot))
        .map(|(dx, dy)| PieceState {
            rot,
            ..p.offset(dx, dy)
        })
        .find(|q| !board.collides_active(q))
}

// Added obstacles can enable a later kick elsewhere. Check for cheaper routes.
fn rotations(board: &Board) -> usize {
    let mut queue = VecDeque::from([(Piece::Z.spawn(), 0)]);
    let mut seen = HashSet::new();
    while let Some((p, n)) = queue.pop_front() {
        if !seen.insert(p) {
            continue;
        }
        if cells(p) == GOAL {
            return n;
        }
        for &key in b"LRDACF" {
            if let Some(q) = step(board, p, key) {
                if p.rot == q.rot {
                    queue.push_front((q, n));
                } else {
                    queue.push_back((q, n + 1));
                }
            }
        }
    }
    unreachable!("the fixed route must still fit")
}

// Track row identities: new rows are born above existing ones. Rows never
// swap order. If two surviving rows have no vertical contact, at least one
// row between them was erased. Charge each erased row to the highest final
// survivor below it, so distinct seams cannot spend the same clear.
fn erased(lower: u16, upper: u16) -> u32 {
    if lower & upper != 0 {
        return 0;
    }
    // Could a single restored full row suffice? Its tetromino segments must
    // each touch a cell of that piece in one of the two adjacent rows. A
    // horizontal I instead needs support directly below. Allow any partition
    // satisfying these tests, ignoring piece order and other collisions.
    let mut ends = 1u16;
    for x in 0..10 {
        if ends >> x & 1 == 0 {
            continue;
        }
        for w in 1..=4.min(10 - x) {
            let contact = if w == 4 { lower } else { lower | upper };
            if contact & (((1 << w) - 1) << x) != 0 {
                ends |= 1 << (x + w);
            }
        }
    }
    if ends >> 10 != 0 { 1 } else { 2 }
}

fn bound(rows: &[u16]) -> u32 {
    let blocks: u32 = rows.iter().map(|m| m.count_ones()).sum();
    let mut lines: u32 = rows.windows(2).map(|r| erased(r[0], r[1])).sum();
    if !(blocks + 10 * lines).is_multiple_of(4) {
        lines += 1;
    }
    (blocks + 10 * lines) / 4
}

// Run backwards from the top through all supersets, not just the smallest
// repairs. Above the original stack grant arbitrary support for free. If a
// cell has no neighbour to either side or above, it needs a neighbour below
// or a deleted row touching it: each original tetromino was connected.
fn free_fill_bound(rows: &Rows, allowed: &Rows) -> u32 {
    let mut states = HashMap::from([((1023u16, 0u16), 0u32)]);
    for y in (0..HEIGHT - 1).rev() {
        let mut next = HashMap::new();
        for lower in 1u16..=1023 {
            if lower & rows[y] != rows[y] || lower & !allowed[y] != 0 {
                continue;
            }
            for (&(upper, orphan), &cost) in &states {
                let mut relax = |pending: u16, lines: u32| {
                    let price = cost + lower.count_ones() + lines * 10;
                    let entry = next.entry((lower, pending)).or_insert(price);
                    *entry = price.min(*entry);
                };
                if lower & upper != 0 && orphan & !lower == 0 {
                    relax(lower & !(lower << 1 | lower >> 1 | upper), 0u32);
                }
                relax(0, erased(lower, upper).max(1));
            }
        }
        states = next;
    }
    states
        .into_iter()
        .map(|((_, orphan), cost)| (cost + if orphan == 0 { 0 } else { 10 }).div_ceil(4))
        .min()
        .unwrap()
}

pub(super) fn run() {
    let board = Board {
        cols: Z_COLUMNS,
        ..Board::default()
    };
    let rows: Rows = std::array::from_fn(|y| {
        Z_COLUMNS
            .iter()
            .enumerate()
            .fold(0, |m, (x, c)| m | (((c >> y) & 1) as u16) << x)
    });
    // Locking a connected piece on support cannot skip a row. Clearing
    // deletes whole rows and preserves the order of all remaining ones.
    let gaps: Vec<_> = (0..HEIGHT - 1).filter(|&i| rows[i] == 0).collect();
    println!("unreachable original: empty rows below the top: {gaps:?}");
    let mut allowed = [1023u16; HEIGHT];
    let mut pose = Piece::Z.spawn();
    for k in std::iter::once(None).chain(ROUTE.iter().copied().map(Some)) {
        if let Some(key) = k {
            pose = step(&board, pose, key).unwrap();
        }
        for (x, y) in pose.cells() {
            allowed[y as usize] &= !(1 << x);
        }
    }
    assert_eq!(cells(pose), GOAL);
    assert_eq!(bottom(&board, pose), pose);
    assert_eq!(rotations(&board), 54);
    println!(
        "arbitrary additions preserving the trace: >= {} locks",
        free_fill_bound(&rows, &allowed)
    );
    // Every original kick failure remains a failure. Protecting the four
    // successful cells at every step therefore preserves the exact trace.
    let mut roots = vec![rows];
    for &y in &gaps {
        let mut next = vec![];
        for original in roots {
            for x in 0..10 {
                if allowed[y] >> x & 1 != 0 {
                    let mut a = original;
                    a[y] = 1 << x;
                    next.push(a);
                }
            }
        }
        roots = next;
    }
    // Five empty rows, but 4*locks - 10*clears must be even. Add one more
    // cell, ordering the two cells in a repaired row to avoid duplicates.
    assert_eq!(gaps.len(), 5);
    let mut candidates = vec![];
    let mut minimum = u32::MAX;
    for root in roots {
        for y in 0..HEIGHT {
            for x in 0..10 {
                let bit = 1 << x;
                if allowed[y] & bit == 0 || root[y] & bit != 0 || rows[y] == 0 && bit < root[y] {
                    continue;
                }
                let mut a = root;
                a[y] |= bit;
                let h = HEIGHT - usize::from(a[HEIGHT - 1] == 0);
                minimum = minimum.min(bound(&a[..h]));
                candidates.push(a);
            }
        }
    }
    let (intact, excluded) = std::thread::scope(|scope| {
        let workers = std::thread::available_parallelism().unwrap().get();
        let tasks: Vec<_> = candidates
            .chunks(candidates.len().div_ceil(workers))
            .map(|chunk| {
                scope.spawn(move || {
                    let mut intact = 0;
                    let mut excluded = 0;
                    for &a in chunk {
                        let mut b = Board::default();
                        for (y, row) in a.iter().enumerate() {
                            for x in 0..10 {
                                b.cols[x] |= u64::from(row >> x & 1) << y;
                            }
                        }
                        if rotations(&b) == 54 {
                            intact += 1;
                            if let Some(keep) = lock_bits::filter(&b, Piece::Z.spawn(), FORCE)
                                && !keep(&pose)
                            {
                                excluded += 1;
                            }
                        }
                    }
                    (intact, excluded)
                })
            })
            .collect();
        tasks
            .into_iter()
            .map(|h| h.join().unwrap())
            .reduce(|(a, b), (c, d)| (a + c, b + d))
            .unwrap()
    });
    println!(
        "{} six-cell repairs, >= {minimum} locks, {intact} still require 54 rotations; {excluded} of these excluded",
        candidates.len()
    );
}
