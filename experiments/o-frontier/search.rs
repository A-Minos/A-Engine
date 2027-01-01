//! rustc --edition=2024 -O experiments/o-frontier/search.rs -o target/o-search
//! Rows are 10-bit occupancy masks, bottom first. An O is indexed by its left cell.
use std::collections::HashMap;

const BEAT: u16 = 1660;
const INF: u16 = 60000;
// Fixed synthetic entrance and exit, with independent choices for rows 4..=20.
const BOTTOM: [u16; 4] = [968, 8, 526, 968];
const OPTIONS: [u16; 6] = [64, 65, 72, 76, 79, 120];

// Score = 1660 * elapsed beats + 1000 - phase (phase in 1..=1000).
// A vertical crossing need not be an input instant. Only round when we stop
// to issue inputs. Keep the cheapest unbroken descent AND slam for each lane.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Frontier {
    row: u16,
    open: u16,
    vertical: [u16; 9],
    slam: [u16; 9],
}

fn lanes(occupied: u16) -> u16 {
    !(occupied | (occupied >> 1)) & 511
}

impl Frontier {
    fn birth(row: u16, above: u16) -> Self {
        let mut vertical = [INF; 9];
        vertical[4] = 0;
        Self {
            row,
            open: lanes(row | above),
            vertical,
            slam: [INF; 9],
        }
    }

    fn descend(&self, below: u16) -> (Self, [u16; 9]) {
        let next = lanes(self.row | below);
        let mut arrival = [INF; 9];
        let mut x = 0;
        while x < 9 {
            if self.open >> x & 1 == 0 {
                x += 1;
                continue;
            }
            let start = x;
            let mut best = INF;
            while x < 9 && self.open >> x & 1 == 1 {
                let raw = self.vertical[x];
                best = best.min(if raw % BEAT >= 1000 {
                    raw / BEAT * BEAT + BEAT
                } else {
                    raw
                });
                if next >> x & 1 == 0 {
                    best = best.min(self.slam[x]);
                }
                x += 1;
            }
            arrival[start..x].fill(best);
        }
        let mut out = Self {
            row: below,
            open: next,
            vertical: [INF; 9],
            slam: [INF; 9],
        };
        for (x, &score) in arrival.iter().enumerate() {
            if next >> x & 1 == 1 && score < INF {
                out.vertical[x] = self.vertical[x].min(score) + 1000;
                out.slam[x] = self.slam[x].min(score / BEAT * BEAT);
            }
        }
        (out, arrival)
    }
}

fn main() {
    // For each suffix, identical frontiers have identical transitions. Keep
    // their multiplicity to count all 6^17 boards, including blocked paths.
    let mut states = HashMap::from([(Frontier::birth(448, 0), 1u64)]);
    let mut histogram = [0u64; 22];
    let mut unreachable = 0;
    let mut peak = 0;
    for y in (1..=22).rev() {
        let mut next = HashMap::new();
        let rows: &[u16] = match y - 1 {
            21 => &[24],
            4..=20 => &OPTIONS,
            i => &BOTTOM[i..=i],
        };
        for (state, count) in states {
            for &below in rows {
                let (child, scores) = state.descend(below);
                if y > 1 {
                    *next.entry(child).or_default() += count;
                } else if scores[7] == INF {
                    unreachable += count;
                } else {
                    histogram[(scores[7] / BEAT) as usize] += count;
                }
            }
        }
        states = next;
        peak = peak.max(states.len());
    }
    assert_eq!(histogram.iter().sum::<u64>() + unreachable, 6u64.pow(17));
    println!(
        "synthetic (4,22) -> (7,1): peak={peak}, unreachable={unreachable}, beats={histogram:?}"
    );

    // Independently sweep the position reached from empty in witness.mjs.
    let cols: [u32; 10] = [
        1964574, 2883571, 66978496, 248531455, 517996409, 0, 0, 2143022592, 3238002623, 1638391,
    ];
    let row = |y: usize| {
        cols.iter()
            .enumerate()
            .fold(0u16, |mask, (x, col)| mask | (((col >> y) & 1) as u16) << x)
    };
    let mut state = Frontier::birth(row(29), row(30));
    for y in (1..=28).rev() {
        state = state.descend(row(y)).0;
    }
    let (_, scores) = state.descend(row(0));
    assert_eq!(scores[4] / BEAT, 17);
    println!("turn 40, O (4,29) -> (4,1): {} beats", scores[4] / BEAT);
}
