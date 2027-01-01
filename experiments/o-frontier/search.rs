//! cargo run --release --example o-frontier              # original two cases
//! cargo run --release --example o-frontier -- normal    # ordinary spawn
//! cargo run --release --example o-frontier -- all       # including Clutch
//! Rows are 10-bit occupancy masks, bottom first. An O is indexed by its left cell.
//! Both sweeps start with fresh controls, SDF infinity, May20G, no safelock,
//! gravity 0..=0.080025G, and arbitrary ordered taps on subframe boundaries.
use std::collections::HashMap;

const BEAT: u16 = 1660;
const GUARANTEED: u16 = 1650;
// Even one beat per row costs 37 * 1660 = 61420 at the highest spawn.
const INF: u16 = u16::MAX;
// Fixed synthetic entrance and exit, with independent choices for rows 4..=20.
const BOTTOM: [u16; 4] = [968, 8, 526, 968];
const OPTIONS: [u16; 6] = [64, 65, 72, 76, 79, 120];

// Score = beat * elapsed + phase deficit d, in thousandths of a row.
// Relaxed: grant a full row of initial phase and free slams. Constructive:
// birth has phase .96; maintain phase >= .90 - d/1000 at decision points.
// vertical also carries crossings between decisions. slam is a separate
// route that only becomes available at the bottom of a shaft.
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

    fn descend<const SAFE: bool>(&self, below: u16) -> (Self, [u16; 9]) {
        let beat = if SAFE { GUARANTEED } else { BEAT };
        let cap = if SAFE { 900 } else { 1000 };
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
                let grounded = next >> x & 1 == 0;
                // A grounded fractional step can be blocked. In the constructive
                // sweep enter support only by slam, sideways tap or birth.
                if raw != INF && (!SAFE || !grounded || raw == 0) {
                    best = best.min(if raw % beat >= cap {
                        raw / beat * beat + beat
                    } else {
                        raw
                    });
                }
                if grounded {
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
                let raw = self.vertical[x];
                // In one beat: one row yields max(d-650,0), two yield d+350
                // (Frontier.lean). A crossing with remainder >= cap may skip
                // this decision only if adding one row lands below cap after
                // wrapping. Otherwise commit to the rounded one-row arrival.
                let skip = !SAFE || raw % beat < cap + beat - 1000;
                out.vertical[x] = if skip { raw.min(score) } else { score } + 1000;
                // Tap back into x with soft drop held, or spend a beat holding
                // it in a singleton lane. Both preserve phase on whole steps.
                let side = (self.open << 1 | self.open >> 1) >> x & 1 != 0;
                let slam = if SAFE {
                    score + if side { 0 } else { beat }
                } else {
                    score / beat * beat
                };
                out.slam[x] = self.slam[x].min(slam);
            }
        }
        (out, arrival)
    }
}

fn main() {
    if let Some(mode) = std::env::args().nth(1) {
        let top = match mode.as_str() {
            "all" => 37,
            "normal" => 21,
            _ => panic!("expected all or normal"),
        };
        let lower = sweep::run::<false>(top);
        let upper = sweep::run::<true>(top);
        assert_eq!(lower, upper, "gap between the two global extrema");
        return;
    }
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
                let (child, scores) = state.descend::<false>(below);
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
        state = state.descend::<false>(row(y)).0;
    }
    let (_, scores) = state.descend::<false>(row(0));
    assert_eq!(scores[4] / BEAT, 17);
    println!("turn 40, O (4,29) -> (4,1): {} beats", scores[4] / BEAT);
}

mod sweep;
