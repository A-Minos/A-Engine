//! S2 Tetra League damage resolution.
//!
//! Numbers from the live tetrio.js garbage attack table and TL options:
//! SINGLE 0 / DOUBLE 1 / TRIPLE 2 / QUAD 4, TSPIN_SINGLE 2 / DOUBLE 4 /
//! TRIPLE 6, TSPIN_MINI_SINGLE 0 / MINI_DOUBLE 1 / MINI_TRIPLE 2,
//! BACKTOBACK_BONUS 1, COMBO_BONUS 0.25, COMBO_MINIFIER_LOG 1.25,
//! allclear_garbage 5, allclear_b2b +1, b2bcharge_at 4,
//! b2bcharge_base 3, garbagespecialbonus +1, roundmode down,
//! garbagemargin 10800, garbageincrease 0.008 (TL preset at asset 41083).
use serde::{Deserialize, Serialize};

use crate::time::Time;

/// Spin classification of a locked piece (All-Mini+ rules).
#[derive(
    Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default, Serialize, Deserialize,
)]
#[serde(rename_all = "snake_case")]
pub enum Spin {
    #[default]
    None,
    Mini,
    Full,
}

/// What happened at lock time, as seen by the damage system.
#[derive(Clone, Copy, Debug)]
pub struct LockClear {
    pub lines: u32,
    pub spin: Spin,
    pub all_clear: bool,
    pub cleared_garbage: bool,
}

/// Persistent per-player damage state.
///
/// `b2b` and `combo` hold the *displayed* values; -1 means inactive.
/// Surge is armed once `b2b >= 4`; TL adds a three-line charge base.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Meta {
    pub b2b: i32,
    pub combo: i32,
    garbage_multiplier: f64,
    multiplier_logic_frame: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetaSnapshotV1 {
    pub b2b: i32,
    pub combo: i32,
    pub garbage_multiplier: f64,
    pub multiplier_logic_frame: u64,
}

const B2B_CHARGE_AT: i32 = 4;
const B2B_CHARGE_BASE: i32 = 3;

impl Default for Meta {
    fn default() -> Self {
        Self {
            b2b: -1,
            combo: -1,
            garbage_multiplier: 1.0,
            multiplier_logic_frame: 0,
        }
    }
}

impl Meta {
    pub fn snapshot_v1(self) -> MetaSnapshotV1 {
        MetaSnapshotV1 {
            b2b: self.b2b,
            combo: self.combo,
            garbage_multiplier: self.garbage_multiplier,
            multiplier_logic_frame: self.multiplier_logic_frame,
        }
    }

    pub(crate) fn from_snapshot_v1(snapshot: MetaSnapshotV1) -> Option<Self> {
        (snapshot.garbage_multiplier.is_finite() && snapshot.garbage_multiplier >= 1.0).then_some(
            Self {
                b2b: snapshot.b2b,
                combo: snapshot.combo,
                garbage_multiplier: snapshot.garbage_multiplier,
                multiplier_logic_frame: snapshot.multiplier_logic_frame,
            },
        )
    }

    fn garbage_multiplier_at(&mut self, now: Time) -> f64 {
        const MARGIN: u64 = 10_800;
        const INCREASE_PER_FRAME: f64 = 0.008 / 60.0;

        // The multiplier is updated by the 60 Hz rules loop. Subframe and
        // controller ticks therefore observe the last completed logic frame.
        let frame = now.logic_frame_floor();
        let first_increment = self.multiplier_logic_frame.max(MARGIN);
        let mut left = frame.saturating_sub(first_increment);
        while left != 0 {
            let before = self.garbage_multiplier;
            self.garbage_multiplier += INCREASE_PER_FRAME;
            left -= 1;
            if left == 0 || self.garbage_multiplier == before {
                break;
            }
            // A restored motion clock can be far ahead of the last lock.
            // Within a binary exponent the rounded increment has a fixed
            // stride in representable values. The first addition also
            // resolves a possible half-way tie to an even significand.
            const FRACTION: u64 = (1 << (f64::MANTISSA_DIGITS - 1)) - 1;
            let bits = self.garbage_multiplier.to_bits();
            let last = bits | FRACTION;
            if before.to_bits() | FRACTION != last {
                continue;
            }
            let stride = (self.garbage_multiplier + INCREASE_PER_FRAME).to_bits() - bits;
            if stride == 0 {
                break;
            }
            let steps = left.min((last - bits) / stride);
            self.garbage_multiplier = f64::from_bits(bits + stride * steps);
            left -= steps;
        }
        self.multiplier_logic_frame = self.multiplier_logic_frame.max(frame);
        self.garbage_multiplier
    }
}

/// Attack produced by one placement.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Outcome {
    /// Attack packets in send order. The regular clear attack is one
    /// packet; a released Surge appends three more.
    pub packets: Vec<u32>,
    /// Sum of `packets`.
    pub total: u32,
    /// Surge lines included in `total` (0 if no release).
    pub surge: u32,
}

fn base_attack(lines: u32, spin: Spin) -> u32 {
    match (spin, lines) {
        (_, 0) => 0,
        (Spin::None, 1) => 0,
        (Spin::None, 2) => 1,
        (Spin::None, 3) => 2,
        (Spin::None, _) => 4,
        (Spin::Mini, 1) => 0,
        (Spin::Mini, 2) => 1,
        (Spin::Mini, 3) => 2,
        (Spin::Mini, _) => 4, // TSPIN_MINI_QUAD
        (Spin::Full, 1) => 2,
        (Spin::Full, 2) => 4,
        (Spin::Full, 3) => 6,
        (Spin::Full, _) => 10, // TSPIN_QUAD
    }
}

/// Surge splits into three segments: the first two take `round(s/3)` and
/// the third takes the remainder.
///
/// Code-level fact from the live `tetrio.js` (`AnnounceLines`):
/// `[Math.round(s/3), Math.round(s/3), s - 2*Math.round(s/3)]`. Because
/// `round` is half-up, the third segment is SMALLER than the others when
/// `s % 3 == 2` (s=2 gives [1,1,0]), and larger when `s % 3 == 1`
/// (s=10 gives [3,3,4]). It is not a left-to-right remainder spread.
fn split3(n: u32) -> [u32; 3] {
    // Half-up rounding of n/3, matching JS `Math.round`.
    let third = (2 * n + 3) / 6;
    [third, third, n - 2 * third]
}

/// Resolve one placement at absolute `now`. Mutates `meta`, returns the
/// outgoing attack.
pub fn resolve_lock(meta: &mut Meta, c: &LockClear, now: Time) -> Outcome {
    let garbage_multiplier = meta.garbage_multiplier_at(now);
    if c.lines == 0 {
        // No clear: combo resets, B2B and Surge are untouched.
        meta.combo = -1;
        return Outcome::default();
    }

    let difficult = c.lines >= 4 || c.spin != Spin::None;
    meta.combo += 1;

    // B2B state machine runs BEFORE the attack: the asset does
    // `t.stats.btb += a` and only then reads `btb` for the bonus, so the
    // bonus keys off the post-update value.
    //
    // Representation note: our `b2b` is the DISPLAYED value (default -1)
    // while the asset's `btb` is internal with `display == btb - 1`. So
    // `btb_internal == b2b + 1`, and the asset's `btb > 1` bonus gate is
    // our `b2b > 0`, while its `btb > b2bcharge_at` surge gate is our
    // `b2b >= 4`.
    //
    // TL options from the live `tetrio.js`:
    // - `allclear_b2b: 1` with `allclear_b2b_dupes: false` — a difficult
    //   All Clear advances the chain once, not once for each condition.
    // - `allclear_charges: false` — the All Clear does not force the chain
    //   directly to the Surge threshold.
    // - An All Clear always makes the increment positive, so it can never
    //   break the chain and therefore never releases a Surge on its own lock.
    let mut surge = 0u32;
    let increment = u32::from(c.all_clear || difficult);
    if increment > 0 {
        meta.b2b += increment as i32;
    } else {
        if meta.b2b >= B2B_CHARGE_AT {
            // Asset 49595-49600:
            // `(btb_internal - b2bcharge_at + b2bcharge_base) * multiplier`.
            let banked = (meta.b2b + 1 - B2B_CHARGE_AT + B2B_CHARGE_BASE) as f64;
            surge = (banked * garbage_multiplier) as u32;
        }
        meta.b2b = -1;
    }

    // (base + B2B bonus) scaled by the combo multiplier, then floored
    // once at the end (roundmode "down"). The asset keeps everything in
    // floating point up to its single `AutoRound`.
    // TL has `allclear_b2b_sends: true`, so even a chain advanced only by
    // an All Clear may pay the normal B2B bonus.
    let pays_b2b_bonus = meta.b2b > 0;

    let mut atk = (base_attack(c.lines, c.spin) + u32::from(pays_b2b_bonus)) as f64;
    if meta.combo > 0 {
        atk *= 1.0 + 0.25 * meta.combo as f64;
    }
    if meta.combo > 1 {
        atk = atk.max((1.0 + 1.25 * meta.combo as f64).ln());
    }
    // The asset has one AutoRound after combo and garbage multipliers
    // (`tetrio.pretty.js:30103`); flooring earlier changes the result.
    atk *= garbage_multiplier;
    let mut clear_attack = atk as u32;
    // `garbagespecialbonus` is added AFTER the floor: integer arithmetic,
    // never truncated.
    if c.cleared_garbage && difficult {
        clear_attack += 1;
    }

    // Packet order matters: cancellation is FIFO, so the order decides
    // how much survives to the opponent, not just the total.
    //
    // Asset order within one lock: the Surge segments each call
    // `FightLines` inside the release block (~line 29910), the regular
    // clear attack calls it later at ~30129, and the All Clear's lines
    // last of all in `AnnounceClear` (`ClearLines` runs `AnnounceLines`
    // then `AnnounceClear`).
    let mut packets = Vec::new();
    if surge > 0 {
        packets.extend(split3(surge).into_iter().filter(|&p| p > 0));
    }
    if clear_attack > 0 {
        packets.push(clear_attack);
    }
    // AC is a distinct packet with its own AutoRound
    // (`tetrio.pretty.js:30143`), not part of the clear attack's floor.
    let all_clear_attack = if c.all_clear {
        (5.0 * garbage_multiplier) as u32
    } else {
        0
    };
    if all_clear_attack > 0 {
        packets.push(all_clear_attack);
    }

    Outcome {
        total: clear_attack + surge + all_clear_attack,
        packets,
        surge,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clear(lines: u32, spin: Spin) -> LockClear {
        LockClear {
            lines,
            spin,
            all_clear: false,
            cleared_garbage: false,
        }
    }

    #[test]
    fn quad_chain_gets_b2b_bonus() {
        let mut m = Meta::default();
        let first = resolve_lock(&mut m, &clear(4, Spin::None), Time::from_logic_frame(0));
        assert_eq!(first.total, 4); // first quad: no bonus
        assert_eq!(m.b2b, 0);
        m.combo = -1; // isolate from combo multiplier
        let second = resolve_lock(&mut m, &clear(4, Spin::None), Time::from_logic_frame(0));
        assert_eq!(second.total, 5); // 4 + 1 B2B
        assert_eq!(m.b2b, 1);
    }

    #[test]
    fn s2_charge_base_adds_three_lines_to_surge() {
        let mut meta = Meta {
            b2b: 6,
            combo: -1,
            ..Meta::default()
        };

        let broken = resolve_lock(
            &mut meta,
            &clear(1, Spin::None),
            Time::from_logic_frame(969),
        );
        assert_eq!(broken.surge, 6);
        assert_eq!(broken.packets, vec![2, 2, 2]);
    }

    #[test]
    fn surge_releases_on_break_split_three() {
        let mut m = Meta::default();
        for _ in 0..6 {
            resolve_lock(&mut m, &clear(4, Spin::None), Time::from_logic_frame(0));
            m.combo = -1; // separated clears
        }
        assert_eq!(m.b2b, 5); // 6 quads -> displayed x5, surge armed
        let brk = resolve_lock(&mut m, &clear(1, Spin::None), Time::from_logic_frame(0));
        // (internal 6 - charge_at 4 + charge_base 3) = 5.
        assert_eq!(brk.surge, 5);
        assert_eq!(brk.packets, vec![2, 2, 1]);
        assert_eq!(m.b2b, -1);
    }

    /// Pins the split shape across every remainder class, and the
    /// invariant that matters most: no banked line is ever lost.
    #[test]
    fn surge_split_shape_and_conservation() {
        // Asset: [round(s/3), round(s/3), s - 2*round(s/3)], half-up.
        assert_eq!(split3(9), [3, 3, 3], "exact multiple");
        assert_eq!(split3(10), [3, 3, 4], "s%3==1: third segment is larger");
        assert_eq!(split3(11), [4, 4, 3], "s%3==2: third segment is smaller");
        assert_eq!(split3(2), [1, 1, 0], "third segment can be empty");
        assert_eq!(split3(1), [0, 0, 1], "a single line goes to the third");
        assert_eq!(split3(5), [2, 2, 1]);
        assert_eq!(split3(4), [1, 1, 2]);
        for n in 0..40u32 {
            assert_eq!(split3(n).iter().sum::<u32>(), n, "lost lines at n={n}");
        }
    }

    #[test]
    fn no_surge_below_charge_threshold() {
        let mut m = Meta::default();
        for _ in 0..4 {
            resolve_lock(&mut m, &clear(4, Spin::None), Time::from_logic_frame(0));
            m.combo = -1;
        }
        assert_eq!(m.b2b, 3); // below charge_at
        let brk = resolve_lock(&mut m, &clear(1, Spin::None), Time::from_logic_frame(0));
        assert_eq!(brk.surge, 0);
        assert_eq!(brk.total, 0);
    }

    #[test]
    fn combo_multiplier_floors_down() {
        let mut m = Meta::default();
        // three consecutive doubles: 1, 1*(1.25)=1.25->1, 1*(1.5)=1.5->1
        assert_eq!(
            resolve_lock(&mut m, &clear(2, Spin::None), Time::ZERO).total,
            1
        );
        assert_eq!(
            resolve_lock(&mut m, &clear(2, Spin::None), Time::ZERO).total,
            1
        );
        assert_eq!(
            resolve_lock(&mut m, &clear(2, Spin::None), Time::ZERO).total,
            1
        );
        // combo continues: singles ride the log floor from 2-combo up
        let s = resolve_lock(&mut m, &clear(1, Spin::None), Time::from_logic_frame(0));
        assert_eq!(s.total, 1); // ln(1+1.25*3)=1.558 -> 1
    }

    #[test]
    fn tspin_values() {
        let mut m = Meta::default();
        assert_eq!(
            resolve_lock(&mut m, &clear(2, Spin::Full), Time::ZERO).total,
            4
        );
        m = Meta::default();
        assert_eq!(
            resolve_lock(&mut m, &clear(1, Spin::Mini), Time::ZERO).total,
            0
        );
        // mini keeps B2B alive
        assert_eq!(m.b2b, 0);
    }

    #[test]
    fn all_clear_flat_and_b2b() {
        let mut m = Meta::default();
        let c = LockClear {
            lines: 2,
            spin: Spin::None,
            all_clear: true,
            cleared_garbage: false,
        };
        let out = resolve_lock(&mut m, &c, Time::from_logic_frame(0));
        assert_eq!(out.total, 6); // double 1 + AC 5
        assert_eq!(m.b2b, 0); // AC grants B2B even off a double
    }

    #[test]
    fn zero_line_placement_keeps_b2b_resets_combo() {
        let mut m = Meta {
            b2b: 6,
            combo: 3,
            ..Meta::default()
        };
        let out = resolve_lock(&mut m, &clear(0, Spin::None), Time::from_logic_frame(0));
        assert_eq!(out.total, 0);
        assert_eq!(m.b2b, 6);
        assert_eq!(m.combo, -1);
    }

    /// TL runs `allclear_b2b: 1` with `allclear_b2b_dupes: false`, so a
    /// difficult All Clear advances B2B only once.
    #[test]
    fn perfect_clear_quad_deduplicates_b2b_increment() {
        let mut m = Meta {
            b2b: 4,
            combo: -1,
            ..Meta::default()
        };
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 4,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        assert_eq!(m.b2b, 5, "PC Quad advances the chain exactly once");
        assert_eq!(out.packets, vec![5, 5], "AC lines are their own packet");
        assert_eq!(out.total, 10);
    }

    /// A PC never breaks the chain, so a PC Double — not a difficult
    /// clear by itself — must neither reset B2B nor release a Surge. TL's
    /// `allclear_b2b_sends: true` lets the extended chain pay its bonus.
    #[test]
    fn perfect_clear_double_extends_chain_and_pays_bonus() {
        let mut m = Meta {
            b2b: 4,
            combo: -1,
            ..Meta::default()
        };
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 2,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        assert_eq!(m.b2b, 5, "a PC must extend the chain, not reset it");
        assert_eq!(out.surge, 0, "a PC may never fire a Surge");
        assert_eq!(out.packets, vec![2, 5]);
        assert_eq!(out.total, 7);
    }

    /// `b2b: 0` is NOT a cold start — `Meta::default()` uses -1, so 0
    /// means one eligible clear already happened. An AC advances it to a
    /// bonus-paying chain.
    #[test]
    fn perfect_clear_double_on_second_eligible_clear_pays_bonus() {
        let mut m = Meta {
            b2b: 0,
            combo: -1,
            ..Meta::default()
        };
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 2,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        assert_eq!(m.b2b, 1);
        assert_eq!(out.total, 7);
    }

    /// A true cold start is `Meta::default()`, i.e. b2b == -1. The PC
    /// lifts it to 0, which is a chain but not yet a BONUS-paying one,
    /// so the attack is base 1 + PC 5 with no B2B bonus.
    #[test]
    fn perfect_clear_double_from_a_cold_start_pays_no_bonus() {
        let mut m = Meta::default();
        assert_eq!(m.b2b, -1, "default really is the cold start");
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 2,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        assert_eq!(m.b2b, 0, "the PC starts the chain");
        assert_eq!(out.total, 6, "base 1 + PC 5, no bonus");
    }

    /// With duplicate AC increments disabled, a fresh PC Quad advances
    /// displayed B2B from -1 to 0 and does not yet pay the bonus.
    #[test]
    fn perfect_clear_quad_from_fresh_board_starts_chain() {
        let mut m = Meta::default();
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 4,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        assert_eq!(m.b2b, 0);
        assert_eq!(out.packets, vec![4, 5]);
        assert_eq!(out.total, 9);
    }

    /// Packet ORDER, not just the total, is part of the contract:
    /// cancellation is FIFO, so whichever packet is queued first is the
    /// one partial pending eats into. The asset releases Surge segments
    /// inside the break block (~29910) before the clear attack's own
    /// `FightLines` (~30129), and the All Clear's lines last of all.
    #[test]
    fn surge_segments_are_queued_before_the_clear_attack() {
        let mut m = Meta {
            b2b: 4,
            combo: -1,
            ..Meta::default()
        };
        // Break with a triple: surge = (internal 5 - at 4 + base 3) = 4
        // -> [1,1,2], while the triple itself sends 2.
        let brk = resolve_lock(&mut m, &clear(3, Spin::None), Time::from_logic_frame(0));
        assert_eq!(brk.surge, 4);
        assert_eq!(
            brk.packets,
            vec![1, 1, 2, 2],
            "the surge segments are queued ahead of the clear attack"
        );
    }

    /// With an All Clear in the mix the AC packet must come last.
    #[test]
    fn all_clear_packet_is_queued_last() {
        let mut m = Meta {
            b2b: 4,
            combo: -1,
            ..Meta::default()
        };
        let out = resolve_lock(
            &mut m,
            &LockClear {
                lines: 4,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(0),
        );
        // A PC never releases Surge, so: clear attack, then AC lines.
        assert_eq!(out.surge, 0);
        assert_eq!(out.packets, vec![5, 5]);
        assert_eq!(
            *out.packets.last().unwrap(),
            5,
            "the AC packet is queued last"
        );
    }

    /// `allclear_charges: false` only disables the forced top-up to the
    /// charge threshold — an All Clear still accumulates B2B toward a
    /// future Surge like any other increment.
    #[test]
    fn all_clear_still_accumulates_toward_a_future_surge() {
        let mut m = Meta::default();
        let pc_double = LockClear {
            lines: 2,
            spin: Spin::None,
            all_clear: true,
            cleared_garbage: false,
        };
        // Four PC Doubles: each adds 1, so displayed b2b reaches 3.
        for _ in 0..4 {
            resolve_lock(&mut m, &pc_double, Time::from_logic_frame(0));
            m.combo = -1;
        }
        assert_eq!(m.b2b, 3, "AC increments accumulate");
        // One more reaches the charge threshold.
        resolve_lock(&mut m, &pc_double, Time::from_logic_frame(0));
        m.combo = -1;
        assert_eq!(m.b2b, 4);
        // Breaking now releases a Surge built purely from All Clears.
        let brk = resolve_lock(&mut m, &clear(1, Spin::None), Time::from_logic_frame(0));
        assert_eq!(brk.surge, 4, "AC-built chain includes the TL charge base");
    }
    /// The live loop only starts updating once the absolute frame exceeds
    /// 10800 (`tetrio.pretty.js:30199`), so every lock through the margin
    /// observes the preset multiplier 1.
    #[test]
    fn garbage_multiplier_stays_one_through_the_margin() {
        for frame in [0, 10_799, 10_800] {
            let out = resolve_lock(
                &mut Meta::default(),
                &clear(4, Spin::None),
                Time::from_logic_frame(frame),
            );
            assert_eq!(out.total, 4, "quad changed at frame {frame}");
        }
    }

    /// At lock frame 18301 the asset has completed 7501 post-margin
    /// increments of `0.008 / 60`, putting the multiplier just above 2.
    /// A Quad therefore floors to 8 at its AutoRound (`30103`).
    #[test]
    fn regular_attack_grows_after_the_margin() {
        let out = resolve_lock(
            &mut Meta::default(),
            &clear(4, Spin::None),
            Time::from_logic_frame(18_301),
        );
        assert_eq!(out.total, 8);
        assert_eq!(out.packets, vec![8]);
    }

    /// Surge is multiplied before its own floor (`tetrio.pretty.js:29911`)
    /// and remains ahead of the regular clear packet.
    #[test]
    fn surge_grows_after_the_margin_without_reordering_packets() {
        let mut meta = Meta {
            b2b: 5,
            combo: -1,
            ..Meta::default()
        };
        let out = resolve_lock(
            &mut meta,
            &clear(3, Spin::None),
            Time::from_logic_frame(18_301),
        );
        assert_eq!(out.surge, 10, "raw Surge 5 multiplied just above 2");
        assert_eq!(out.packets, vec![3, 3, 4, 4]);
        assert_eq!(out.total, 14);
    }

    /// The AC is a separately rounded packet (`tetrio.pretty.js:30143`);
    /// it must not be folded into the regular attack before rounding.
    #[test]
    fn all_clear_packet_grows_after_the_margin() {
        let out = resolve_lock(
            &mut Meta::default(),
            &LockClear {
                lines: 2,
                spin: Spin::None,
                all_clear: true,
                cleared_garbage: false,
            },
            Time::from_logic_frame(18_301),
        );
        assert_eq!(out.packets, vec![2, 10]);
        assert_eq!(out.total, 12);
    }

    /// Repeated binary64 addition is observably different from ideal real
    /// arithmetic: at lock frame 18300 exactly 7500 updates have run, and
    /// the stored value is just below 2. The floor is 7, not 8, pinning
    /// both the update order and accumulation semantics.
    #[test]
    fn multiplier_preserves_per_frame_binary64_accumulation() {
        let mut meta = Meta::default();
        let out = resolve_lock(
            &mut meta,
            &clear(4, Spin::None),
            Time::from_logic_frame(18_300),
        );
        assert_eq!(out.total, 7);

        // Resume immediately before the first exponent change and cross
        // several more boundaries in the interval between two locks.
        let frame = 145_901;
        let expected = (10_800..frame).fold(1.0_f64, |m, _| m + 0.008 / 60.0);
        resolve_lock(
            &mut meta,
            &clear(0, Spin::None),
            Time::from_logic_frame(frame),
        );
        assert_eq!(
            meta.snapshot_v1().garbage_multiplier.to_bits(),
            expected.to_bits()
        );
    }
}
