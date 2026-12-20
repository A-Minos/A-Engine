//! Exact wall-clock shared by replay, rules, control, and search.

use serde::{Deserialize, Serialize};
use std::ops::{Add, AddAssign, Sub};

/// One second is 3000 ticks: a 60 Hz logic frame is 50 ticks, a replay
/// subframe is 5 ticks, and a 1 ms controller tick is 3 ticks.
pub const TICKS_PER_SECOND: u64 = 3_000;

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Duration(u64);

impl Duration {
    pub const ZERO: Self = Self(0);
    pub const SECOND: Self = Self(TICKS_PER_SECOND);

    pub const fn from_ticks(ticks: u64) -> Self {
        Self(ticks)
    }

    pub const fn from_logic_frames(frames: u64) -> Self {
        Self(frames * 50)
    }

    pub const fn from_subframes(subframes: u64) -> Self {
        Self(subframes * 5)
    }

    pub const fn from_millis(millis: u64) -> Self {
        Self(millis * 3)
    }

    pub const fn ticks(self) -> u64 {
        self.0
    }

    pub const fn millis_floor(self) -> u64 {
        self.0 / 3
    }

    pub const fn millis_exact(self) -> Option<u64> {
        if self.0.is_multiple_of(3) {
            Some(self.0 / 3)
        } else {
            None
        }
    }

    pub const fn saturating_sub(self, other: Self) -> Self {
        Self(self.0.saturating_sub(other.0))
    }
}

impl Add for Duration {
    type Output = Self;

    fn add(self, rhs: Self) -> Self::Output {
        Self(self.0.checked_add(rhs.0).expect("duration overflow"))
    }
}

impl AddAssign for Duration {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

#[derive(
    Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Serialize, Deserialize,
)]
pub struct Time(u64);

impl Time {
    pub const ZERO: Self = Self(0);

    pub const fn from_ticks(ticks: u64) -> Self {
        Self(ticks)
    }

    pub const fn from_logic_frame(frame: u64) -> Self {
        Self(frame * 50)
    }

    pub const fn from_frame_subframe(frame: u64, subframe: u8) -> Self {
        assert!(subframe < 10, "subframe must be in 0..10");
        Self(frame * 50 + subframe as u64 * 5)
    }

    pub const fn from_millis(millis: u64) -> Self {
        Self(millis * 3)
    }

    pub const fn logic_frame_floor(self) -> u64 {
        self.0 / 50
    }

    pub const fn ticks(self) -> u64 {
        self.0
    }

    pub const fn saturating_duration_since(self, earlier: Self) -> Duration {
        Duration(self.0.saturating_sub(earlier.0))
    }
}

impl Add<Duration> for Time {
    type Output = Self;

    fn add(self, rhs: Duration) -> Self::Output {
        Self(self.0.checked_add(rhs.0).expect("time overflow"))
    }
}

impl Sub<Duration> for Time {
    type Output = Self;

    fn sub(self, rhs: Duration) -> Self::Output {
        Self(self.0.checked_sub(rhs.0).expect("time moved before zero"))
    }
}

impl Sub<Time> for Time {
    type Output = Duration;

    fn sub(self, rhs: Time) -> Self::Output {
        Duration(self.0.checked_sub(rhs.0).expect("time moved backwards"))
    }
}

/// An exact rational event rate: `units` events per `period`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rate {
    units: u64,
    period: Duration,
}

impl Rate {
    pub const fn new(units: u64, period: Duration) -> Self {
        assert!(units > 0, "rate units must be positive");
        assert!(period.0 > 0, "rate period must be positive");
        Self { units, period }
    }

    pub const fn per_second(units: u64) -> Self {
        Self::new(units, Duration::SECOND)
    }

    pub const fn units(self) -> u64 {
        self.units
    }

    pub const fn period(self) -> Duration {
        self.period
    }

    pub fn expected_by(self, elapsed: Duration) -> f64 {
        elapsed.ticks() as f64 * self.units as f64 / self.period.ticks() as f64
    }

    /// Earliest duration at which `count` whole events are due.
    pub fn time_for(self, count: u64) -> Duration {
        let numerator = u128::from(count) * u128::from(self.period.0);
        let ticks = numerator.div_ceil(u128::from(self.units));
        Duration(u64::try_from(ticks).expect("rate schedule overflow"))
    }

    /// Whole events due by `elapsed`.
    pub fn completed_by(self, elapsed: Duration) -> u64 {
        let count = u128::from(elapsed.0) * u128::from(self.units) / u128::from(self.period.0);
        u64::try_from(count).expect("rate count overflow")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wire_and_control_clocks_have_exact_common_ticks() {
        assert_eq!(Duration::from_logic_frames(1).ticks(), 50);
        assert_eq!(Duration::from_subframes(1).ticks(), 5);
        assert_eq!(Duration::from_millis(1).ticks(), 3);
        assert_eq!(Duration::from_logic_frames(20).ticks(), 1_000);
        assert_eq!(Duration::from_logic_frames(20).millis_floor(), 333);
        assert_eq!(Duration::from_logic_frames(20).millis_exact(), None);
    }

    #[test]
    fn rational_schedule_does_not_accumulate_rounding_error() {
        let rate = Rate::per_second(9);
        assert_eq!(rate.time_for(1).ticks(), 334);
        assert_eq!(rate.time_for(9), Duration::SECOND);
        assert_eq!(rate.completed_by(Duration::SECOND), 9);
    }
}
