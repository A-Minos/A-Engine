//! An optimistic projection for the exact search. A successful replay at a
//! projected bound settles that output. Failure to compile a route says
//! nothing about reachability: the full state search owns that decision.
use super::*;
use crate::realtime::Handling;

#[derive(Clone, Copy)]
pub(crate) struct OpenBand {
    pub(crate) count: usize,
    pub(crate) top: i8,
}

#[derive(Clone, Copy)]
pub(super) struct Limits {
    pub(super) spin: Spin,
    pub(super) sdf: u8,
    pub(super) beats: u16,
    pub(super) open: Option<OpenBand>,
}

pub(crate) struct Envelope {
    input: Input,
    menu: MenuSearch,
    failed: Vec<bool>,
    slam_at_start: bool,
}

impl Clock {
    // A new gravity applies to taps at the frame boundary itself.
    // Accumulate each increment as the live clock does, including ties.
    pub(crate) fn first_slam(self, beats: u16, handling: Handling) -> Option<Time> {
        let mut gravity = self.gravity;
        if handling.instant(gravity, true) {
            return Some(self.now);
        }
        let end = self.now + Duration::from_subframes(beats.into());
        let first = self.now.logic_frame_floor().max(rules::GRAVITY_MARGIN) + 1;
        for frame in first..=end.logic_frame_floor() {
            rules::finish_gravity_frame(&mut gravity, frame);
            if handling.instant(gravity, true) {
                return Some(Time::from_logic_frame(frame));
            }
        }
        None
    }
}

impl Envelope {
    pub(crate) fn new(
        game: &Game,
        clock: Clock,
        (fall, spin): (FallState, Spin),
        handling: Handling,
        hold: bool,
        deadline: Time,
        open: Option<OpenBand>,
    ) -> Option<Self> {
        let spawn = game.branch_start(hold)?;
        // If instant shifts become available in this search, grant them
        // from the start. Fall distances still follow the actual clock.
        let beats = ((deadline - clock.now).ticks() / 5).min(PHASE_SLOTS as u64 + 1) as u16;
        let sdf = handling.sdf as u8;
        let first_slam = clock.first_slam(beats, handling);
        let instant = first_slam.is_some();
        let limits = Limits {
            spin: if hold { Spin::None } else { spin },
            sdf,
            beats,
            open,
        };
        let menu = search_layers::<false>(
            game.board(),
            spawn,
            hold,
            instant,
            Start::live(clock, fall).branch(hold),
            Some(limits),
        );
        let input = Input {
            board: Board {
                cols: game.board().cols,
                unknown_garbage_rows: game.board().unknown_garbage_rows,
                ..Board::default()
            },
            spawn,
            hold,
            may20g: instant,
            sdf,
            fall,
            clock,
        };
        Some(Self {
            input,
            menu,
            failed: Vec::new(),
            slam_at_start: first_slam == Some(clock.now),
        })
    }

    // With the actual slam rule the zero-time layer is exact: each
    // predecessor is one legal tap, independent of lock counters.
    pub(crate) fn openings(
        &self,
        releases: &[InputEvent],
        inputs: &mut Vec<InputEvent>,
        mut finish: impl FnMut(&mut Vec<InputEvent>, usize),
    ) -> Option<impl Iterator<Item = (Spin, PieceState, std::ops::Range<usize>)>> {
        if self.input.may20g && !self.slam_at_start {
            return None;
        }
        Some(
            self.menu
                .goals
                .iter()
                .filter(|g| g.beat == 0)
                .map(move |g| {
                    let start = inputs.len();
                    inputs.extend_from_slice(releases);
                    self.menu
                        .append_taps(self.input.hold, g.node, self.input.clock.now, inputs);
                    finish(inputs, start);
                    (g.key.1, g.rest, start..inputs.len())
                }),
        )
    }

    pub(crate) fn goals(&self) -> impl Iterator<Item = (OutputKey, u16)> + '_ {
        self.menu.goals.iter().map(|g| (g.key, g.beat))
    }

    // A verified flight certifies the rest of this cut when the same
    // shifts are available. Soft-drop slams stay optional until natural
    // gravity reaches 20G; a future slam granted early is not enough.
    pub(crate) fn through_air(
        &self,
        key: OutputKey,
        inputs: &mut Vec<InputEvent>,
        fly: impl FnOnce(PieceState, Time, &mut Vec<InputEvent>) -> bool,
    ) -> Option<(Time, PieceState)> {
        let i = self.menu.goals.binary_search_by_key(&key, |g| g.key).ok()?;
        let goal = &self.menu.goals[i];
        if self.input.may20g {
            let mut clock = self.input.clock;
            clock.advance(goal.beat);
            if !self.slam_at_start || clock.gravity >= 20. {
                return None;
            }
        }
        let mut tapped = false;
        let from = self
            .menu
            .walk_taps(self.input.hold, goal.node, |_, _| tapped = true);
        let at = self.input.clock.now + Duration::from_subframes(goal.beat.into());
        if !tapped || !fly(from, at, inputs) {
            return None;
        }
        self.menu
            .append_taps(self.input.hold, goal.node, at, inputs);
        Some((at, goal.rest))
    }

    pub(crate) fn witness(
        &mut self,
        key: OutputKey,
        releases: &[InputEvent],
        inputs: &mut Vec<InputEvent>,
    ) -> Option<(PieceState, Charges)> {
        let i = self.menu.goals.binary_search_by_key(&key, |g| g.key).ok()?;
        let goal = &self.menu.goals[i];
        // With infinite soft drop one segment already reaches support.
        // Try the chosen chain first; alternate entries and charges are
        // explored together by the physical search for unsettled goals.
        let trial = if self.input.sdf == 41 {
            route::Trial::Greedy
        } else {
            route::Trial::Search
        };
        let keys = self
            .menu
            .candidate(&self.input, goal, &mut self.failed, trial)?;
        let charges = append_events(self.input.clock.now, releases, &keys, inputs);
        Some((goal.rest, charges))
    }

    // The original entry failed at its projected cut. With another
    // beat before the two climb drops that failure no longer applies.
    pub(crate) fn climb(
        &self,
        key: OutputKey,
        beat: u64,
        releases: &[InputEvent],
        inputs: &mut Vec<InputEvent>,
    ) -> Option<Charges> {
        let i = self.menu.goals.binary_search_by_key(&key, |g| g.key).ok()?;
        let goal = &self.menu.goals[i];
        if goal.beat < 3 || beat != u64::from(goal.beat) + 1 {
            return None;
        }
        let keys = self
            .menu
            .candidate(&self.input, goal, &mut Vec::new(), route::Trial::Climb)?;
        Some(append_events(self.input.clock.now, releases, &keys, inputs))
    }
}

// Finite soft drop has a per-segment minimum. Splitting at every beat
// maximizes that contribution; a longer interval cannot exceed its sum.
pub(super) fn max_distance(gravity: f64, sdf: u8) -> f64 {
    if sdf == 41 {
        max_fall(gravity)
    } else {
        max_fall(gravity.max(0.5) * f64::from(sdf))
    }
}
