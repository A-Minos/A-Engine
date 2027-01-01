//! An optimistic projection for the exact search. A successful replay at a
//! projected bound settles that output. Failure to compile a route says
//! nothing about reachability: the full state search owns that decision.
use super::*;
use crate::realtime::Handling;

#[derive(Clone, Copy)]
pub(super) struct Limits {
    pub(super) spin: Spin,
    pub(super) sdf: u8,
    pub(super) beats: u16,
    pub(super) extra_count: Option<usize>,
}

pub(crate) struct Envelope {
    input: Input,
    menu: MenuSearch,
    alternatives: Option<Box<route::Alternatives>>,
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
        extra_count: Option<usize>,
    ) -> Option<Self> {
        let spawn = game.branch_start(hold)?;
        // If instant shifts become available in this search, grant them
        // from the start. Fall distances still follow the actual clock.
        let beats = ((deadline - clock.now).ticks() / 5).min(PHASE_SLOTS as u64 + 1) as u16;
        let sdf = handling.sdf as u8;
        let instant = clock.first_slam(beats, handling).is_some();
        let limits = Limits {
            spin: if hold { Spin::None } else { spin },
            sdf,
            beats,
            extra_count,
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
            alternatives: None,
        })
    }

    // With the actual slam rule the zero-time layer is exact: each
    // predecessor is one legal tap, independent of lock counters.
    pub(crate) fn openings(
        &self,
        slam: bool,
        releases: &[InputEvent],
        inputs: &mut Vec<InputEvent>,
    ) -> Option<impl Iterator<Item = (Spin, PieceState, std::ops::Range<usize>)>> {
        if self.input.may20g && !slam {
            return None;
        }
        let mut keys = Vec::new();
        Some(
            self.menu
                .goals
                .iter()
                .filter(|g| g.beat == 0)
                .map(move |g| {
                    let start = inputs.len();
                    self.menu.taps(self.input.hold, g.node, &mut keys);
                    append_events(self.input.clock.now, releases, &keys, inputs);
                    (g.key.1, g.rest, start..inputs.len())
                }),
        )
    }

    pub(crate) fn goals(&self) -> impl Iterator<Item = (OutputKey, u16)> + '_ {
        self.menu.goals.iter().map(|g| (g.key, g.beat))
    }

    pub(crate) fn witness(
        &mut self,
        key: OutputKey,
        releases: &[InputEvent],
        inputs: &mut Vec<InputEvent>,
    ) -> Option<PieceState> {
        let i = self.menu.goals.binary_search_by_key(&key, |g| g.key).ok()?;
        let goal = &self.menu.goals[i];
        let keys = self.menu.route(&self.input, goal, &mut self.alternatives)?;
        append_events(self.input.clock.now, releases, &keys, inputs);
        Some(goal.rest)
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
