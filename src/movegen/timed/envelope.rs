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
}

pub(crate) struct Envelope {
    input: Input,
    menu: MenuSearch,
    alternatives: Option<Box<route::Alternatives>>,
}

impl Envelope {
    pub(crate) fn new(
        game: &Game,
        clock: Clock,
        fall: FallState,
        spin: Spin,
        handling: Handling,
        hold: bool,
        deadline: Time,
    ) -> Option<Self> {
        let spawn = game.branch_start(hold)?;
        // If instant shifts become available in this search, grant them
        // from the start. Fall distances still follow the actual clock.
        let beats = ((deadline - clock.now).ticks() / 5).min(PHASE_SLOTS as u64 + 1) as u16;
        let mut peak = clock;
        peak.advance(beats);
        let sdf = handling.sdf as u8;
        let instant = peak.gravity >= 20.
            || handling.may_20g && (sdf == 41 || peak.gravity * f64::from(sdf) >= 20.);
        let limits = Limits {
            spin: if hold { Spin::None } else { spin },
            sdf,
            beats,
        };
        let menu = search_layers::<false>(
            game.board(),
            spawn,
            hold,
            instant,
            Start::live(clock, fall).branch(hold),
            0,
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

    pub(crate) fn goals(&self) -> impl Iterator<Item = (OutputKey, u16)> + '_ {
        self.menu.goals.iter().map(|g| (g.key, g.beat))
    }

    pub(crate) fn witness(
        &mut self,
        key: OutputKey,
        releases: &[InputEvent],
    ) -> Option<Vec<InputEvent>> {
        let i = self.menu.goals.binary_search_by_key(&key, |g| g.key).ok()?;
        let goal = &self.menu.goals[i];
        let keys = self.menu.route(&self.input, goal, &mut self.alternatives)?;
        Some(input_events(self.input.clock.now, releases, keys))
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
