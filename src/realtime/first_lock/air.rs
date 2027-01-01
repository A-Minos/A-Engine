//! Bound open-air travel at a restored height or during safe lock.
//! A wall kick from an integral height can lower the origin by one
//! even at zero gravity. Count further downward kicks separately.
use super::{
    FirstLockTable, Flights, InputKey, OpenBranch, PieceState, RealtimeGame, Time, height_origin,
    ingress, output_key, reach_flight, tap,
};
use crate::{Duration, movegen::OpenLandings, movegen::timed::ROUNDING};

impl RealtimeGame {
    fn air_floor(&self, pose: PieceState, hold: bool, beats: u64) -> Option<i8> {
        let mut end = self.clock();
        end.advance(beats.try_into().ok()?);
        if self.handling.instant(end.gravity, true) || self.timing.sdf == 41 && beats != 0 {
            return None;
        }
        let fall = self.fall_state().branch(hold, pose);
        let mut phase = fall.raw_y - (height_origin(pose.piece) - f64::from(pose.y) - 1.);
        let mut rate = (end.gravity / 10.).max(0.05) * f64::from(self.handling.sdf) + 1.65;
        if fall.total <= 30 {
            // A kick resets progress to .1. Only the initial height can
            // be integral; every positive step nudges integers forward.
            phase = phase.max(if fall.raw_y.fract() == 0. { 1.1 } else { 0.1 });
            // Repeated resets without motion cannot accumulate. To reset
            // after a wait the lifetime counter must still be <= 30, so
            // only a local excess above 31 can earn more than 1.55
            // rows of boost and still gain .1 from that next kick.
            if fall.turns > fall.total + 31 {
                rate += 0.1;
            }
        }
        // A restored first step and a final fractional step can each
        // introduce rounding and an integer nudge in the same segment.
        Some(pose.y - (phase + (rate + 2. * ROUNDING) * beats as f64) as i8)
    }

    pub(super) fn wait_in_air(
        &self,
        top: i8,
        swap: Option<PieceState>,
        deadline: Time,
    ) -> Option<()> {
        let active = self.game.active();
        let safe = u64::from(self.safe_lock_steps);
        let budget = (deadline - self.now).ticks() / 5;
        let before = budget.min(safe - 1);
        if before != 0 {
            if self.air_floor(active, false, before)? <= top {
                return None;
            }
            if let Some(pose) = swap
                && self.air_floor(pose, true, before)? <= top
            {
                return None;
            }
        }
        if budget >= safe {
            // At unlock only the idle prefix has to stay clear. Drop
            // the held keys now, then align or swap at that cut.
            let mut end = self.clock();
            end.advance(self.safe_lock_steps.into());
            let idle =
                end.gravity / 10. + 0.05 * f64::from(self.rotation_resets.saturating_sub(30));
            if end.gravity >= 20.
                || 1. + (idle + 2. * ROUNDING) * safe as f64 >= f64::from(active.y - top)
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn air_entries(
        &self,
        branch: &OpenBranch,
        extra: OpenLandings,
        out: &mut FirstLockTable,
        deadline: Time,
    ) -> Option<()> {
        let budget = (deadline - self.now).ticks() / 5;
        let pose = branch.spawn;
        let down = branch.map().down_kicks(pose);
        let mut flights = Flights::new();
        let releases = self.releases();
        let held = branch.hold || self.game.hold_used();
        'next: for (state, spin) in extra.extras {
            let target = branch.entry_ceiling(state, spin);
            let mut beat = 0;
            let mut kicked = 0;
            let low = loop {
                if beat > budget {
                    continue 'next;
                }
                let low = self
                    .air_floor(pose, branch.hold, beat)?
                    .saturating_sub(kicked);
                // Between waits, kicks must span every crossed row. A
                // path that started above the floor can gain at most the
                // distance from the highest downward test to this limit.
                let mut bottom = low;
                while bottom > target && down.covers(bottom, bottom - 1) {
                    bottom -= 1;
                }
                if bottom <= target {
                    break low;
                }
                kicked += (down.highest() - bottom).max(0);
                beat += 1;
            };
            if beat == 0 || beat < u64::from(self.safe_lock_steps) {
                return None;
            }
            let at = self.now + Duration::from_subframes(beat);
            let start = out.inputs.len();
            let mut exits = ingress::Exits::new(branch, state, spin);
            let access = exits.find(Some(low), |entry| {
                reach_flight(&mut flights, entry, at, &mut out.inputs, |inputs, i| {
                    branch.align(inputs, &releases, self.now, pose.piece.spawn().x, entry);
                    self.fly(branch, entry, at, self.now, inputs, i)
                })
            });
            let ingress::Access::Via(path) = access else {
                // The previous cut was above the goal's entire ray.
                // A final tap is therefore necessary, and even its full
                // reverse closure may lie below every possible arrival.
                if beat == budget && exits.below(low) {
                    continue;
                }
                return None;
            };
            exits.emit(path, &mut out.inputs, at);
            out.inputs.extend_from_slice(&tap(at, InputKey::HardDrop));
            // Recheck the actual first probe and every cut: a regular
            // column's clearance is not valid at a restored boundary.
            let key = output_key(&state, spin);
            let verified = self.verify_path(key, held, &out.inputs[start..], None, &[])?;
            out.rows
                .push(verified.lock.map_inputs(|_| start..out.inputs.len()));
        }
        Some(())
    }
}
