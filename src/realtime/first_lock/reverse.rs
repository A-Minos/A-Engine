//! Work backwards from unsettled signatures before expanding full physical
//! states. Each label is a necessary subrow height, not a proposed action.
//! The two lanes distinguish paths which can still reset a kick to .1 from
//! those that have already spent more than 30 rotations. A boosted flight
//! usually leaves only the second lane available.
use super::{
    Body, CollisionMap, HashMap, HashSet, PieceState, RealtimeGame, Spin, Target, Time, output_key,
};
use crate::movement::rotate;
use std::collections::VecDeque;

const ROW: u32 = 1_000_000;
const IMPOSSIBLE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Need {
    fresh: u32,
    immune: u32,
}

impl Need {
    const NEVER: Self = Self {
        fresh: IMPOSSIBLE,
        immune: IMPOSSIBLE,
    };
    const ANY: Self = Self {
        fresh: 0,
        immune: 0,
    };

    fn relax(&mut self, alt: Self) -> bool {
        let old = *self;
        self.fresh = self.fresh.min(alt.fresh).min(alt.immune);
        self.immune = self.immune.min(alt.immune);
        *self != old
    }

    fn before(self, via: Edge, must_reset: bool) -> Self {
        match via {
            Edge::Free | Edge::Slam => self,
            Edge::Kick if self.fresh <= 100_002 => Self { fresh: 0, ..self },
            Edge::Kick if must_reset => Self::NEVER,
            Edge::Kick => self,
            Edge::Hold | Edge::HoldSlam if self.fresh <= 960_002 => Self::ANY,
            Edge::Hold | Edge::HoldSlam => Self::NEVER,
        }
    }

    fn ascent(self, rows: u32, speed: Self) -> Self {
        let start = |need: u32, step: u32| {
            let required = need.saturating_add(rows * ROW).saturating_sub(step);
            if required > ROW { IMPOSSIBLE } else { required }
        };
        Self {
            fresh: start(self.fresh, speed.fresh),
            immune: start(self.immune, speed.immune),
        }
    }
}

#[derive(Clone, Copy)]
enum Edge {
    Free,
    Kick,
    Hold,
    Slam,
    HoldSlam,
}

type Pose = (PieceState, Spin, bool);

struct Vertex {
    pose: Pose,
    incoming: Vec<(usize, Edge)>,
    below: Vec<usize>,
    target: Target,
    highest_low: i8,
    may_recharge: bool,
}

#[derive(Default)]
pub(super) struct Graph {
    vertices: Vec<Vertex>,
    index: HashMap<Pose, usize>,
}

impl Graph {
    fn vertex(&mut self, pose: Pose) -> usize {
        *self.index.entry(pose).or_insert_with(|| {
            self.vertices.push(Vertex {
                pose,
                incoming: Vec::new(),
                below: Vec::new(),
                target: (pose.2, output_key(&pose.0, pose.1)),
                highest_low: i8::MAX,
                may_recharge: false,
            });
            self.vertices.len() - 1
        })
    }

    fn link(&mut self, from: usize, to: Pose, via: Edge) {
        let j = self.vertex(to);
        self.vertices[j].incoming.push((from, via));
    }

    // An early natural lock needs 15 resets, including *after* the last
    // step into the target. Give every pose its lowest reachable history
    // and its highest count, even if the two came from different paths.
    fn reset_ceiling(&self, g: &RealtimeGame) -> Vec<u8> {
        let mut low = vec![i16::MAX; self.vertices.len()];
        let mut resets = vec![0; self.vertices.len()];
        low[0] = i16::from(g.lowest_y);
        resets[0] = g.lock_resets.min(super::super::MAX_LOCK_RESETS);
        let mut changed = true;
        while changed {
            changed = false;
            for (i, v) in self.vertices.iter().enumerate() {
                let y = i16::from(v.pose.0.y);
                for &(src, edge) in &v.incoming {
                    if low[src] == i16::MAX {
                        continue;
                    }
                    let (bound, count) = if matches!(edge, Edge::Hold | Edge::HoldSlam)
                        || matches!(edge, Edge::Slam)
                            && i16::from(self.vertices[src].pose.0.y) > y
                            && y < low[src]
                    {
                        (y, 0)
                    } else {
                        (
                            low[src],
                            (resets[src] + 1).min(super::super::MAX_LOCK_RESETS),
                        )
                    };
                    changed |= bound < low[i] || count > resets[i];
                    low[i] = low[i].min(bound);
                    resets[i] = resets[i].max(count);
                }
                if low[i] == i16::MAX || v.below.is_empty() {
                    continue;
                }
                // A downward kick followed by a fractional fall may set
                // a new low without crossing another integer row.
                if y < low[i] {
                    low[i] = y;
                    changed = true;
                }
                for &j in &v.below {
                    let lower = i16::from(self.vertices[j].pose.0.y);
                    let count = if lower < low[i] { 0 } else { resets[i] };
                    let bound = lower.min(low[i]);
                    changed |= bound < low[j] || count > resets[j];
                    low[j] = low[j].min(bound);
                    resets[j] = resets[j].max(count);
                }
            }
        }
        resets
    }

    fn close(&self, costs: &mut [Need], instant: bool, forced_kick: &[bool]) {
        let mut queue = VecDeque::new();
        for (i, c) in costs.iter().enumerate() {
            if *c != Need::NEVER {
                queue.push_back(i);
            }
        }
        while let Some(to) = queue.pop_front() {
            for &(from, edge) in &self.vertices[to].incoming {
                if !instant && matches!(edge, Edge::Slam | Edge::HoldSlam) {
                    continue;
                }
                let need = costs[to].before(edge, forced_kick[from]);
                if costs[from].relax(need) {
                    queue.push_back(from);
                }
            }
        }
    }
}

pub(super) struct Slice<'a> {
    index: &'a HashMap<Pose, usize>,
    levels: Vec<Vec<Need>>,
    turns: Vec<Vec<u8>>,
}

impl Graph {
    pub(super) fn new(g: &RealtimeGame) -> Self {
        let board = g.game.board();
        let mandatory = g.gravity >= 20.;
        let swap = g.game.branch_start(true);
        let current = g.game.active();
        let initial_hold = g.game.hold_used();
        let map = CollisionMap::new(board, current.piece);
        let replacement = swap.map(|s| CollisionMap::new(board, s.piece));
        let mut graph = Graph::default();
        graph.vertex((current, g.spin, initial_hold));
        let mut i = 0;
        while i < graph.vertices.len() {
            let (p, spin, held) = graph.vertices[i].pose;
            let m = if held && !initial_hold {
                replacement.as_ref().unwrap()
            } else {
                &map
            };
            let rest = PieceState {
                y: m.drop_y(&p),
                ..p
            };
            graph.vertices[i].target = (held, output_key(&rest, spin));
            let mut side = |q: PieceState, m: &CollisionMap, used: bool, via: Edge| {
                if !mandatory {
                    graph.link(i, (q, Spin::None, used), via);
                }
                let via = if matches!(via, Edge::Hold) {
                    Edge::HoldSlam
                } else {
                    Edge::Slam
                };
                graph.link(
                    i,
                    (
                        PieceState {
                            y: m.drop_y(&q),
                            ..q
                        },
                        Spin::None,
                        used,
                    ),
                    via,
                );
            };
            if !held && let Some(q) = swap {
                side(q, replacement.as_ref().unwrap(), true, Edge::Hold);
            }
            for dx in [-1, 1] {
                let q = p.offset(dx, 0);
                if !m.collides(&q) {
                    side(q, m, held, Edge::Free);
                }
            }
            for d in 1..4 {
                if let Some(r) = rotate(board, p, (p.rot + d) % 4) {
                    graph.link(
                        i,
                        (r.state, r.spin, held),
                        if r.test > 1 { Edge::Kick } else { Edge::Free },
                    );
                }
            }
            for dy in 1..=p.y - rest.y {
                let j = graph.vertex((p.offset(0, -dy), Spin::None, held));
                graph.vertices[i].below.push(j);
            }
            i += 1;
        }

        graph
    }

    // A time-independent superset. Grant every partial fall, all legal
    // taps, and even future instant shifts. The sole forbidden continuation
    // is a one-row landing with unavoidable excess and no new low. That
    // landing itself is still a possible terminal.
    pub(super) fn reachable(&mut self, g: &RealtimeGame) -> HashSet<Target> {
        let mut outgoing = vec![Vec::new(); self.vertices.len()];
        for (i, v) in self.vertices.iter().enumerate() {
            for &(from, edge) in &v.incoming {
                outgoing[from].push((i, edge));
            }
        }
        let mut possible = HashSet::new();
        let mut seen = vec![Vec::<(i8, u8)>::new(); self.vertices.len()];
        let force = if g.gravity > 0.0001 { 50 } else { 51 };
        let initial = g.rotation_resets.min(g.lock_resets).min(force);
        let mut work = VecDeque::from([(0usize, g.lowest_y, initial)]);
        while let Some((i, low, turns)) = work.pop_front() {
            // A higher historical low permits at least as many future
            // resets. Fewer turns can only remove a forbidden continuation.
            if seen[i].iter().any(|&(h, n)| h >= low && n <= turns) {
                continue;
            }
            seen[i].retain(|&(h, n)| h > low || n < turns);
            seen[i].push((low, turns));
            let v = &self.vertices[i];
            possible.insert(v.target);
            let p = v.pose.0;
            for &(j, edge) in &outgoing[i] {
                let q = self.vertices[j].pose.0;
                if matches!(edge, Edge::Hold | Edge::HoldSlam)
                    || matches!(edge, Edge::Slam) && q.y < p.y && q.y < low
                {
                    work.push_front((j, q.y, 0));
                } else if p.rot != q.rot {
                    work.push_back((j, low, (turns + 1).min(force)));
                } else {
                    work.push_front((j, low, turns));
                }
            }
            if p.y < low && !v.below.is_empty() {
                work.push_front((i, p.y, 0));
            }
            for &j in &v.below {
                let q = &self.vertices[j];
                let y = q.pose.0.y;
                if y < low {
                    work.push_front((j, y, 0));
                } else if v.below.len() == 1 && turns >= force {
                    possible.insert(q.target);
                } else {
                    work.push_front((j, low, turns));
                }
            }
        }
        for (v, labels) in self.vertices.iter_mut().zip(seen) {
            if let Some(h) = labels.iter().map(|p| p.0).max() {
                v.highest_low = h;
            }
        }
        // If any path can erase the local charge without losing total
        // rotations, later kicks may be immune even at low local charge.
        let mut queue = VecDeque::new();
        for (i, v) in self.vertices.iter().enumerate() {
            if v.pose.0.y < v.highest_low && !v.below.is_empty() {
                queue.push_back(i);
            }
            for &j in &v.below {
                if self.vertices[j].pose.0.y < v.highest_low {
                    queue.push_back(j);
                }
            }
            for &(j, e) in &outgoing[i] {
                if matches!(e, Edge::Slam) && self.vertices[j].pose.0.y < v.highest_low {
                    queue.push_back(j);
                }
            }
        }
        while let Some(i) = queue.pop_front() {
            if self.vertices[i].may_recharge {
                continue;
            }
            self.vertices[i].may_recharge = true;
            queue.extend(self.vertices[i].below.iter().copied());
            queue.extend(
                outgoing[i]
                    .iter()
                    .filter_map(|&(j, e)| (!matches!(e, Edge::Hold | Edge::HoldSlam)).then_some(j)),
            );
        }
        possible
    }

    // Maximal rotation count still compatible with *some* route to a
    // requested output. A one-row gate spends the spare turns available
    // to the entire climb before it. A possible new low cancels that debt.
    fn turn_limits(
        &self,
        g: &RealtimeGame,
        goal: &[bool],
        instant: bool,
        horizon: usize,
    ) -> Vec<Vec<u8>> {
        let force = if g.gravity > 0.0001 { 50 } else { 51 };
        let mut cap = goal
            .iter()
            .map(|&hit| if hit { 63i16 } else { -1 })
            .collect::<Vec<_>>();
        let excess = g.rotation_resets.saturating_sub(g.lock_resets);
        let mut result = Vec::new();
        for left in 0..=horizon {
            if left != 0 {
                let prev = cap.clone();
                for (i, v) in self.vertices.iter().enumerate() {
                    for &j in &v.below {
                        if prev[j] < 0 {
                            continue;
                        }
                        let bound = if self.vertices[j].pose.0.y < v.highest_low || goal[j] {
                            63
                        } else if v.below.len() == 1 {
                            prev[j].min(force - 1)
                        } else {
                            prev[j]
                        };
                        cap[i] = cap[i].max(bound);
                    }
                }
                // No new descent improved any limit: later layers reuse
                // this fixed point, regardless of how long a wait is.
                if prev == cap {
                    break;
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (i, v) in self.vertices.iter().enumerate() {
                    let y = v.pose.0.y;
                    if cap[i] < 0 {
                        continue;
                    }
                    if y < v.highest_low && !v.below.is_empty() && cap[i] < 63 {
                        cap[i] = 63;
                        changed = true;
                    }
                    for &(src, edge) in &v.incoming {
                        if !instant && matches!(edge, Edge::Slam | Edge::HoldSlam) {
                            continue;
                        }
                        let p = &self.vertices[src];
                        let bound = if matches!(edge, Edge::Hold | Edge::HoldSlam)
                            || matches!(edge, Edge::Slam) && y < p.pose.0.y && y < p.highest_low
                        {
                            63
                        } else if p.pose.0.rot != v.pose.0.rot && cap[i] < 63 {
                            cap[i] - 1
                        } else {
                            cap[i]
                        };
                        if bound > cap[src] {
                            cap[src] = bound;
                            changed = true;
                        }
                    }
                }
            }
            result.push(
                cap.iter()
                    .map(|&v| (v.max(0) as u8 + excess).min(63))
                    .collect(),
            );
        }
        result
    }

    // Fewest resets on arrival by the given cut. An infinite soft drop
    // to support cannot continue once every approach is already capped
    // and this landing cannot establish a new low.
    fn reset_floor(
        &self,
        g: &RealtimeGame,
        instant: bool,
        horizon: usize,
        rows: usize,
    ) -> Vec<Vec<u8>> {
        const CAP: u8 = super::super::MAX_LOCK_RESETS;
        let mut current = vec![u8::MAX; self.vertices.len()];
        current[0] = g.lock_resets.min(CAP);
        let mut result: Vec<Vec<u8>> = Vec::new();
        for elapsed in 0..=horizon {
            if elapsed > 0 {
                let prev = result.last().unwrap();
                for (i, v) in self.vertices.iter().enumerate() {
                    let count = prev[i];
                    if count == u8::MAX {
                        continue;
                    }
                    if v.pose.0.y < v.highest_low && !v.below.is_empty() {
                        current[i] = 0;
                    }
                    for (k, &j) in v.below.iter().enumerate() {
                        if k >= rows && k + 1 != v.below.len() {
                            continue;
                        }
                        let n = if self.vertices[j].pose.0.y < v.highest_low {
                            0
                        } else {
                            count
                        };
                        current[j] = current[j].min(n);
                    }
                }
                if *prev == current {
                    break;
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (i, v) in self.vertices.iter().enumerate() {
                    for &(from, e) in &v.incoming {
                        if current[from] == u8::MAX
                            || !instant && matches!(e, Edge::Slam | Edge::HoldSlam)
                        {
                            continue;
                        }
                        let u = &self.vertices[from];
                        let y = v.pose.0.y;
                        let n = if matches!(e, Edge::Hold | Edge::HoldSlam)
                            || matches!(e, Edge::Slam) && y < u.pose.0.y && y < u.highest_low
                        {
                            0
                        } else {
                            (current[from] + 1).min(CAP)
                        };
                        if n < current[i] {
                            current[i] = n;
                            changed = true;
                        }
                    }
                }
            }
            result.push(current.clone());
        }
        result
    }

    pub(super) fn slice(&self, g: &RealtimeGame, goals: &HashSet<Target>, end: Time) -> Slice<'_> {
        let mut peak = g.gravity;
        for frame in g.now.logic_frame_floor() + 1..=end.logic_frame_floor() {
            crate::rules::finish_gravity_frame(&mut peak, frame);
        }
        let sdf = f64::from(g.handling.sdf);
        let infinite = g.timing.sdf == 41;
        let free = peak >= 20.0 || g.handling.may_20g && (infinite || peak * sdf >= 20.0);
        let mut goal = self
            .vertices
            .iter()
            .map(|v| goals.contains(&v.target))
            .collect::<Vec<_>>();
        let horizon = ((end - g.now).ticks() / 5) as usize;
        let base = if infinite {
            peak / 10.
        } else {
            (peak / 10.).max(0.05) * sdf
        };
        let upper = |turns: u8| {
            ((base + 0.05 * f64::from(turns) + 0.000003).min(40.) * f64::from(ROW)).ceil() as u32
        };
        // A restored snapshot need not have turns <= total. Grant the
        // excess even if no further acceleration has been charged.
        let excess = g
            .rotation_resets
            .saturating_sub(g.total_rotations.min(63) as u8)
            .min(33);
        let turns = self.turn_limits(g, &goal, free, horizon);
        let floors = if infinite {
            self.reset_floor(g, free, horizon, upper(33).div_ceil(ROW) as usize)
        } else {
            Vec::new()
        };
        let hard = horizon >= usize::from(g.safe_lock_steps);
        if !hard && g.locking + (horizon as f64) / 10.0 + 0.000001 < super::super::LOCK_DELAY_FRAMES
        {
            let ceiling = self.reset_ceiling(g);
            for (v, n) in goal.iter_mut().zip(ceiling) {
                *v &= n >= super::super::MAX_LOCK_RESETS;
            }
        }
        let mut terminal = vec![Need::NEVER; self.vertices.len()];
        if hard {
            for (i, &hit) in goal.iter().enumerate() {
                if hit {
                    terminal[i] = Need::ANY;
                }
            }
            self.close(&mut terminal, free, &vec![false; self.vertices.len()]);
        }
        let mut levels = vec![terminal];
        let mut forced_kick = vec![false; self.vertices.len()];
        for left in 1..=horizon {
            let mut cost = vec![Need::NEVER; self.vertices.len()];
            let caps = &turns[left.min(turns.len() - 1)];
            for (i, v) in self.vertices.iter().enumerate() {
                let cap = caps[i];
                forced_kick[i] =
                    !v.may_recharge && g.total_rotations.saturating_add(u64::from(cap)) <= 30;
                let speed = Need {
                    fresh: upper(excess.min(cap.saturating_sub(30))),
                    immune: upper(cap.saturating_sub(30)),
                };
                // An uncut flight can cross a gate without a decision at
                // an intermediate pose. Its speed is sampled at departure.
                for dt in 1..=left.min(10) {
                    let prev = &levels[left - dt];
                    let distance = Need {
                        fresh: speed.fresh * dt as u32,
                        immune: speed.immune * dt as u32,
                    };
                    cost[i].relax(prev[i].ascent(0, distance));
                    for (k, &j) in v.below.iter().enumerate() {
                        cost[i].relax(prev[j].ascent(k as u32 + 1, distance));
                    }
                    if infinite
                        && let Some(&j) = v.below.last()
                        && (self.vertices[j].pose.0.y < v.highest_low
                            || goal[j]
                            || floors[(horizon - left).min(floors.len() - 1)][i]
                                < super::super::MAX_LOCK_RESETS)
                    {
                        cost[i].relax(prev[j]);
                    }
                    if !hard {
                        let hit = v.below.last().map_or(goal[i], |&j| goal[j]);
                        if hit && (infinite || v.below.len() as u32 * ROW <= distance.immune) {
                            cost[i] = Need::ANY;
                        }
                    }
                    if cost[i] == Need::ANY {
                        break;
                    }
                }
            }
            self.close(&mut cost, free, &forced_kick);
            levels.push(cost);
        }
        Slice {
            index: &self.index,
            levels,
            turns,
        }
    }
}

impl Slice<'_> {
    pub(super) fn allows(&self, b: Body, remaining: usize) -> bool {
        let i = self.index[&(b.pose, b.spin, b.held)];
        if b.turns > self.turns[remaining.min(self.turns.len() - 1)][i] {
            return false;
        }
        let need = self.levels[remaining][i];
        let min = if b.total > 30 {
            need.immune
        } else {
            need.fresh
        };
        let y = f64::from_bits(b.y);
        min == 0 || (min != IMPOSSIBLE && (y - y.floor()) * f64::from(ROW) + 2.0 >= f64::from(min))
    }
}
