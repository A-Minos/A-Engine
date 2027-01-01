//! cargo run --release --example kick-frontier
//! Can an airborne one-row descent be prepared locally? Check a reversible
//! pair of turns (possibly with sideways correction), or two turns that
//! reach the next row directly. All taps are at one timestamp, soft drop up.
//! This checks geometry, not the counters or elapsed time of a whole route.
use a_engine::{PIECES, Piece, PieceState, kicks::kick_offsets};

// Relative to the start of the descent. An incoming kick and two more kicks
// move the anchor by at most six cells per axis; shapes add offsets 0..3.
// Outside-of-board cells are just one possible assignment of solid cells.
#[derive(Clone, Copy, Default)]
struct Window {
    free: [u16; 16],
    solid: [u16; 16],
}

type Cell = (usize, u16);
fn cells(p: PieceState) -> [Cell; 4] {
    p.cells().map(|(x, y)| ((y + 6) as usize, 1u16 << (x + 6)))
}

fn offsets(piece: Piece, from: u8, to: u8) -> impl Iterator<Item = (i8, i8)> {
    std::iter::once((0, 0)).chain(kick_offsets(piece, from, to))
}

impl Window {
    fn require(&mut self, p: PieceState) {
        for (row, bit) in cells(p) {
            self.free[row] |= bit;
        }
    }

    // An undecided collision asks the caller to branch on just one cell.
    fn fits(&self, p: PieceState) -> Result<bool, Cell> {
        let mut answer = Ok(true);
        for (row, bit) in cells(p) {
            if self.solid[row] & bit != 0 {
                return Ok(false);
            }
            if self.free[row] & bit == 0 {
                answer = Err((row, bit));
            }
        }
        answer
    }

    fn turn(&self, p: PieceState, rot: u8) -> Result<Option<PieceState>, Cell> {
        for (dx, dy) in offsets(p.piece, p.rot, rot) {
            let next = PieceState {
                rot,
                ..p.offset(dx, dy)
            };
            if self.fits(next)? {
                return Ok(Some(next));
            }
        }
        Ok(None)
    }

    fn pair(&self, p: PieceState, rot: u8, allow_descent: bool) -> Result<bool, Cell> {
        let Some(q) = self.turn(p, rot)? else {
            return Ok(false);
        };
        let Some(back) = self.turn(q, p.rot)? else {
            return Ok(false);
        };
        if back.y != p.y && !(allow_descent && back.y == p.y - 1) {
            return Ok(false);
        }
        let dx = p.x - back.x;
        for i in 1..=dx.abs() {
            if !self.fits(back.offset(dx.signum() * i, 0))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn covered(&self, s: PieceState, before: Option<PieceState>) -> Result<bool, Cell> {
        // Only the first legal kick can be an incoming edge. A shift or a
        // gravity step is guaranteed by the required empty footprints.
        let turn_from = before.filter(|p| p.rot != s.rot);
        if let Some(p) = turn_from
            && self.turn(p, s.rot)? != Some(s)
        {
            return Ok(true);
        }
        let mut answer = Ok(false);
        // Kicks don't clear charge. A pair immediately before the incoming
        // turn also works. A preceding gravity step can reset it, so never
        // carry that argument across a fall.
        for p in std::iter::once(s).chain(turn_from) {
            for delta in [2, 1, 3] {
                match self.pair(p, (p.rot + delta) % 4, p == s) {
                    Ok(true) => return Ok(true),
                    Err(cell) if answer.is_ok() => answer = Err(cell),
                    _ => {}
                }
            }
        }
        answer
    }

    fn prove(self, s: PieceState, before: Option<PieceState>, nodes: &mut usize) -> bool {
        *nodes += 1;
        match self.covered(s, before) {
            Ok(result) => result,
            Err((row, bit)) => {
                let mut blocked = self;
                blocked.solid[row] |= bit;
                let mut clear = self;
                clear.free[row] |= bit;
                blocked.prove(s, before, nodes) && clear.prove(s, before, nodes)
            }
        }
    }
}

fn main() {
    for piece in PIECES.into_iter().filter(|&p| p != Piece::O) {
        let mut nodes = 0;
        let mut blind = Vec::new();
        for rot in 0..4 {
            let s = PieceState {
                piece,
                rot,
                x: 0,
                y: 0,
            };
            let mut shaft = Window::default();
            // If the next row is supported, SDF infinity already reaches it.
            for dy in -2..=0 {
                shaft.require(s.offset(0, dy));
            }
            if rot == 0 {
                assert!(shaft.prove(s, None, &mut nodes));
            }
            let turns = (0..4).filter(|&r| r != rot).flat_map(|r| {
                offsets(piece, r, rot).map(move |(dx, dy)| PieceState {
                    rot: r,
                    ..s.offset(-dx, -dy)
                })
            });
            for p in [s.offset(-1, 0), s.offset(1, 0)].into_iter().chain(turns) {
                let mut board = shaft;
                board.require(p);
                assert!(board.prove(s, Some(p), &mut nodes), "{p:?} -> {s:?}");
            }
            // After a vertical entry the predecessor's footprint is known.
            // Two previous rows cover every longer uninterrupted descent.
            shaft.require(s.offset(0, 1));
            if !shaft.prove(s, None, &mut nodes) {
                blind.push(rot);
                shaft.require(s.offset(0, 2));
                assert!(shaft.prove(s, None, &mut nodes), "{s:?} after two rows");
            }
        }
        println!("{piece:?}: {nodes} decision nodes; exceptions after exactly one row: {blind:?}");
    }
    replay_notches();
}

// The first CW/CCW rotation uses kick #5. After one row the overhang
// blocks all six 180 tests. A single two-beat gravity segment clears it.
fn replay_notches() {
    use a_engine::realtime::{Handling, InputEvent, InputKey::*, KeyEdge, RealtimeGame};
    use a_engine::{Board, Time};

    for (piece, dx, rot, enter, reverse) in [
        (Piece::L, -1, 1, RotateCw, RotateCcw),
        (Piece::J, 1, 3, RotateCcw, RotateCw),
    ] {
        let spawn = piece.spawn();
        let entry = PieceState {
            rot,
            ..spawn.offset(dx, -2)
        };
        let mut board = Board::default();
        board.cols[1..9].fill((1 << 23) - 1);
        for pose in std::iter::once(spawn).chain((0..=3).map(|d| entry.offset(0, -d))) {
            for (x, y) in pose.cells() {
                board.cols[x as usize] &= !(1 << y);
            }
        }
        let handling = Handling {
            sdf: 41.,
            safelock: false,
            may_20g: true,
            ..Handling::default()
        };
        let mut snapshot = RealtimeGame::new(42, handling).unwrap().snapshot();
        let state = &mut snapshot.game.observable;
        state.board = board.cols;
        state.active = spawn;
        state.queue[0] = piece;
        snapshot.lowest_y = spawn.y;
        snapshot.grounded = board.collides_active(&spawn.offset(0, -1));
        let mut game = RealtimeGame::restore(snapshot).unwrap();
        let tap = |g: &mut RealtimeGame, key| {
            for edge in [KeyEdge::Down, KeyEdge::Up] {
                g.input(InputEvent {
                    at: g.now(),
                    key,
                    edge,
                })
                .unwrap();
            }
        };
        // 49 turns: phase .1 after the kick, speed 9.52G at spawn.
        for i in 0..49 {
            tap(&mut game, if i % 2 == 0 { enter } else { reverse });
            assert_eq!(game.game().active(), if i % 2 == 0 { entry } else { spawn });
        }
        let mut split = game.clone();
        split.advance_to(Time::from_frame_subframe(0, 1)).unwrap();
        let blind = entry.offset(0, -1);
        assert_eq!(split.game().active(), blind);
        for key in [RotateCw, RotateCcw, Rotate180] {
            tap(&mut split, key);
            assert_eq!(split.game().active(), blind);
        }
        let end = Time::from_frame_subframe(0, 2);
        split.advance_to(end).unwrap();
        assert_eq!(split.game().active(), blind);
        game.advance_to(end).unwrap();
        assert_eq!(game.game().active(), entry.offset(0, -2));
        tap(&mut game, Rotate180);
        assert_eq!(
            game.game().active(),
            PieceState {
                rot: (rot + 2) % 4,
                ..entry.offset(-dx, -2)
            }
        );
        println!("{piece:?}: 180 blocked after one row; succeeds after two");
    }
}
