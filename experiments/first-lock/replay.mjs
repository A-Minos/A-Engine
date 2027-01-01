// The external probe loads a frozen, hash-checked local motion core. Only
// the starting snapshot and real input edges go into the client.
import { strict as assert } from 'node:assert';
import { createInterface } from 'node:readline';
import { pathToFileURL } from 'node:url';

const { make, Flags, settings, hash, advance } = await import(pathToFileURL(process.argv[2]));
assert.equal(hash, 'bdd0afff6613ae17e097ae75119d941b410b67612ae671b2e038125a87850ecc');
const names = {
  move_left: 'moveLeft', move_right: 'moveRight', soft_drop: 'softDrop',
  rotate_cw: 'rotateCW', rotate_ccw: 'rotateCCW', rotate180: 'rotate180',
  hold: 'hold', hard_drop: 'hardDrop',
};
const origin = piece => piece === 'I' ? 37 : 38;

async function replay(s, replacement, result) {
  const {board, active, hold, hold_used, queue, last_was_clear, unknown_garbage_rows} = s.game.observable;
  // This verifies first-lock collision on the engine's conservative
  // projection; the actual holes of unrevealed rows are not known.
  const terrain = board.map(col => Number(BigInt(col) | BigInt(unknown_garbage_rows)));
  const { may_20g, ...handling } = s.handling;
  const game = await make(terrain, active.piece, active, {
    g: s.gravity, gincrease: .0035, gmargin: 7200, spinbonuses: 'all-mini+',
    allow180: true, clutch: true, nolockout: true,
    handling: { ...settings.handling, ...handling, may20g: may_20g },
  });
  const state = game.state;
  state.hold = hold?.toLowerCase() ?? null;
  state.holdlocked = hold_used;
  state.lastwasclear = last_was_clear;
  for (const [i, k] of queue.slice(1).entries()) state.bag[i] = k.toLowerCase();
  if (!hold && queue.length === 1 && replacement) state.bag[0] = replacement.toLowerCase();
  state.totalRotations = s.total_rotations;
  state.inputSoftdrop = s.soft_drop_held;
  state.lastshift = s.last_horizontal === 'move_right' ? 1 : -1;
  Object.assign(state.lShift, s.left);
  Object.assign(state.rShift, s.right);
  let flags = s.hit_wall ? Flags.STATE_WALL : 0;
  if (s.grounded) flags |= Flags.STATE_FLOOR;
  if (s.spin !== 'none') flags |= Flags.ROTATION_SPIN;
  if (s.spin === 'mini') flags |= Flags.ROTATION_MINI;
  Object.assign(state.falling, {
    y: s.falling_y, hy: origin(active.piece) - s.lowest_y,
    locking: s.locking, lockresets: s.lock_resets, rotresets: s.rotation_resets,
    safelock: s.safe_lock_steps, flags,
  });
  const esm = game.source.self.esm;
  esm.Seek(Math.floor(s.now / 50));
  const tape = esm._replay;
  for (const {key, edge, at} of result.inputs) {
    assert.ok(Object.hasOwn(names, key), key);
    tape.Seek(Math.floor(at / 50));
    tape.PushEvent(edge === 'down' ? 'keydown' : 'keyup', {key: names[key], subframe: (at % 50) / 50});
  }
  // The tape cursor is also the client's playback horizon. Include the
  // entire lock frame even when restoring beyond the probe's initial end.
  const end = Math.floor(result.at / 50) + 1;
  tape.Seek(end);
  let first;
  // A natural lock is emitted inside Fall, before _ProcessSubframe
  // stores the new cut. At a frame end AdvanceFrame has already run.
  const fm = game.source.self.fm;
  const fall = fm.Fall;
  let segmentEnd;
  fm.Fall = function (...args) {
    segmentEnd = game.getFrame() * 50 + (args.length ? Math.round((state.subframe + args[0]) * 50) : 0);
    try { return fall.apply(this, args); }
    finally { segmentEnd = undefined; }
  };
  game.on('lock', p => {
    const piece = p.type.toUpperCase();
    const spin = p.flags & Flags.ROTATION_SPIN ? (p.flags & Flags.ROTATION_MINI ? 'mini' : 'full') : 'none';
    first ??= {
      at: segmentEnd ?? game.getFrame() * 50 + Math.round(state.subframe * 50),
      state: {piece, x: p.x - 1, y: origin(piece) - Math.ceil(p.y), rot: p.r},
      spin, used_hold: state.holdlocked,
    };
  });
  // doFrame starts by resetting the subframe to zero. Restore the cut
  // just before the first input pull, not before that reset, or DAS and
  // gravity would run twice over the already elapsed portion of the frame.
  const pull = esm.Pull;
  esm.Pull = function (...args) {
    this.Pull = pull;
    state.subframe = (s.now % 50) / 50;
    return pull.apply(this, args);
  };
  while (!first && game.getFrame() < end) advance(game, 1);
  return first;
}

let count = 0, cases = 0;
const pieces = new Set(), speeds = new Set();
for await (const line of createInterface({input: process.stdin})) {
  const {name, snapshot, replacement, locks} = JSON.parse(line);
  cases++;
  assert.ok(locks.length, name);
  for (const lock of locks) {
    const actual = await replay(snapshot, replacement, lock);
    const { inputs, ...expected } = lock;
    assert.deepEqual(actual, expected, `${name}, input count ${inputs.length}: ${JSON.stringify({expected, actual})}`);
    count++;
    pieces.add(expected.state.piece);
    speeds.add(snapshot.handling.sdf);
  }
}
assert.equal(pieces.size, 7);
assert.equal(speeds.size, 37);
console.log(`official core: ${cases} snapshots, ${count} first locks, ${speeds.size} SDF settings`);
