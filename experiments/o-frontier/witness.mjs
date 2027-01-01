// bun witness.mjs <Teronya/conformance/offline_replay_runtime.ts> <v19/tetrio.js>
// Only game inputs are supplied. The frozen client generates every board and piece.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const [runtime, client] = process.argv.slice(2);
const { openOfficialMotionCore } = await import(resolve(runtime));
assert.equal(createHash('sha256').update(readFileSync(client)).digest('hex'),
  'aab6d586aaaef57f84553cbd60237604832be420fa2b27773b6e697f66b84d66');
let now;
const { Game, Replay } = openOfficialMotionCore(resolve(client), (self, sub) => {
  now = Math.round(10 * (self.esm.frame + sub));
}, () => {});

const taps = {
  L: 'moveLeft', R: 'moveRight', A: 'rotateCCW', B: 'rotateCW', C: 'rotate180',
  H: 'hold', D: 'hardDrop',
};
const events = [{ frame: 0, type: 'start', data: {} }];
function tap(t, key) {
  for (const type of ['keydown', 'keyup']) {
    events.push({ frame: Math.floor(t / 10), type, data: { key, subframe: t % 10 / 10 } });
  }
}

// One placement per frame except for the two tucks. Each '.' waits 50 frames
// for one row at 0.02G, keeping SDF infinite throughout the game.
const setup = [
  'RRRRARD', 'RRRBD', 'LLLAD', 'LLLAD', 'LLLD', 'LBD', 'LLLCD', 'LLLAD',
  'RRRRARD', 'RRRRD', 'LLLAD', 'AD', 'HLLAD', 'LLLALD', 'LBD', 'AD',
  'LLLCD', 'RRRRD', 'RRRRBD', 'AD', 'HRRRRARD', 'AD', 'RRRD', 'AD', 'HLD',
  'RRRBD', 'BACD', 'HRRBBCLCCLLLLAD', 'RRRARD', 'RRRD', 'BBRCRAD',
  'HBRBBBBRBCRRRBBBD', 'HACALLD', 'RBBAALBAD', 'HACACAACCLAARBRRAAD',
  'ACACAABBLBD', 'HRB......R.RD', 'HRB..........R.RD', 'D',
];
let t = 2990;
for (const word of setup) {
  t += 10;
  for (const symbol of word) {
    if (symbol === '.') t += 500;
    else tap(t, taps[symbol]);
  }
}
assert.equal(t, 12380);
tap(t, taps.H);
tap(t, taps.R);
for (let i = 0; i < 63; i++) tap(t, taps.C);
for (let i = 0; i < 61; i++) tap(t + 10, taps.C);
tap(t + 17, taps.L);
tap(t + 17, taps.D);
const end = 1242;
events.push({ frame: end, type: 'end', data: {} });

const game = new Game('replay', { replay: new Replay({ frames: end, events }) });
game.setGame(Replay.FormatOptions('multi', {
  version: 19, seed: 67972583, nolockout: true, spinbonuses: 'all-mini+',
  g: 0.02, gincrease: 0.0035, gmargin: 7200, locktime: 30, lockresets: 15,
  allow180: true, kickset: 'SRS+', are: 0, lineclear_are: 0, clutch: true,
  handling: { sdf: 41, may20g: true, safelock: false, arr: 0, das: 5, dcd: 0, irs: 'off', ihs: 'off' },
}, 'O17'));
game.setHeadless(true);
const columns = () => Array.from({ length: 10 }, (_, x) =>
  game.state.board.reduce((mask, row, i) => mask + (row[x] != null ? 2 ** (39 - i) : 0), 0));
const board = [1964574, 2883571, 66978496, 248531455, 517996409, 0, 0, 2143022592, 3238002623, 1638391];
let locks = 0, birth, result;
game.on('piece', () => {
  if (locks === 0) assert.deepEqual(columns(), Array(10).fill(0));
});
game.on('lock', piece => {
  locks++;
  if (locks === 39) assert.deepEqual([now, piece.type], [t, 'i']);
  if (locks === 40) {
    assert.deepEqual(columns(), board);
    assert(game.state.holdlocked);
    result = [piece.type, piece.x, 39 - Math.ceil(piece.y), now - birth];
  }
});
// Observe after Hold returns: the earlier birth callback precedes Clutch.
const emit = game.source.Emit;
game.source.Emit = function (event) {
  const value = emit.call(this, event);
  if (birth !== undefined && event.type === 'keydown') {
    const { falling } = game.state;
    if (now === birth + 10 && falling.rotresets === 1) assert.equal(falling.y, 26.48);
    if (event.data.key === taps.L) assert.equal(falling.y, 37.344);
  }
  if (locks === 39 && event.type === 'keydown' && event.data.key === taps.H) {
    const { falling, stats, g, clutchCount } = game.state;
    assert.deepEqual(columns(), board);
    assert.deepEqual([falling.type, falling.x, falling.y, falling.flags, stats.lines, g, clutchCount],
      ['o', 4, 9.96, 0, 1, 0.02, 1]);
    birth = now;
  }
  return value;
};
game.startGame();
while (game.isPlaying() && game.getFrame() < end && !result) game.doFrame();
assert.equal(birth, t);
assert.deepEqual(result, ['o', 4, 1, 17]);
assert(game.isPlaying());
assert.equal(game.state.falling.type, 'l');
console.log('O (4,29) → (4,1), Hold, 1238.0 → 1239.7, next L alive');
