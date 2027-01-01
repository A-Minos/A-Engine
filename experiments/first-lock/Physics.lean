import Geometry
import Binary

namespace FirstLock
open Scalar

-- All quantities that vary before first lock, including the exact bits of
-- the clock accumulators. The board, incoming piece and options are fixed.
structure Body where
  pose : Pose
  y : Scalar
  low : Coord
  spin : Spin
  resets : Fin 16
  turns : Fin 64
  total : Fin 32
  locking : Scalar
  deriving DecidableEq, Repr

structure State where
  body : Body
  now : Word
  gravity : Scalar
  soft : Bool
  held : Bool
  safe : Fin 8
  locked : Bool
  dead : Bool
  deriving DecidableEq, Repr

structure Handling where
  arr : Scalar
  das : Scalar
  dcd : Scalar
  sdf : Scalar
  may20g : Bool
  cancel : Bool
  safelock : Bool

structure World where
  board : Board
  replacement : Option Kind
  lastClear : Bool
  handling : Handling

def scalarSpace := (Space.fin (2^64)).image Scalar.mk (by rintro ⟨n⟩; exact ⟨n,rfl⟩)

def bodySpace : Space Body :=
  (poseSpace ×ₛ scalarSpace ×ₛ Space.fin 256 ×ₛ spinSpace ×ₛ Space.fin 16 ×ₛ
    Space.fin 64 ×ₛ Space.fin 32 ×ₛ scalarSpace).image
      (fun (p,y,l,s,r,t,u,k) => ⟨p,y,l,s,r,t,u,k⟩)
      (by rintro ⟨p,y,l,s,r,t,u,k⟩; exact ⟨(p,y,l,s,r,t,u,k),rfl⟩)

def stateSpace : Space State :=
  (bodySpace ×ₛ Space.fin (2^64) ×ₛ scalarSpace ×ₛ Space.bool ×ₛ Space.bool ×ₛ
    Space.fin 8 ×ₛ Space.bool ×ₛ Space.bool).image
      (fun (b,n,g,s,h,a,l,d) => ⟨b,n,g,s,h,a,l,d⟩)
      (by rintro ⟨b,n,g,s,h,a,l,d⟩; exact ⟨(b,n,g,s,h,a,l,d),rfl⟩)

def cap (n : Nat) (x : Nat) : Fin (n+1) := ⟨min n x, by omega⟩

-- total is only queried before a kick and is reset on Hold. In particular
-- it survives a new low, unlike the acceleration counter turns.
theorem kick_threshold (n : Nat) : (cap 31 n).val ≤ 30 ↔ n ≤ 30 := by
  simp only [cap]; omega

theorem kick_increment (n : Nat) :
    cap 31 (min (2^64-1) (n+1)) = cap 31 ((cap 31 n).val+1) := by
  apply Fin.ext; simp only [cap]; omega

-- The runtime retains up to 31 resets, but the only observations are
-- the two delay tests at 15. A new low and Hold set both counts to zero.
theorem reset_threshold (n : Nat) :
    ((cap 15 n).val < 15 ↔ n < 15) ∧ ((cap 15 n).val ≥ 15 ↔ n ≥ 15) := by
  simp only [cap]; omega

theorem reset_increment (n : Nat) :
    cap 15 (min 31 (n+1)) = cap 15 ((cap 15 n).val+1) := by
  apply Fin.ext; simp only [cap]; omega

def World.instant (w : World) (s : State) : Bool :=
  s.gravity ≥ 20 || (s.soft && w.handling.may20g &&
    (w.handling.sdf == 41 || s.gravity * w.handling.sdf ≥ 20))

def Body.moved (b : Body) : Body := { b with resets := cap 15 (b.resets.val+1) }

def Body.resetDelay (b : Body) := if b.resets.val < 15 then { b with locking := 0 } else b

-- ComputeKick tries the current pose in place. At an exact integer
-- floor(y)+.1 belongs to the next row, so the remaining tests start
-- there while the phase reset is still active.
def Body.lowerKick (b : Body) := b.y.isInt && b.total.val ≤ 30

def Body.turn (b : Body) (w : World) (p : Pose) (test : Nat) : Body :=
  let reset := decide (test > 1) && decide (b.total.val ≤ 30)
  let y := if reset then int b.y.floor + frac 1 10 else b.y
  let dy := signed b.pose.y - signed p.y
  let next := { b.moved with
    pose := p
    spin := verdict w.board p test
    y := y + int (if reset && b.y.isInt then dy-1 else dy)
    turns := cap 63 (b.turns.val + 1)
    total := cap 31 (b.total.val + 1) }
  next.resetDelay

def Pose.project (p : Pose) (y : Scalar) : Pose :=
  { p with y := coord (p.piece.origin - y.ceil) }

def Body.recordFall (b : Body) (p : Pose) (y : Scalar) :=
  if y > int (p.piece.origin - signed b.low) then
    { b with y, pose := p, low := p.y, resets := 0, turns := 0 }
  else { b with y, pose := p }

def fallMotion (w : World) (pose : Pose) (rawY byY : Scalar) : Option (Pose × Scalar) :=
  let y := advanceY rawY byY
  let probe := rawY + 1
  let check := if probe.isInt then probe - frac 2 1000000 else probe
  let p := pose.project y
  if blocked w.board p || blocked w.board (pose.project check) then none else some (p,y)

def fallStep (w : World) (b : Body) (byY : Scalar) : Option Body :=
  (fallMotion w b.pose b.y byY).map fun (p,y) => b.recordFall p y

-- At most 39 legal cell rows. Each full step crosses at least one row;
-- the last iteration can be a partial step or a blocked probe.
def slam (w : World) : Nat → Body → Body
  | 0, b => b
  | n+1, b => match fallStep w b 1 with
    | none => b
    | some next => slam w n next

def lock (w : World) (s : State) := { s with body := slam w 41 s.body, locked := true }

def shift (w : World) (s : State) (dx : Int) : State :=
  let p := s.body.pose.move dx 0
  if blocked w.board p then s else
  let b := { s.body.moved with spin := Spin.plain, pose := p }
  let b := if w.instant s then slam w 41 b else b
  { s with body := b.resetDelay }

def swap (w : World) (s : State) : State :=
  if s.held then s else
  match w.replacement.bind (fun k => spawn w.board k w.lastClear) with
  | none => { s with dead := true }
  | some p =>
    let y := int (p.piece.origin - signed p.y) - frac 4 100
    let b : Body := ⟨p,y,p.y,.plain,0,0,0,0⟩
    { s with held := true, body := if w.instant s then slam w 41 b else b }

def rotate (w : World) (s : State) (d : Rotation) : State :=
  match turn w.board s.body.pose d s.body.lowerKick with
  | none => s
  | some (p,test) => { s with body := s.body.turn w p test }

def State.done (s : State) := s.locked || s.dead

def press (w : World) (s : State) (k : Key) : State :=
  if s.done then s else match k with
  | .left => shift w s (-1)
  | .right => shift w s 1
  | .soft => { s with soft := true }
  | .cw => rotate w s 1
  | .half => rotate w s 2
  | .ccw => rotate w s 3
  | .hold => swap w s
  | .drop => if s.safe.val > 0 then s else lock w s

def fallDistance (w : World) (s : State) (frames : Scalar) (forced : Bool) : Scalar :=
  let sdf := w.handling.sdf
  let base := s.gravity * frames
  let slow := frac 5 100 * sdf
  let distance := if forced then 20 else if !s.soft then base else if sdf == 41 then 400 * frames
    else if base * sdf < slow then slow else base * sdf
  distance + frac 1 2 * frames * int (Int.ofNat (s.body.turns.val - 30))

def descend (w : World) (dt : Scalar) (forced : Bool) : Nat → Scalar → State → State
  | 0, _, s => s
  | n+1, distance, s =>
    if distance ≤ 0 then s else
    let step := if distance < 1 then distance else 1
    match fallStep w s.body step with
    | none =>
      let t := s.body.locking + dt
      let after := { s with body := { s.body with locking := t } }
      if t > 30 || forced || s.body.resets.val ≥ 15 then lock w after else after
    | some b =>
      let b := if b.pose.y == s.body.pose.y then b else { b with spin := Spin.plain }
      descend w dt forced n (distance - step) { s with body := b }

-- An input cuts a gravity segment; advancing directly to a later cut is
-- different from visiting all intermediate subframes. The frame boundary
-- always ends a segment and gravity is incremented *after* its last fall.
def endTick (s : State) (d : Fin 10) := (s.now.val / 5 + d.val + 1) * 5

def duration (s : State) (d : Fin 10) :=
  let sub := s.now.val % 50
  let stop := endTick s d - s.now.val + sub
  frac stop 50 - frac sub 50

def legalCut (s : State) (d : Fin 10) : Bool :=
  endTick s d ≤ (s.now.val / 50 + 1) * 50 && endTick s d < 2^64

def gravity (w : World) (s : State) (d : Fin 10) : State :=
  if s.done || !legalCut s d then s else
  let stop := endTick s d
  let dt := duration s d
  let forced := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let distance := fallDistance w s dt forced
  let advanced := { s with now := Fin.ofNat' stop (by decide), safe := cap 7 (s.safe.val-1) }
  let next := descend w dt forced 41 distance advanced
  if stop % 50 == 0 && stop / 50 > 7200 then { next with gravity := s.gravity + increment }
  else next

def motion (w : World) : Motion State where
  down := press w
  softUp := fun s => if s.done then s else { s with soft := false }
  gravity := gravity w

structure Target where
  pose : Pose
  spin : Spin
  held : Bool
  deriving DecidableEq, Repr

-- The engine identifies placements by sorted cells, independently of
-- equivalent I/S/Z/O orientations. Keep the actual pose in each witness.
private def insertCell (c : Cell) : List Cell → List Cell
  | [] => [c]
  | a::as => if c.1 < a.1 || (c.1 == a.1 && c.2 ≤ a.2) then c::a::as
             else a::insertCell c as

def Target.key (z : Target) : Kind × List Cell × Spin × Bool :=
  (z.pose.piece,z.pose.cells.foldr insertCell [],z.spin,z.held)

def State.target (s : State) : Target := ⟨s.body.pose,s.body.spin,s.held⟩

def score (z : Target) (s : State) : Option Nat :=
  if s.locked && decide (s.target.key = z.key) then some s.now.val else none

theorem first_lock_absorbs (w : World) (s : State) (h : s.locked = true) (a : Action) :
    (motion w).step s a = s := by
  cases a with
  | press k => simp [motion, Motion.step, press, State.done, h]
  | release k => cases k <;> simp [motion, Motion.step, State.done, h]
  | wait d => simp [motion, Motion.step, gravity, State.done, h]

end FirstLock
