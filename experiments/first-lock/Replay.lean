import Check

open Lean FirstLock

namespace Replay
abbrev Read := Except String

def nat (j : Json) (name : String) := j.getObjValAs? Nat name
def flag (j : Json) (name : String) := j.getObjValAs? Bool name
def text (j : Json) (name : String) := j.getObjValAs? String name

def bounded (n val : Nat) : Read (Fin n) :=
  if h : val < n then .ok ⟨val,h⟩ else .error s!"{val} does not fit Fin {n}"

def scalar (j : Json) (name : String) : Read Scalar := do
  return ⟨← bounded (2^64) (← nat j name)⟩

def kind : String → Read Kind
  | "I" => .ok .i | "O" => .ok .o | "T" => .ok .t | "L" => .ok .l
  | "J" => .ok .j | "S" => .ok .s | "Z" => .ok .z
  | other => .error s!"unknown piece {other}"

def spin : String → Read Spin
  | "none" => .ok .plain | "mini" => .ok .mini | "full" => .ok .full
  | other => .error s!"unknown spin {other}"

def pose (p : Json) : Read Pose := do
  return Pose.make (← kind (← text p "piece")) (← p.getObjValAs? Int "x")
    (← p.getObjValAs? Int "y") (← bounded 4 (← nat p "rot"))

def setup (j : Json) : Read (World × Game) := do
  let s ← j.getObjVal? "snapshot"
  let bits ← j.getObjVal? "bits"
  let game ← (← s.getObjVal? "game").getObjVal? "observable"
  let h ← s.getObjVal? "handling"
  let cols ← game.getObjValAs? (List Nat) "board"
  let unknown ← nat game "unknown_garbage_rows"
  let replacement ← (← j.getObjValAs? (Option String) "replacement").mapM kind
  let sdf ← (← h.getObjVal? "sdf").getNum?
  let handling : Handling := ⟨← scalar bits "arr",← scalar bits "das",← scalar bits "dcd",
    Scalar.frac sdf.mantissa.toNat (10^sdf.exponent),← flag h "may_20g",← flag h "cancel",← flag h "safelock"⟩
  let world : World := ⟨cols.map (fun c => c ||| unknown),replacement,← flag game "last_was_clear",handling⟩
  let b : Body := ⟨← pose (← game.getObjVal? "active"),← scalar bits "y",
    coord (← s.getObjValAs? Int "lowest_y"),← spin (← text s "spin"),
    ← bounded 32 (← nat s "lock_resets"),← bounded 64 (← nat s "rotation_resets"),
    cap 31 (← nat s "total_rotations"),← scalar bits "locking"⟩
  let state : State := ⟨b,← bounded (2^64) (← nat s "now"),← scalar bits "gravity",
    ← flag s "soft_drop_held",← flag game "hold_used",← bounded 8 (← nat s "safe_lock_steps"),
    false,← flag game "dead"⟩
  let readSide (side : String) : Read Charge := do
    return ⟨← flag (← s.getObjVal? side) "held",← scalar bits (side ++ "_das"),← scalar bits (side ++ "_arr")⟩
  let last ← s.getObjValAs? (Option String) "last_horizontal"
  let ctrl : Controller := ⟨← readSide "left",← readSide "right",last.map (· == "move_right"),← flag s "hit_wall"⟩
  return (world,state,ctrl)

def key : String → Read Key
  | "move_left" => .ok .left | "move_right" => .ok .right | "soft_drop" => .ok .soft
  | "rotate_cw" => .ok .cw | "rotate_ccw" => .ok .ccw | "rotate180" => .ok .half
  | "hold" => .ok .hold | "hard_drop" => .ok .drop
  | other => .error s!"unknown key {other}"

-- Flush at frame ends and at actual input edges only. Never subdivide a
-- silent interval into individual beats: each cut changes the motion.
def claim (start : Nat) (r : Json) : Read Claim := do
  let mut now := start
  let mut tape : Array Action := #[]
  for e in (← (← r.getObjVal? "inputs").getArr?) do
    let tick ← nat e "at"
    if tick < now || tick % 5 != 0 || tick ≥ 2^64 then throw "bad replay time"
    for _ in [:((tick-now)/50 + 2)] do
      if now == tick then break
      let stop := min tick ((now/50 + 1)*50)
      tape := tape.push (.wait (← bounded 10 (stop/5 - now/5 - 1)))
      now := stop
    let k ← key (← text e "key")
    match ← text e "edge" with
    | "down" => tape := tape.push (.press k)
    | "up" => tape := tape.push (.release k)
    | _ => throw "bad edge"
  let z := Target.mk (← pose (← r.getObjVal? "state")) (← spin (← text r "spin")) (← flag r "used_hold")
  let n := if start % 5 == 0 then 0 else 1
  return ⟨z,← nat r "at",tape.toList.take n,tape.toList.drop n⟩

-- The producer of an invariant is outside the proof. checkMenu verifies
-- every successor and all output claims independently of this traversal.
def enumerate (w : World) : Nat → List State → List State → List State
  | 0, _, seen => seen
  | _+1, [], seen => seen
  | n+1, s::todo, seen =>
    let (todo',seen') := actions.foldl (fun (q,v) a =>
      let x := (motion w).step s a
      if x.done || decide (x ∈ v) then (q,v) else (x::q,x::v)) (todo,seen)
    enumerate w n todo' seen'

def check (line : String) (full : Bool) : Read (Nat × Nat) := do
  let j ← Json.parse line
  let name ← text j "name"
  let (w,p) ← setup j
  let mut cs := []
  for lock in (← (← j.getObjVal? "locks").getArr?) do
    let c ← claim p.1.now.val lock
    if !checkTape w p c then
      let dest := (after w p c.path).1
      throw s!"{name}: expected {repr c.z} at {c.time}; got {repr dest}"
    cs := c::cs
  if full || name.startsWith "closure-" then
    let roots := (openings p.1).map fun i => (after w p i).1
    let xs := enumerate w stateSpace.count roots roots
    if !checkMenu w p xs cs then throw s!"{name}: invalid or incomplete result table"
    return (cs.length,1)
  return (cs.length,0)
end Replay

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let mut cases := 0
  let mut paths := 0
  let mut tables := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (n,t) ← IO.ofExcept (Replay.check line (args.contains "--full"))
    cases := cases+1
    paths := paths+n
    tables := tables+t
  if cases == 0 || paths == 0 then throw (IO.userError "empty replay corpus")
  IO.println s!"Lean reference: {cases} snapshots, {paths} first locks, {tables} fully checked tables"
