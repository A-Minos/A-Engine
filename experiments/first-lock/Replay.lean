import Flight
import Gates
import Boundary
import Propagate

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
    cap 15 (← nat s "lock_resets"),← bounded 64 (← nat s "rotation_resets"),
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

def readMenu (j : Json) : Read (World × Game × List Claim) := do
  let (w,p) ← setup j
  let locks ← j.getObjVal? "locks" >>= Json.getArr?
  let cs ← locks.toList.mapM (claim p.1.now.val)
  return (w,p,cs)

-- The producer of an invariant is outside the proof. checkMenu verifies
-- every successor and all output claims independently of this traversal.
structure Work (α : Type) [BEq α] [Hashable α] where
  queue : List α := []
  seen : Array α := #[]
  idx : HashMap α Nat := {}

section
variable {α : Type} [BEq α] [Hashable α]

def Work.add (v : Work α) (x : α) : Work α :=
  if v.idx.contains x then v else
  ⟨x :: v.queue, v.seen.push x, v.idx.insert x v.seen.size⟩

def Work.rows (v : Work α) : Rows α := ⟨v.seen,fun s => v.idx.findD s v.seen.size⟩

def enumerate (children : α → List α) : Nat → Work α → Work α
  | 0, v => v
  | n+1, v => match v.queue with
    | [] => v
    | s::todo => enumerate children n ((children s).foldl Work.add {v with queue := todo})
end

-- Check each concrete lock as soon as it is reached. The stack visits
-- soft drop and half turns first, so a fully charged fall is tried before
-- the many different subdivisions of the same frame.
def timeline (name : String) (w : World) (roots : List State) (cs : List Claim)
    (cutoff : Nat) : Read (Rows State) := do
  let visit (xs : Work State) (s : State) : Read (Work State) := do
    if s.now.val > cutoff then return xs
    if s.locked && !paid cs s then
      throw s!"{name}: missing or late lock at {s.now.val}: {repr s.target.key}"
    return if s.done then xs else xs.add (canonical cutoff s)
  let (charge,rest) := actions.partition fun a => a == .press .soft || a == .press .half
  let order := rest ++ charge
  let mut xs ← roots.foldlM visit {}
  for _ in [:stateSpace.count] do
    let s::todo := xs.queue | break
    xs := {xs with queue := todo}
    for a in order do
      xs ← visit xs (boundedStep cutoff w s a)
  return xs.rows

-- The spatial prefix has already expanded every non-interior state.
-- Inside a row, keep the exact bits until the time certificate can start.
-- An idle wait or a blocked probe can leave the height unquantized.
private def timedInputs (w : World) (pre : Rows State) (seeds : List State)
    (limit : Nat) : Rows State × List State := Id.run do
  let raw (s : State) := !s.done && s.now.val < limit &&
    decide (Interior s.body) && (Timed.seed? s).isNone
  if !seeds.any raw then return (pre,seeds)
  -- Hard drop is terminal or a no-op. The checker still tests every
  -- action, including drop, on every state in the exact prefix.
  let taps := actions.filter fun a => match a with
    | .wait _ | .press .drop => false
    | _ => true
  let expand s := if raw s then taps.map (fun a => ((motion w).step s a).square) else []
  let mut work := seeds.foldl Work.add {}
  let mut starts := []
  for _ in [:stateSpace.count] do
    let first := work.seen.size - work.queue.length
    work := enumerate expand stateSpace.count work
    let pending := work.seen.filter raw first
    if pending.isEmpty then break
    let jobs := (Space.values 10).map fun d => Task.spawn fun _ =>
      let next := pending.filterMap fun s =>
        if legalCut s d && endTick s d < limit then some (gravity w s d).square else none
      next.partition raw
    -- Only unresolved heights need an exact-state index. The layer
    -- builder merges normalized arrivals by pose and counter band.
    for job in jobs do
      let (more,ready) := job.get
      work := more.foldl Work.add work
      starts := ready.data ++ starts
    if work.queue.isEmpty then break
  return (work.rows,work.seen.data ++ starts)

-- Guess one roof per cut using maximum acceleration. The proof checker
-- independently tests every flight length, charge, kick and Hold.
def roofs (w : World) (start : State) (limit : Nat) : List Flight.Stage := Id.run do
  let ceilQ (u : Int) := -((-u) / (Scalar.quantum:Int))
  let row : Int := (Scalar.scale:Int) / Scalar.quantum
  let capKick (u : Int) := max u ((u/row)*row + ceilQ (Scalar.frac 1 10).units)
  let replacement := w.replacement.bind fun k => spawn w.board k w.lastClear
  let high := match replacement with
    | none => start.body.y.units
    | some p => max start.body.y.units (Scalar.int p.row - Scalar.frac 4 100).units
  let mut a : Flight.Stage := ⟨start,capKick (ceilQ high)⟩
  let mut stages := []
  for _ in [:((limit-start.now.val+4)/5)] do
    if a.bound > 256*(Scalar.scale:Int) then break
    stages := a :: stages
    let speed := Flight.speed w a 0 true 63
    let next := { a.base with
      gravity := Flight.nextGravity a.base 0
      now := Fin.ofNat' (endTick a.base 0) (by decide)
      safe := cap 7 (a.base.safe.val-1) }
    a := ⟨next,capKick (a.roof + ceilQ speed + 41*7)⟩
  return stages

-- The two components can come from different approaches. The verifier
-- only requires that their joint bound is closed under every transition.
open Pressure (Price)

structure Pricing where
  todo : List Pose := []
  table : HashMap Pose Price := {}

def absent : Price := ⟨-128,51⟩

def Pricing.visit (v : Pricing) (p : Pose) (r : Price) : Pricing :=
  let old := v.table.findD p absent
  if old.accepts r then v else
  let next := Price.mk (max old.low r.low) (min old.turns r.turns)
  ⟨p::v.todo, v.table.insert p next⟩

def column (w : World) : Nat → Pose → Price → Pricing → Pricing
  | 0,p,r,v => v.visit p r
  | n+1,p,r,v =>
    let v := v.visit p r
    if grounded w.board p then v else
    let q := p.move 0 (-1)
    column w n q (r.lower q) (v.visit p (r.lower p))

def relax (w : World) : Nat → Pricing → HashMap Pose Price
  | 0, v => v.table
  | n+1, v => match v.todo with
    | [] => v.table
    | p::rest =>
      let r := v.table.findD p absent
      let v := {v with todo := rest}
      let v := if Pressure.gate w r p then v else column w 41 p r v
      let v := [(-1 : Int),1].foldl (fun work dx =>
        let q := p.move dx 0
        if blocked w.board q then work else column w 41 q r work) v
      let v := Pressure.rotations.foldl (fun (work : Pricing) d =>
        match turn w.board p d with
        | none => work
        | some (q,_) => work.visit q r.turn) v
      relax w n v

def prices (w : World) (roots : List State) : HashMap Pose Price :=
  let init := roots.foldl (fun (work : Pricing) s =>
    let b := s.body
    let n := if b.resets.val < 15 then b.resets.val else 50
    work.visit b.pose ⟨signed b.low, min b.turns.val n⟩) {}
  relax w (poseSpace.count*(256+51)) init

-- The report takes its counts and deadline from the very menu whose
-- witnesses and optimum table were proved. There is no separate mode tag.
structure Checked where
  world : World
  game : Game
  claims : List Claim
  deadline : Option Nat
  valid : Verified world game claims (deadline.getD (2^64-1))

inductive Mode where
  | batch
  | full
  | timeline
  deriving BEq

-- Report the first bad path as before, but pass the proof of a successful
-- replay to the spatial checker instead of running every input twice.
private def verifyTapes (name : String) (w : World) (p : Game) (cs : List Claim) :
    Read (PLift (cs.all (checkTape w p) = true)) :=
  match h : cs.find? (fun c => !checkTape w p c) with
  | some c =>
    let dest := (after w p c.path).1
    .error s!"{name}: expected {repr c.z} at {c.time}; got {repr dest}"
  | none => .ok ⟨by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [List.find?_cons] at h
        cases valid : checkTape w p c
        · simp [valid] at h
        · simp [valid] at h
          simp [valid,ih h]⟩

def check (line : String) (mode : Mode) : Read Checked := do
  let j ← Json.parse line
  let name ← text j "name"
  let (w,p,cs) ← readMenu j
  let limit ← j.getObjValAs? (Option Nat) "deadline"
  let cutoff := limit.getD (2^64-1)
  let some ⟨unique⟩ := if h : distinctKeys cs then some (PLift.up h) else none
    | throw s!"{name}: duplicate lock"
  let some ⟨fits⟩ := if h : cs.all (fun c => decide (c.time ≤ cutoff)) then some (PLift.up h) else none
    | throw s!"{name}: result past deadline"
  let ⟨tapes⟩ ← verifyTapes name w p cs
  let accept (pass : Verified w p cs cutoff) : Checked := ⟨w,p,cs,limit,pass⟩
  let roots := (openings p.1).map fun i => (after w p i).1
  if mode != .timeline && roots.any (fun s => !s.done && s.now.val ≤ cutoff) then
    let irregular (s : State) := !s.done && s.now.val ≤ cutoff && !decide (Interior s.body)
    let pre := if roots.any irregular then
        let expand s := if irregular s then actions.map (fun a => ((motion w).step s a).square) else []
        some (enumerate expand stateSpace.count ((roots.map State.square).foldl Work.add {})).rows
      else none
    let states := match pre with
      | some exact => exact.states.data
      | none => roots
    let seeds := (states.filter fun r => !r.done && decide (Interior r.body)).map State.target
    let children q := Spatial.keys.map (Spatial.edge w q)
    let xs := (enumerate children (poseSpace.count*spinSpace.count*2) (seeds.foldl Work.add {})).rows
    let space := Spatial.check w p xs (cs.map fun c => c.z.key)
    have shapes (pass : space) : Spatial.checkShapes w p xs cs := by
      simp only [Spatial.checkShapes,tapes,unique,Bool.true_and]
      exact pass
    let complete : Option (PLift (Spatial.Exhaustive w p cs)) := match pre with
      | some exact =>
        if ok : Boundary.check w p exact xs cs then
          some ⟨Boundary.exhaustive w p exact xs cs ok⟩
        else none
      | none =>
        if ok : space then some ⟨Spatial.exhaustive w p xs cs (shapes ok)⟩ else
        let table := prices w roots
        let f := fun pose => table.findD pose absent
        if ok : Pressure.checkLabels w p xs f cs then
          some ⟨Pressure.exhaustive w p xs f cs ok⟩
        else none
    let inputs := timedInputs w (pre.getD ⟨#[],fun _ => 0⟩)
      (if pre.isSome then states else roots.map State.square)
    -- Refine merged approaches by phase for O or by charge through kicks.
    let modes : List Timed.Partition := if p.1.body.pose.piece == .o then
        [.merged,.phased] else [.merged,.charged,.counted]
    if let some ⟨covered⟩ := complete then
      let finish (times : ∀ z t, (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔
          ∃ l, search w p z = some (t,l)) := accept ((covered.verified times).through fits)
      if early : cs.all (firstCut w p) then
        return finish (Spatial.exact_first_cut w p cs covered early)
      let last := cs.foldl (fun t c => max t c.time) 0
      if air : space ∧ p.1.now.val % 5 = 0 ∧ w.instant {p.1 with soft := true} = false then
        let stages := roofs w p.1 last
        if ok : Flight.checkFlight w p xs cs last stages then
          return finish (Flight.exact_flight w p xs cs (shapes air.1) last stages ok)
      let (prefixStates,seeds) := inputs last
      for mode in modes do
        if let some ⟨a,plan⟩ := Timed.build mode w p.1 seeds xs cs last 0 then
          if ok : Timed.check w p xs cs prefixStates a plan then
            return finish (Timed.exact_schedule w p xs cs prefixStates a covered ok)
      let before : Cover := ⟨← timeline name w roots cs (last-1),last-1⟩
      if ok : Spatial.checkPrefix w p cs before then
        return finish (Spatial.exact_prefix w p cs covered before ok)
      throw s!"{name}: earlier result missing"
    else if limit.isSome || p.1.now.val / 50 == cutoff / 50 then
      -- On the final frame of the replay clock, even an unbounded
      -- query can run out of time before reaching another opening.
      if p.1.now.val % 5 == 0 && !w.instant {p.1 with soft := true} then
        let stages := roofs w p.1 (cutoff+1)
        if ok : Flight.checkWindow w p xs cs cutoff stages then
          return accept (Flight.exact_window w p xs cs cutoff stages ok)
      let (prefixStates,seeds) := inputs (cutoff+1)
      for mode in modes do
        if let some ⟨a,_⟩ := Timed.build mode w p.1 seeds xs cs (cutoff+1) (cutoff+1) then
          if ok : Timed.checkWindow w p xs cs prefixStates a cutoff then
            return accept (Timed.exact_window w p xs cs prefixStates a cutoff ok)
    else if mode == .batch then
      throw s!"{name}: missing spatial closure"
  let all : Cover := ⟨← timeline name w roots cs cutoff,cutoff⟩
  if ok : checkMenu w p all cs then return accept (Verified.of_menu ok)
  throw s!"{name}: invalid or incomplete result table"
end Replay

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let mode : Replay.Mode := if args.contains "--timeline" then .timeline
    else if args.contains "--full" then .full else .batch
  let slots := (← IO.getEnv "FIRST_LOCK_JOBS").getD (if mode == .batch then "8" else "1")
  let some (n+1) := slots.toNat? | throw (IO.userError "FIRST_LOCK_JOBS must be a positive integer")
  let mut pending : List (Task (Replay.Read Replay.Checked)) := []
  let mut eof := false
  let mut failure := none
  let mut cases := 0
  let mut paths := 0
  let mut tables := 0
  let mut windows := 0
  let mut zero := 0
  repeat
    -- The coordinator owns stdin. A menu can block on propagation or
    -- verification, so keep it outside the shared pool used by its cuts.
    while !eof && pending.length < n+1 do
      let line ← stdin.getLine
      if line.isEmpty then eof := true
      else pending := Task.spawn (fun _ => Replay.check line mode) Task.Priority.dedicated :: pending
    let first::rest := pending | break
    unless ← IO.hasFinished first do
      discard <| IO.waitAny (first::rest)
    pending := []
    for job in first::rest do
      if !(← IO.hasFinished job) then
        pending := job :: pending
        continue
      match job.get with
      | .error msg =>
        eof := true
        failure := some msg
      | .ok menu =>
        cases := cases+1
        paths := paths + menu.claims.length
        match menu.deadline with
        | none => tables := tables+1
        | some _ => windows := windows+1
        zero := zero + (menu.claims.filter (firstCut menu.world menu.game)).length
  if let some msg := failure then throw (IO.userError msg)
  if cases == 0 then throw (IO.userError "empty replay corpus")
  IO.println s!"Lean: {cases} snapshots, {paths} paths ({zero} optimal at first cut)"
  IO.println s!"Menus: {tables} full, {windows} bounded"
