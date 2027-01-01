import Physics

namespace FirstLock
open Scalar

structure Charge where
  held : Bool
  das : Scalar
  arr : Scalar
  deriving Repr

structure Controller where
  left : Charge
  right : Charge
  last : Option Bool
  hitWall : Bool
  deriving Repr

def Controller.get (c : Controller) (right : Bool) := if right then c.right else c.left

def Controller.put (c : Controller) (right : Bool) (q : Charge) : Controller :=
  if right then { c with right := q } else { c with left := q }

def delay (h : Handling) (c : Controller) :=
  let reduced := h.das - h.dcd
  let cut (q : Charge) := { q with arr := h.arr, das := if q.das < reduced then q.das else reduced }
  if c.hitWall && h.dcd > 0 then { c with left := cut c.left, right := cut c.right } else c

def lateral (w : World) (s : State) (c : Controller) (right : Bool) : Controller :=
  let dest := s.body.pose.move (if right then 1 else -1) 0
  { c.put right ⟨true,0,w.handling.arr⟩ with last := some right, hitWall := blocked w.board dest }

def down (w : World) (s : State) (c : Controller) (k : Key) : Controller :=
  if s.done then c else match k with
  | .left => lateral w s c false
  | .right => lateral w s c true
  | .cw | .ccw | .half =>
    if (press w s k).body.pose != s.body.pose then delay w.handling c else c
  | .hold => if s.held then c else { delay w.handling c with hitWall := false }
  | _ => c

def releaseSide (h : Handling) (c : Controller) (right : Bool) : Controller :=
  let q := { c.get right with held := false, das := 0 }
  let other := c.get (!right)
  let opposite := if h.cancel then { other with das := 0, arr := h.arr } else other
  let last := if c.last == some right && other.held then some (!right) else c.last
  { (c.put right q).put (!right) opposite with last }

def up (h : Handling) (c : Controller) : Key → Controller
  | .left => releaseSide h c false
  | .right => releaseSide h c true
  | _ => c

def Charge.tick (h : Handling) (q : Charge) (frames : Scalar) : Charge × Nat :=
  let remaining := frames - (if h.das > q.das then h.das - q.das else 0)
  let das := if q.das + frames < h.das then q.das + frames else h.das
  let arr := q.arr + (if remaining > 0 then remaining else 0)
  if das < h.das then ({ q with das }, 0)
  else if arr < h.arr then ({ q with das, arr }, 0)
  else
    let n := if h.arr.units == 0 then 10 else (arr / h.arr).floor.toNat
    ({ q with das, arr := arr - h.arr * int n }, n)

def tick (w : World) (s : State) (c : Controller) (d : Fin 10) : Controller × List Bool :=
  if s.done || !legalCut s d then (c,[]) else
  match c.last with
  | none => (c,[])
  | some right =>
    let charge := c.get right
    if !charge.held then (c,[]) else
    let (q,n) := charge.tick w.handling (duration s d)
    let step := fun (z : State × Bool) (_ : Bool) =>
      let dest := shift w z.1 (if right then 1 else -1)
      (dest, dest.body.pose == z.1.body.pose)
    let shifts := List.replicate n right
    let hit := (shifts.foldl step (s,c.hitWall)).2
    ({ c.put right q with hitWall := hit }, shifts)

private theorem quiet (w : World) (s : State) (c : Controller) (d : Fin 10) :
    (tick w s (up w.handling (up w.handling c .left) .right) d).2 = [] := by
  let stop := up w.handling (up w.handling c .left) .right
  have silent : ∀ right, (stop.get right).held = false := by
    intro right
    cases right <;> cases h : w.handling.cancel <;>
      simp [stop, up, releaseSide, Controller.get, Controller.put, h]
  change (tick w s stop d).2 = []
  unfold tick
  split
  · rfl
  · cases stop.last with
    | none => rfl
    | some r => simp only [silent, Bool.not_false, if_true]

def repeatController (w : World) : Repeat State Controller :=
  ⟨down w, up w.handling, tick w, quiet w⟩

-- The model takes a snapshot at an input cut. The earliest legal cut
-- for a non-aligned snapshot is computed by a prefix advance (see Start).
abbrev Game := State × Controller

def Run (w : World) (p : Game) (z : Target) (l : List Action) (t : Nat) : Prop :=
  Executes (motion w) (repeatController w) p (score z) l t

def firstLock (w : World) (s : State) (z : Target) := solve stateSpace (motion w) s (score z)

theorem firstLock_sound (w : World) (p : Game) (z : Target) (t l)
    (h : firstLock w p.1 z = some (t,l)) : Run w p z l t :=
  sound stateSpace (motion w) (repeatController w) p (score z) t l h

theorem firstLock_optimal (w : World) (p : Game) (z : Target) (t l)
    (h : firstLock w p.1 z = some (t,l)) : ∀ u k, Run w p z k u → t ≤ u :=
  optimal stateSpace (motion w) (repeatController w) p (score z) t l h

theorem firstLock_complete (w : World) (p : Game) (z : Target) (t l) (h : Run w p z l t) :
    ∃ u k, firstLock w p.1 z = some (u,k) ∧ u ≤ t :=
  complete stateSpace (motion w) (repeatController w) p (score z) t l h

theorem firstLock_unreachable (w : World) (p : Game) (z : Target) :
    firstLock w p.1 z = none ↔ ¬∃ t l, Run w p z l t :=
  unreachable stateSpace (motion w) (repeatController w) p (score z)

end FirstLock
