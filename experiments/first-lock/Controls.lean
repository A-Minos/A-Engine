import Lean

/- The horizontal controller changes the number and direction of automatic
   shifts, but every such shift runs before gravity, using the same primitive
   as a press.  An input timestamp can carry any finite ordered sequence.
   The state S includes the absolute clock, soft drop, and the first lock
   (absorbing). C contains only repeat bookkeeping: DAS, ARR, DCD, wall
   flags, cancellation and the last direction. -/
namespace FirstLock

inductive Key where
  | left | right | soft | cw | ccw | half | hold | drop
  deriving DecidableEq, Repr

inductive Action where
  | press : Key → Action
  | release : Key → Action
  | wait : Fin 10 → Action  -- one to ten beats, never past a frame end
  deriving DecidableEq, Repr

variable {S C : Type}

structure Motion (S : Type) where
  down : S → Key → S
  softUp : S → S
  gravity : S → Fin 10 → S

def Motion.step (m : Motion S) (s : S) : Action → S
  | .press k => m.down s k
  | .release .soft => m.softUp s
  | .release _ => s
  | .wait d => m.gravity s d

structure Repeat (S C : Type) where
  down : S → C → Key → C
  up : C → Key → C
  tick : S → C → Fin 10 → C × List Bool
  quiet : ∀ s c d, (tick s (up (up c .left) .right) d).2 = []

def horizontal (right : Bool) := if right then Key.right else Key.left

def Motion.auto (m : Motion S) (s : S) (shifts : List Bool) : S :=
  shifts.foldl (fun p r => m.down p (horizontal r)) s

def raw (m : Motion S) (r : Repeat S C) (p : S × C) : Action → S × C
  | .press k => (m.down p.1 k, r.down p.1 p.2 k)
  | .release k => (m.step p.1 (.release k), r.up p.2 k)
  | .wait d =>
    let (c, shifts) := r.tick p.1 p.2 d
    (m.gravity (m.auto p.1 shifts) d, c)

def expand (r : Repeat S C) (p : S × C) : Action → List Action
  | .wait d => (r.tick p.1 p.2 d).2.map (fun b => .press (horizontal b)) ++ [.wait d]
  | a => [a]

private theorem auto_eq (m : Motion S) (s : S) (l : List Bool) :
    (l.map (fun b => Action.press (horizontal b))).foldl m.step s = m.auto s l := by
  induction l generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (m.down s (horizontal b))

private theorem expand_eq (m : Motion S) (r : Repeat S C) (p : S × C) (a : Action) :
    (expand r p a).foldl m.step p.1 = (raw m r p a).1 := by
  cases a with
  | press => rfl
  | release => rfl
  | wait d => simp only [expand, List.foldl_append, auto_eq]; rfl

def normalize (m : Motion S) (r : Repeat S C) (p : S × C) : List Action → List Action
  | [] => []
  | a :: t => expand r p a ++ normalize m r (raw m r p a) t

theorem normalize_exact (m : Motion S) (r : Repeat S C) (p : S × C) (l : List Action) :
    (normalize m r p l).foldl m.step p.1 = (l.foldl (raw m r) p).1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a t ih => rw [normalize, List.foldl_append, expand_eq, List.foldl_cons, ih]

-- Releasing both directions at the start of a segment silences every
-- repeat configuration. It does not advance time or touch the pose.
def silence : Action → List Action
  | .wait d => [.release .left, .release .right, .wait d]
  | a => [a]

def realize : List Action → List Action
  | [] => []
  | a :: t => silence a ++ realize t

private theorem silence_eq (m : Motion S) (r : Repeat S C) (p : S × C) (a : Action) :
    ((silence a).foldl (raw m r) p).1 = m.step p.1 a := by
  cases a with
  | press => rfl
  | release => rfl
  | wait d => simp only [silence, List.foldl_cons, List.foldl_nil, raw, Motion.step, r.quiet]; rfl

theorem realize_exact (m : Motion S) (r : Repeat S C) (p : S × C) (l : List Action) :
    ((realize l).foldl (raw m r) p).1 = l.foldl m.step p.1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a t ih => rw [realize, List.foldl_append, ih, silence_eq, List.foldl_cons]

theorem same_first_locks (m : Motion S) (r : Repeat S C) (p : S × C) (goal : S → Prop) :
    (∃ l : List Action, goal (l.foldl (raw m r) p).1) ↔
    (∃ l : List Action, goal (l.foldl m.step p.1)) := by
  constructor
  · rintro ⟨l,h⟩; exact ⟨normalize m r p l, by rwa [normalize_exact]⟩
  · rintro ⟨l,h⟩; exact ⟨realize l, by rwa [realize_exact]⟩

end FirstLock
