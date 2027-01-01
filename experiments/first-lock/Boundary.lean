import Spatial

-- Keep exact floating-point states outside the safe subrow interval.
-- As soon as an edge enters the interval the spatial invariant takes
-- over, for arbitrarily many future inputs and gravity cuts.
namespace FirstLock.Boundary
open Spatial

def seen (pre : Rows State) (xs : Rows Target) (ys : List Signature) (s : State) :=
  start xs ys s || (!s.done && pre.has s)

def check (w : World) (p : Game) (pre : Rows State) (xs : Rows Target) (cs : List Claim) :=
  let ys := cs.map fun c => c.z.key
  cs.all (checkTape w p) && distinctKeys cs && checkNodes w xs ys &&
  (openings p.1).all (fun i => seen pre xs ys (after w p i).1.square) &&
  pre.states.data.all fun s => start xs ys s ||
    actions.all fun a => seen pre xs ys ((motion w).step s a).square

private theorem follows {w : World} {pre : Rows State} {xs : Rows Target} {ys : List Signature}
    (closed : Closed w xs ys) (steps : ∀ s ∈ pre.states.data, start xs ys s = true ∨
      ∀ a ∈ actions, seen pre xs ys ((motion w).step s a).square)
    (s : State) (h : seen pre xs ys s.square) (l : List Action) :
    (l.foldl (motion w).step s).locked = true → (l.foldl (motion w).step s).target.key ∈ ys := by
  induction l generalizing s with
  | nil =>
    intro lock
    change s.locked = true at lock
    simp only [seen,start,State.done,show s.square.locked=true from lock,if_true,Bool.true_or,
      Bool.not_true,Bool.false_and,Bool.or_false,decide_eq_true_eq,square_key] at h
    exact h
  | cons a rest ih =>
    by_cases current : start xs ys s.square = true
    · have keep := stable closed s.square (check_start _ current) (a::rest)
      intro final
      have same := square_run w s (a::rest)
      have lock : ((a::rest).foldl (motion w).step s.square).locked = true :=
        (congrArg State.locked same).trans final
      rwa [Covered,if_pos lock,← square_key,same,square_key] at keep
    · apply ih
      rw [← square_step]
      rcases action_cases (motion w) s.square a with act|idle
      · have member := ((Bool.and_eq_true ..).mp (((Bool.or_eq_true ..).mp h).resolve_left current)).2
        exact ((steps s.square (pre.member _ member)).resolve_left current) a act
      · rwa [idle,square_twice]

theorem exhaustive (w : World) (p : Game) (pre : Rows State) (xs : Rows Target) (cs : List Claim)
    (h : check w p pre xs cs) : Exhaustive w p cs := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨tapes,unique⟩,graph⟩,initial⟩,steps⟩ := h
  refine ⟨tapes,unique,?_⟩
  rintro z l t ⟨i,hi,k,rfl,hk⟩
  let root := after w p i
  have endOk := follows (check_closed graph) (pre:=pre) steps root.1 (initial i hi)
    (normalize (motion w) (repeatController w) root k)
  rw [normalize_exact] at endOk
  let s := (after w root k).1
  change score z s = some t at hk
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at hk
  split at hk
  · rename_i valid
    rw [← valid.2]
    exact List.mem_map.mp (endOk valid.1)
  · cases hk

end FirstLock.Boundary
