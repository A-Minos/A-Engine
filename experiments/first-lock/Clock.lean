import Start

namespace FirstLock

theorem endTick_later (s : State) (d : Fin 10) : s.now.val < endTick s d := by
  unfold endTick; omega

private theorem descend_clock (w : World) (dt : Scalar) (forced : Bool)
    (n : Nat) (distance : Scalar) (s : State) :
    (descend w dt forced n distance s).now = s.now := by
  induction n generalizing s distance with
  | zero => rfl
  | succ n ih =>
    rw [descend]
    split
    · rfl
    · dsimp only
      generalize (if distance < 1 then distance else 1) = step
      cases fallStep w s.body step with
      | none => dsimp only; split <;> rfl
      | some b => dsimp only; rw [ih]

theorem gravity_clock (w : World) (s : State) (d : Fin 10)
    (active : s.done = false) (ok : legalCut s d = true) :
    (gravity w s d).now.val = endTick s d := by
  have lt : endTick s d < 2^64 := by
    simp only [legalCut, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.2
  simp only [gravity, active, ok, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false]
  split <;> simp only [descend_clock, Fin.ofNat', Nat.mod_eq_of_lt lt]

theorem press_clock (w : World) (s : State) (k : Key) : (press w s k).now = s.now := by
  unfold press
  split
  · rfl
  · cases k <;> simp only [shift, rotate, swap, lock] <;> repeat' first | rfl | split

-- A cut beyond the horizon never needs the binary64 fall simulation.
def boundedStep (limit : Nat) (w : World) (s : State) : Action → State
  | .wait d => if limit < endTick s d then s else gravity w s d
  | a => (motion w).step s a

theorem bounded_step (limit : Nat) (w : World) (s : State) (a : Action) :
    limit < ((motion w).step s a).now.val ∨
    boundedStep limit w s a = (motion w).step s a := by
  cases a with
  | press | release => exact .inr rfl
  | wait d =>
    change limit < (gravity w s d).now.val ∨
      (if limit < endTick s d then s else gravity w s d) = gravity w s d
    split
    · rename_i late
      cases hd : s.done with
      | true => right; simp [gravity, hd]
      | false =>
        cases h : legalCut s d with
        | false => right; simp [gravity, h]
        | true => left; rwa [gravity_clock w s d hd h]
    · right; rfl

theorem step_clock (w : World) (s : State) (a : Action) :
    s.now.val ≤ ((motion w).step s a).now.val := by
  cases a with
  | press k => simp only [motion, Motion.step, press_clock, Nat.le_refl]
  | release k => cases k <;> simp [motion, Motion.step] <;> split <;> exact Nat.le_refl _
  | wait d =>
    change s.now.val ≤ (gravity w s d).now.val
    cases active : s.done with
    | true => simp [gravity, active]
    | false =>
      cases ok : legalCut s d with
      | false => simp [gravity, ok]
      | true => rw [gravity_clock w s d active ok]; exact Nat.le_of_lt (endTick_later ..)

theorem clock_lower (w : World) (s : State) (l : List Action) :
    s.now.val ≤ (l.foldl (motion w).step s).now.val := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans (step_clock w s a) (ih _)

theorem run_lower (w : World) (p : Game) (z : Target) (l t) (run : Run w p z l t) :
    p.1.now.val ≤ t := by
  have bound := clock_lower w p.1 (normalize (motion w) (repeatController w) p l)
  rw [normalize_exact] at bound
  unfold Run Executes score at run
  split at run
  · rwa [← Option.some.inj run]
  · cases run

theorem run_upper (w : World) (p : Game) (z : Target) (l t) (run : Run w p z l t) :
    t < 2^64 := by
  unfold Run Executes score at run
  split at run
  · rw [← Option.some.inj run]; exact Fin.isLt _
  · cases run

end FirstLock
