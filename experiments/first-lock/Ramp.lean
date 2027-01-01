import Agenda

namespace FirstLock.Ramp
open Agenda Scalar

-- Count full frame boundaries after the warmup, not wait actions.
private def paid (s : State) := s.now.val / 50 - 7200

-- 6857143 = ceil(400 * 2^44 / 1026210852). Ten agenda beats per frame.
def H : Nat := (7200 + 6857143) * 10

-- Every multiple of 2^-44 through 400 is exactly representable. Round
-- the increment down to this lattice and saturate only the lower bound.
private def cells (n : Nat) : Int := min (400 * (↑(2^44 : Nat) : Int)) ((n : Int) * 1026210852)
private def floorAt (n : Nat) := cells n * (↑(2^1030 : Nat) : Int)

private theorem capped (n : Nat) (enough : 6857143 ≤ n) : floorAt n = 400 * (scale : Int) := by
  have full : cells n = 400 * (↑(2^44 : Nat) : Int) := by
    simp only [cells,Nat.reducePow]; omega
  rw [floorAt,full]; decide

private theorem gain (g : Scalar) (n : Nat) (old : floorAt n ≤ g.units) :
    floorAt (n+1) ≤ (g + increment).units := by
  have pos : 0 ≤ floorAt (n+1) := by
    apply Int.mul_nonneg _ (Int.ofNat_nonneg _)
    simp only [cells,Nat.reducePow]; omega
  have small : (floorAt (n+1)).natAbs < 2^(1030+53)*1 := by
    have bound : floorAt (n+1) ≤ 400 * (scale : Int) := by
      rw [← capped 6857143 (by decide)]
      apply Int.mul_le_mul_of_nonneg_right _ (Int.ofNat_nonneg _)
      simp only [cells,Nat.reducePow]; omega
    simp only [scale,Nat.reducePow] at bound ⊢; omega
  have exactCell := (round_lattice_sharp 1030 (by decide) (floorAt (n+1)) 1
    (cells (n+1)) (cells (n+1)) (by decide) small (by simp [floorAt]) (by simp [floorAt])).1
  -- Compare at the bounded lattice point, even for huge restored gravity.
  apply Int.le_trans exactCell
  apply Dominance.round_le pos _ (by decide)
  have delta : 1026210852 * (↑(2^1030 : Nat) : Int) ≤ increment.units := by decide
  have step : cells (n+1) ≤ cells n + 1026210852 := by
    simp only [cells,Nat.reducePow]; omega
  have lower := Int.mul_le_mul_of_nonneg_right step (Int.ofNat_nonneg (2^1030))
  rw [Int.add_mul] at lower
  exact Int.le_trans lower (Int.add_le_add old delta)

private theorem step (w : World) (s : State) (a : Action) :
    let q := (motion w).step s a
    (paid q = paid s ∧ q.gravity = s.gravity) ∨
    (paid q = paid s + 1 ∧ q.gravity = s.gravity + increment) := by
  cases a with
  | press k =>
    have same : (press w s k).gravity = s.gravity := by
      unfold press; split
      · rfl
      · cases k <;> simp only [shift,rotate,swap,lock] <;> repeat' first | rfl | split
    left; simp only [motion,Motion.step,paid,press_clock,same,and_self]
  | release k =>
    left;cases active : s.done <;> cases k <;> simp [motion,Motion.step,paid,active]
  | wait d =>
    simp only [motion,Motion.step]
    cases active : s.done with
    | true => left;simp [gravity,active]
    | false =>
      cases legal : legalCut s d with
      | false => left;simp [gravity,legal]
      | true =>
        have upper := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
        have later := endTick_later s d
        unfold paid
        rw [gravity_clock _ _ _ active legal]
        simp only [gravity,active,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
        split
        · rename_i yes
          simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
          exact .inr ⟨by omega,rfl⟩
        · rename_i no
          simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at no
          exact .inl ⟨by omega,(Timed.fixed_clock ..).1⟩

-- The gravity accumulator is determined by the initial bits and the
-- reached clock, independently of frame splitting or the action order.
private def rate (g : Scalar) : Nat → Scalar
  | 0 => g
  | n+1 => rate (g + increment) n

private theorem clock (w : World) (s : State) (l : List Action) :
    (play w s l).gravity = rate s.gravity (paid (play w s l) - paid s) := by
  induction l generalizing s with
  | nil =>
    change s.gravity = rate s.gravity (paid s - paid s)
    rw [Nat.sub_self];rfl
  | cons a l ih =>
    let q := (motion w).step s a
    have last : paid q ≤ paid (play w q l) := by
      have := clock_lower w q l
      unfold paid play; omega
    change (play w q l).gravity = rate s.gravity (paid (play w q l)-paid s)
    rw [ih q]
    rcases step w s a with ⟨same,eq⟩|⟨next,eq⟩
    · change paid q = _ at same
      change q.gravity = _ at eq
      rw [same,eq]
    · change paid q = _ at next
      change q.gravity = _ at eq
      rw [eq,show paid (play w q l)-paid s = paid (play w q l)-paid q+1 by omega,rate]

theorem same_time (w : World) (s : State) (l r : List Action)
    (same : (play w s l).now = (play w s r).now) :
    (play w s l).gravity = (play w s r).gravity := by
  rw [clock,clock];unfold paid;rw [same]

private theorem progress (w : World) (s : State) (l : List Action) (n : Nat)
    (old : floorAt n ≤ s.gravity.units) :
    floorAt (n + (paid (play w s l) - paid s)) ≤ (play w s l).gravity.units := by
  rw [clock]
  have growth (k : Nat) (g : Scalar) (start : floorAt n ≤ g.units) :
      floorAt (n+k) ≤ (rate g k).units := by
    clear old
    induction k generalizing n g with
    | zero => exact start
    | succ k ih =>
      rw [rate,show n+k.succ = n+1+k by omega]
      exact ih _ _ (gain _ _ start)
  exact growth _ s.gravity old

theorem nonnegative (w : World) (s : State) (l : List Action) (initial : 0 ≤ s.gravity.units) :
    0 ≤ (play w s l).gravity.units := by
  have result := progress w s l 0 (by rw [show floorAt 0 = 0 by decide];exact initial)
  apply Int.le_trans _ result
  apply Int.mul_nonneg _ (Int.ofNat_nonneg _)
  simp only [cells,Nat.reducePow];omega

theorem reached (w : World) (s : State) (l : List Action) (nonneg : 0 ≤ s.gravity.units)
    (late : here s + H ≤ here (play w s l)) :
    400 * (scale : Int) ≤ (play w s l).gravity.units := by
  have enough : 6857143 ≤ paid (play w s l) - paid s := by
    unfold here H at late
    unfold paid; omega
  have result := progress w s l 0 (by rw [show floorAt 0 = 0 by decide]; exact nonneg)
  rwa [Nat.zero_add,capped _ enough] at result

theorem stays (w : World) (s : State) (l : List Action) (high : 400 * (scale : Int) ≤ s.gravity.units) :
    400 * (scale : Int) ≤ (play w s l).gravity.units := by
  rw [← capped (6857143 + (paid (play w s l) - paid s)) (by omega)]
  exact progress w s l 6857143 (by rw [capped _ (by decide)]; exact high)

end FirstLock.Ramp
