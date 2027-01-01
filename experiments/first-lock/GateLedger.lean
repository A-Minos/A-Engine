import GateLoss

/- Match the binary64 loss accumulator in coast_entry, including
   the initial stable interval (possibly many frames) and subsequent
   ten-beat intervals. Numeric bounds need only hold for an accepting
   run: every addition then ended below one million microcells. -/
namespace FirstLock.GateLedger
open Scalar GateLoss
open Agenda (here)
open CoastWave (rate)
open OrbitEntry (minimum)
open RowBudget (price price_floor exact_count unit)
open TurnTravel (ordered)

variable {root : State} {t n i j : Nat} {g a b : Scalar}

def block (a g : Scalar) (n : Nat) := a+int n*((2-minimum g 63)*1000000+frac 5001 10000)

private theorem price_eq (pos : 0 ≤ g.units) (open' : minimum g 63 < skip) :
    price 2 g 63 = (2-minimum g 63)*1000000+frac 5001 10000 ∧
    2*cost g+scale ≤ 200000*(price 2 g 63).units := by
  have bound : g.units ≤ 21*(scale:Int) := Int.le_trans (Int.le_of_lt (cool open')) (by decide)
  have small : (minimum g 63).units < 2*(scale:Int) := Int.lt_of_lt_of_le open' (by decide)
  have paid : 0 < cost g := by simp only [cost,RowBudget.fee,scale,Nat.reducePow] at small ⊢;omega
  have lower := price_floor (m:=2) (i:=63) (by decide) (by decide) ⟨pos,bound⟩ paid
  refine ⟨?_,lower⟩
  have positive : 0 < (price 2 g 63).units := by
    change 2*cost g+scale ≤ 200000*(price 2 g 63).units at lower;omega
  unfold price at positive ⊢;dsimp only at positive ⊢;split at positive
  · rename_i h;rw [if_pos h];rfl
  · rw [unit_zero] at positive;omega

theorem add (pos : 0 ≤ g.units) (open' : minimum g 63 < skip)
    (count : 0 < n ∧ n < 2^32) (start : 0 ≤ a.units)
    (accepted : block a g n < 1000000) :
    (n:Int)*cost g ≤ 100000*((block a g n).units-a.units) := by
  obtain ⟨eq,lower⟩ := price_eq pos open'
  let x := price 2 g 63
  let y := int n*x
  have zero : 0 ≤ cost g := Int.le_max_left ..
  have nonneg : 0 ≤ x.units := by dsimp only [x];omega
  have raw : 0 ≤ (int n).units*x.units := by
    rw [exact_count count.2];exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by decide)) nonneg
  have yPos : 0 ≤ y.units := TurnTravel.mul_nonneg
    (by rw [exact_count count.2];exact Int.mul_nonneg (by omega) (by decide)) nonneg
  rw [block,←eq] at accepted ⊢
  have small : a.units+y.units < 1000000*(scale:Int) := by
    apply Int.lt_of_not_ge;intro high
    have big : (1000000:Scalar).units ≤ (a+y).units :=
      Int.le_trans (by decide : (1000000:Scalar).units ≤ (round (1000000*scale) 1).units) (ordered high (by decide))
    exact Int.not_le.mpr accepted big
  have cap : ((int n).units*x.units).natAbs < 2^1106*scale := by
    apply Nat.lt_of_not_ge;intro large
    have high := Int.ofNat_le.mpr large
    rw [Int.natAbs_of_nonneg raw] at high
    have huge : 1000000*(scale:Int) ≤ y.units :=
      Int.le_trans (by decide : 1000000*(scale:Int) ≤ (round (↑(2^1106*scale:Nat)) scale).units)
        (ordered high (by decide))
    omega
  have prod := precision _ _ (by decide) cap
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [exact_count count.2,Int.mul_right_comm] at prod
  have sum := precision (a.units+y.units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at small ⊢;omega)
  change _ ≤ (a+y).units*1 ∧ (a+y).units*1 ≤ _ at sum
  have scaled := Int.mul_le_mul_of_nonneg_left lower (Int.ofNat_nonneg n)
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 2,Int.mul_left_comm (n:Int) 200000] at scaled
  change (n:Int)*cost g ≤ 100000*((a+y).units-a.units)
  dsimp only [x] at prod
  simp only [scale,quantum,Nat.reducePow] at prod sum scaled ⊢;omega

def spent (root : State) : Nat → Int
  | 0 => 0
  | t+1 => spent root t+cost (rate root t)

theorem mono (root : State) (le : i ≤ j) : spent root i ≤ spent root j := by
  induction le with
  | refl => exact Int.le_refl _
  | @step j _ ih =>
    have nonneg : 0 ≤ cost (rate root j) := Int.le_max_left ..
    rw [spent];omega

theorem same_rate (steady : (here root+t+n-1)/10 ≤ max ((here root+t)/10) 7200)
    (early : i < n) : rate root (t+i) = rate root t := by
  unfold rate OrbitSchedule.rateAt
  rw [show (here root+(t+i))/10-max (here root/10) 7200 =
      (here root+t)/10-max (here root/10) 7200 by omega]

theorem group_cost (steady : (here root+t+n-1)/10 ≤ max ((here root+t)/10) 7200) :
    spent root (t+n) = spent root t+(n:Int)*cost (rate root t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,spent,ih (by omega),same_rate steady (Nat.lt_succ_self _),
      Int.ofNat_succ,Int.add_mul,Int.one_mul];omega

theorem interval (frame : (here root+t)%10+n ≤ 10) :
    spent root (t+n) = spent root t+(n:Int)*cost (rate root t) := group_cost (by omega)

-- A record of the constant-rate groups actually charged before the
-- deadline or the first closed probe. The frame inequality checks the
-- last *departure* in each group, not the possibly risen endpoint.
inductive Ledger (root : State) : Nat → Scalar → Prop where
  | start : Ledger root 0 0
  | push {t n a b} (prev : Ledger root t a) (length : 0 < n)
      (steady : (here root+t+n-1)/10 ≤ max ((here root+t)/10) 7200)
      (enabled : minimum (rate root t) 63 < skip)
      (sum : b = block a (rate root t) n) (accepted : b < 1000000) :
      Ledger root (t+n) b

theorem Ledger.paid (pos : 0 ≤ root.gravity.units) (run : Ledger root t a) :
    spent root t ≤ 100000*a.units := by
  induction run with
  | start => simp only [spent,unit_zero];omega
  | @push t n a b _ length steady enabled sum accepted ih =>
    subst b
    have before := mono root (Nat.zero_le t)
    rw [spent] at before
    have due := add (positive pos t) enabled ⟨length,by omega⟩ (by omega) accepted
    rw [group_cost steady];omega

theorem Ledger.opened (run : Ledger root t a) (early : i < t) : minimum (rate root i) 63 < skip := by
  induction run with
  | start => omega
  | @push t n _ _ _ _ steady enabled _ _ ih =>
    by_cases old : i < t
    · exact ih old
    have eq := same_rate steady (show i-t < n by omega)
    rw [show t+(i-t) = i by omega] at eq;rw [eq];exact enabled

-- Remaining beats through the current constant-gravity interval.
-- Only the initial span can exceed a frame.
def remaining (root : State) (t : Nat) :=
  (max ((here root+t)/10) 7200+1)*10-(here root+t)

theorem launch (aligned : root.now.val%5 = 0) :
    remaining root 0 = RowBudget.stable root ∧ rate root 0 = root.gravity := by
  constructor
  · simp only [remaining,RowBudget.stable,here];omega
  · unfold rate OrbitSchedule.rateAt
    rw [show (here root+0)/10-max (here root/10) 7200 = 0 by omega];rfl

-- One iteration of the runtime loop, with its actual n = min(frame,
-- deadline-beat). The rate update is used only if another departure
-- remains. No per-beat binary additions have been substituted.
theorem Ledger.frame {deadline : Nat} (run : Ledger root t a) (early : t < deadline)
    (enabled : minimum (rate root t) 63 < skip)
    (length : n = min (remaining root t) (deadline-t))
    (sum : b = block a (rate root t) n) (accepted : b < 1000000) :
    Ledger root (t+n) b ∧ t < t+n ∧ t+n ≤ deadline ∧
      (t+n < deadline → remaining root (t+n) = 10 ∧ rate root (t+n) = rate root t+increment) := by
  unfold remaining at length
  refine ⟨.push run (by omega) (by omega) enabled sum accepted,by omega,by omega,?_⟩
  intro more
  have full : here root+(t+n) = (max ((here root+t)/10) 7200+1)*10 := by omega
  constructor
  · unfold remaining;omega
  · unfold rate OrbitSchedule.rateAt
    rw [show (here root+(t+n))/10-max (here root/10) 7200 =
      ((here root+t)/10-max (here root/10) 7200)+1 by omega];rfl

end FirstLock.GateLedger
