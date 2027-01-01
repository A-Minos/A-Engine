import DeclinePrice

/- Optimal *upper* rate of full-charge loss, followed by a necessary
   crossing time. Neither the maximizing cut nor its repetition has to
   fit an actual clock, and no return path is assumed. -/
namespace FirstLock.DeclineBound
open Scalar DeclinePrice
open Aperture (residue distance)
open OrbitEntry (rows Flight)
open BoundaryFlight.Stride (cell cell_range)

variable {g : Scalar} {t n i j : Nat} {a p y k : Int}
  {w : World} {s : State} {b : Body} {d : Fin 10}

-- scan g i compares lengths one through i+1. Keep the earlier
-- candidate at equality, as in the integer cross products in Rust.
def scan (g : Scalar) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let w := scan g i
    if upper g (i+2)*w > upper g w*(↑(i+2:Nat):Int) then i+2 else w

def width (g : Scalar) := scan g 9

private theorem ratio (order : upper g i*j ≤ upper g j*i)
    (rise : upper g j*n < upper g n*j) (pos : 0 < j) : upper g i*n ≤ upper g n*i := by
  have a := Int.mul_le_mul_of_nonneg_right order (Int.ofNat_nonneg n)
  have b := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt rise) (Int.ofNat_nonneg i)
  rw [Int.mul_right_comm,Int.mul_right_comm (upper g j)] at a
  rw [Int.mul_right_comm (upper g n)] at b
  apply Int.not_lt.mp;intro bad
  exact Int.not_le.mpr (Int.mul_lt_mul_of_pos_right bad (show 0 < (j:Int) by omega)) (Int.le_trans a b)

private theorem best (g : Scalar) (i : Nat) :
    1 ≤ scan g i ∧ scan g i ≤ i+1 ∧
    ∀ n, 1 ≤ n → n ≤ i+1 → upper g n*scan g i ≤ upper g (scan g i)*n := by
  induction i with
  | zero =>
    refine ⟨Nat.le_refl _,Nat.le_refl _,fun n a b => ?_⟩
    rw [show n = 1 by omega,scan];exact Int.le_refl _
  | succ i ih =>
    obtain ⟨lo,hi,old⟩ := ih
    rw [scan];dsimp only;split
    · rename_i rise
      refine ⟨by omega,by omega,fun n a b => ?_⟩
      by_cases last : n = i+2
      · rw [last];exact Int.le_refl _
      · exact ratio (old n a (by omega)) rise lo
    · rename_i keep
      refine ⟨lo,by omega,fun n a b => ?_⟩
      by_cases last : n = i+2
      · rw [last];exact Int.not_lt.mp keep
      · exact old n a (by omega)

theorem maximum (g : Scalar) :
    1 ≤ width g ∧ width g ≤ 10 ∧
    ∀ n, 1 ≤ n → n ≤ 10 → upper g n*width g ≤ upper g (width g)*n := best g 9

-- The initial cell of an exact .05 multiple has residue 50000, not
-- zero. If one effective flight must already pass its small residue,
-- the next opportunity is a whole lane later.
def target (g : Scalar) (a : Int) :=
  let r := residue a
  if r < lower g 1 ∧ a > r then r+50000 else r

def crossing (g : Scalar) (a : Int) := target g a*width g/upper g (width g)+1

theorem target_range (a : Int) (start : 1 ≤ a) (g : Scalar) :
    1 ≤ target g a ∧ target g a ≤ 100000 ∧ target g a ≤ a ∧ (target g a-a)%50000 = 0 := by
  dsimp only [target,residue];split <;> omega

theorem arithmetic (active : Enabled g) (start : 1 ≤ a) :
    0 < upper g (width g) ∧ 0 ≤ target g a*width g ∧ target g a*width g ≤ 1000000 ∧
      ∀ n, 1 ≤ n → n ≤ 10 → 0 ≤ upper g n*width g ∧ upper g n*width g ≤ 35000000 := by
  obtain ⟨lo,hi,_⟩ := maximum g
  obtain ⟨pos,small,_,_⟩ := target_range a start g
  have min := least active ⟨lo,hi⟩
  have order := (accuracy active.1 hi).2.2
  have := active.2.1
  refine ⟨by omega,Int.mul_nonneg (by omega) (by omega),?_,fun n _ fit => ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right small (Int.ofNat_nonneg (width g));omega
  · have bound := (accuracy active.1 fit).2.2
    have := Int.mul_le_mul_of_nonneg_right bound.2.2.1 (Int.ofNat_nonneg (width g))
    exact ⟨Int.mul_nonneg (by omega) (by omega),by omega⟩

private theorem budget (active : Enabled g) (start : 1 ≤ a) (early : (t:Int) < crossing g a) :
    upper g (width g)*t ≤ target g a*width g := by
  have pos := (arithmetic active start).1
  unfold crossing at early
  rw [Int.mul_comm];exact (Int.le_ediv_iff_mul_le pos).mp (by omega)

-- Keep the total rounded loss *before* nudges. Equality with the
-- target is allowed: a nudge at this point changes no prior row count
-- and the next effective flight must take us strictly over budget.
def Credit (g : Scalar) (a : Int) (t : Nat) (p : Int) :=
  ∃ u : Int, 0 ≤ u ∧ u*width g ≤ upper g (width g)*t ∧
    (u = 0 → p = a) ∧ (0 < u → lower g 1 ≤ u) ∧
    (u < target g a → (p+u-a)%50000 = 0)

theorem start (g : Scalar) (a : Int) : Credit g a 0 a := by
  refine ⟨0,by omega,by simp,fun _ => rfl,by omega,?_⟩;simp

theorem Credit.idle (h : Credit g a t p) (active : Enabled g) (initial : 1 ≤ a) (n : Nat) :
    Credit g a (t+n) p := by
  obtain ⟨u,lo,cost,rest⟩ := h
  exact ⟨u,lo,Int.le_trans cost (Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.le_of_lt (arithmetic active initial).1)),rest⟩

-- If a higher lane was needed, the very first positive payment is
-- strictly larger than the original residue. Before the threshold a
-- nonzero remainder therefore has a unique representative in 1..49999.
theorem Credit.pay (h : Credit g a t p) (active : Enabled g) (initial : 1 ≤ a)
    (span : 1 ≤ n ∧ n ≤ 10)
    (loss : lower g n ≤ k ∧ k ≤ upper g n) (positive : 1 ≤ p)
    (step : ∃ r : Int, 0 ≤ r ∧ r < 1000000 ∧ y = max 1 r ∧ (r-p+k)%50000 = 0) :
    ((↑(t+n:Nat):Int) < crossing g a → k ≤ p) ∧ Credit g a (t+n) y := by
  obtain ⟨u,lo,prior,zero,used,phase⟩ := h
  obtain ⟨w,_,rate⟩ := maximum g
  have floor := least active span
  have positiveLoss := active.2.1
  have hold := Int.le_trans (Int.mul_le_mul_of_nonneg_right loss.2 (Int.ofNat_nonneg (width g)))
    (rate n span.1 span.2)
  have cost : (u+k)*width g ≤ upper g (width g)*(↑(t+n:Nat):Int) := by
    rw [Int.add_mul,Int.ofNat_add,Int.mul_add];omega
  have residual := target_range a initial g
  refine ⟨?_,u+k,by omega,cost,by omega,by omega,?_⟩
  · intro early
    have room : u+k ≤ target g a := by
      have enough := Int.le_trans cost (budget active initial early)
      apply Int.not_lt.mp;intro bad
      exact Int.not_le.mpr (Int.mul_lt_mul_of_pos_right bad (show 0 < (width g:Int) by omega)) enough
    by_cases fresh : u = 0
    · have := zero fresh;omega
    · have := used (by omega)
      have same := phase (by omega)
      have near : target g a-u < 50000 := by dsimp only [target,residue];split <;> omega
      omega
  intro still
  have same := phase (by omega)
  have narrow : target g a-(u+k) < 50000 := by dsimp only [target,residue];split <;> omega
  obtain ⟨r,_,_,eq,step⟩ := step
  have nonzero : r ≠ 0 := by omega
  omega

theorem Credit.flight (h : Credit s.gravity a t (cell s.body)) (active : Enabled s.gravity)
    (initial : 1 ≤ a)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : Flight w s.body b (distance w s d)) :
    Credit s.gravity a (t+(d.val+1)) (cell b) ∧
    ((↑(t+(d.val+1):Nat):Int) < crossing s.gravity a → s.body.turns.val = 63 →
      rows s.body b = (d.val+1:Int)*2) := by
  obtain ⟨loss,lo,hi,rem⟩ := payment active.1 aligned legal plain fly
  dsimp only at rem
  have range := cell_range s.body
  have carry := h.pay (y:=cell b) active initial (by omega) ⟨lo,hi⟩ range.1
    ⟨_,rem.1,rem.2.1,rem.2.2,by unfold SwingDrift.rebate;omega⟩
  refine ⟨carry.2,fun early full => ?_⟩
  have paid := carry.1 early
  have pos := active.2.1
  have floor := least (n:=d.val+1) active (by omega)
  rw [SwingDrift.rebate,full,show 33-((63-30:Nat):Int) = 0 by decide,Int.mul_zero,Int.zero_mul] at rem
  omega

-- .15 starts on the top of a lane. The second restore rounds to
-- 500001 and passes its first lane on every positive cut. Its fastest
-- ratio is eleven microcells over two beats, not five per beat.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let a := {OrbitEntry.opening.body with y:=frac 1715 100}
    let b := {OrbitEntry.opening.body with y:=frac 17500000500000002 1000000000000000}
    let slow := frac 34999 10000
    let fast := frac 3499946 1000000
    let h := {a with y:=frac 17000010 1000000,turns:=63,total:=31}
    let w : World := ⟨[],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let s := {OrbitEntry.opening with body:=h,now:=0,gravity:=slow}
    let first := gravity w s 0
    let second := gravity w first 0
    Enabled slow ∧ Enabled fast ∧ cell a = 150000 ∧ cell b = 500001 ∧
      target slow (cell a) = 50000 ∧ target fast (cell b) = 50001 ∧
      width slow = 1 ∧ width fast = 2 ∧ upper fast 2 = 11 ∧
      crossing slow (cell a) = 5001 ∧ crossing fast (cell b) = 9092 ∧
      crossing slow (cell h) = 2 ∧ rows h first.body = 2 ∧ cell first.body = 1 ∧
      rows first.body second.body = 1 := by
  dsimp only [Enabled,Gravity];decide

set_option maxRecDepth 4096 in
theorem half_cells :
    let g := frac 3499955 1000000
    let h := frac 3499885 1000000
    Enabled g ∧ lower g 1 = 4 ∧ upper g 1 = 5 ∧ crossing g 50000 = 10001 ∧
    Enabled h ∧ lower h 1 = 11 ∧ upper h 1 = 12 ∧ crossing h 50000 = 4167 := by
  dsimp only [Enabled,Gravity];decide

end FirstLock.DeclineBound
