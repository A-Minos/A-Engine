import PhaseCell

/- The grid guard concerns the first probe, not the total distance.
   A long fall can have a final non-grid step. At 10G even the first
   probe may be just short of one cell after subtracting two clocks. -/
namespace FirstLock.Phase
open Scalar Micro Dominance TurnTravel

def nearRate (g : Scalar) :=
  let raw := g * 100000
  (raw-int (nearest raw)).units.natAbs ≤ (frac 1 10000).units.natAbs

def Rate (g : Scalar) := 0 ≤ g.units ∧ (10 ≤ g ∨ nearRate g)

-- Units of error are 2^-36 cells. All bounds account for rounding
-- the individual products and sums, not a fused expression.
private def Band (x : Scalar) (m : Int) (e : Nat) :=
  m*scale-e*(1000000:Int)*fine ≤ 1000000*x.units ∧ 1000000*x.units ≤ m*scale+e*(1000000:Int)*fine

private def Span (dt : Scalar) (n : Nat) :=
  1 ≤ n ∧ n ≤ 10 ∧
  (n:Int)*scale-fine ≤ 10*dt.units ∧ 10*dt.units ≤ (n:Int)*scale+fine ∧
  Band (frac 1 2*dt) (50000*n) 1

set_option maxHeartbeats 1500000 in
private theorem span (s : State) (d : Fin 10) (align : s.now.val%5 = 0) (legal : legalCut s d) :
    Span (duration s d) (d.val+1) := by
  have all : ∀ i j : Fin 11, i.val < j.val →
      Span (frac (j.val*5) 50 - frac (i.val*5) 50) (j.val-i.val) := by
    unfold Span Band;decide
  have limit := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  unfold endTick at limit
  let i : Fin 11 := ⟨s.now.val%50/5,by omega⟩
  let j : Fin 11 := ⟨i.val+d.val+1,by dsimp only [i];omega⟩
  have fit := all i j (by dsimp only [j];omega)
  have a : endTick s d - s.now.val + s.now.val%50 = j.val*5 := by dsimp only [endTick,j,i];omega
  have b : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have c : j.val-i.val = d.val+1 := by dsimp only [j];omega
  rw [c] at fit
  rw [duration];dsimp only;rw [a,b];exact fit

variable {g x y dt : Scalar} {n k : Nat} {m : Int}

private theorem raw (low : 0 ≤ g.units) (high : g < 10) (near : nearRate g) :
    ∃ j : Int, j*scale-8*(1000000:Int)*fine ≤ 100000*g.units ∧
      100000*g.units ≤ j*scale+8*(1000000:Int)*fine := by
  let z := g*100000
  change g.units < (10:Scalar).units at high
  rw [show (10:Scalar).units = 10*(scale:Int) by decide] at high
  have eq : z = round (g.units*(100000*(scale:Int))) scale := by
    change round (g.units*(100000:Scalar).units) _ = _
    rw [show (100000:Scalar).units = 100000*(scale:Int) by decide]
  let a := 100000*g.units
  have fit := round_interval (g.units*(100000*(scale:Int))) scale (a/quantum) (a/quantum+1) (by decide)
  have precise : a-(quantum:Int) ≤ z.units ∧ z.units ≤ a+quantum := by
    rw [eq];simp only [a,quantum,scale,Nat.reducePow] at fit high ⊢;omega
  have h := residual z (by simp only [a,quantum,scale,Nat.reducePow] at high precise ⊢;omega)
  change (z-int (nearest z)).units.natAbs ≤ _ at near
  have tol : (frac 1 10000).units.natAbs*100000 ≤ 100000*7*fine*1000000 := by decide
  refine ⟨nearest z,?_⟩
  simp only [a,quantum,scale,fine,Nat.reducePow] at h precise tol ⊢;omega

private theorem base (time : Span dt n) (low : 0 ≤ g.units) (high : g < 10)
    (near : nearRate g) : (g*dt).units.natAbs ≤ 11*scale ∧ ∃ j, Band (g*dt) j 82 := by
  obtain ⟨j,l,u⟩ := raw low high near
  obtain ⟨_,nk,dl,du,_⟩ := time
  change g.units < (10:Scalar).units at high
  rw [show (10:Scalar).units = 10*(scale:Int) by decide] at high
  have a := Int.mul_le_mul_of_nonneg_right dl low
  have b := Int.mul_le_mul_of_nonneg_right du low
  rw [Int.sub_mul,Int.mul_right_comm (n:Int),Int.mul_assoc 10] at a
  rw [Int.add_mul,Int.mul_right_comm (n:Int),Int.mul_assoc 10] at b
  have c := Int.mul_le_mul_of_nonneg_left l (Int.ofNat_nonneg n)
  have d := Int.mul_le_mul_of_nonneg_left u (Int.ofNat_nonneg n)
  rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc (n:Int) 100000,Int.mul_comm (n:Int) 100000,
      Int.mul_assoc 100000] at c
  rw [Int.mul_add,← Int.mul_assoc (n:Int) j,← Int.mul_assoc (n:Int) 100000,Int.mul_comm (n:Int) 100000,
      Int.mul_assoc 100000] at d
  have e := Int.mul_le_mul_of_nonneg_left low (Int.ofNat_nonneg n)
  have f := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt high) (Int.ofNat_nonneg n)
  have fit := accurate (g.units*dt.units) scale (by decide)
    (by rw [Int.mul_comm];simp only [fine,scale,Nat.reducePow] at a b e f high ⊢;omega)
  change _ ≤ (g*dt).units*scale ∧ (g*dt).units*scale ≤ _ at fit
  rw [Int.mul_comm g.units dt.units] at fit
  refine ⟨?_,(n:Int)*j,?_⟩ <;>
    simp only [Band,fine,scale,Nat.reducePow] at a b c d e f fit high ⊢ <;> omega

private theorem multiple (mag : x.units.natAbs ≤ 11*scale) {e : Nat}
    (near : Band x m e) (max : k ≤ 41) :
    Band (x*int k) (m*k) (e*41+1) := by
  obtain ⟨lo,hi⟩ := near
  have a := Int.mul_le_mul_of_nonneg_right lo (Int.ofNat_nonneg k)
  have b := Int.mul_le_mul_of_nonneg_right hi (Int.ofNat_nonneg k)
  rw [Int.sub_mul,Int.mul_right_comm m,Int.mul_assoc 1000000] at a
  rw [Int.add_mul,Int.mul_right_comm m,Int.mul_assoc 1000000] at b
  have size := Int.mul_le_mul_of_nonneg_left (show (k:Int) ≤ 41 by omega) (Int.ofNat_nonneg e)
  have l := Int.mul_le_mul_of_nonneg_right (show -(11*(scale:Int)) ≤ x.units by omega) (Int.ofNat_nonneg k)
  have u := Int.mul_le_mul_of_nonneg_right (show x.units ≤ 11*(scale:Int) by omega) (Int.ofNat_nonneg k)
  have eq : x*int k = round (x.units*k*scale) scale := by
    change round (x.units*(int k).units) _ = _
    rw [integral _ (by omega) (by omega),Int.mul_assoc]
  rw [Int.mul_right_comm _ (fine:Int),Int.mul_right_comm (e:Int)] at a b
  have fit := accurate (x.units*k*scale) scale (by decide)
    (by simp only [scale,Nat.reducePow] at l u ⊢;omega)
  rw [← eq] at fit
  simp only [Band,fine,scale,Nat.reducePow,Int.ofNat_add,Int.ofNat_mul] at a b fit size ⊢;omega

private def Start (x : Scalar) :=
  (scale:Int)-fine ≤ x.units ∨ ∃ j, Band x j 3363

private theorem almost (a : Int) (h : (scale:Int)-fine ≤ a) :
    (scale:Int)-fine ≤ (round a 1).units :=
  Int.le_trans (by decide) (round_le (by decide) h (by decide : 0 < 1))

private theorem fast (time : Span dt n) (h : 10 ≤ g) : (scale:Int)-fine ≤ (g*dt).units := by
  change (10:Scalar).units ≤ g.units at h
  rw [show (10:Scalar).units = 10*(scale:Int) by decide] at h
  obtain ⟨p,_,lo,_⟩ := time
  have ok := Int.mul_le_mul_of_nonneg_right h
    (show 0 ≤ dt.units by simp only [fine,scale,Nat.reducePow] at lo;omega)
  have below : ((scale:Int)-fine)*scale ≤ g.units*dt.units := by
    simp only [fine,scale,Nat.reducePow] at ok lo ⊢;omega
  exact Int.le_trans (by decide) (round_le (by decide) below (by decide : 0 < scale))

private theorem soft (time : Span dt n) (rate : Rate g) (sdf : Sdf x) :
    Start (g*dt) ∧ Start (g*dt*x) ∧ Start (frac 5 100*x) ∧ Start (400*dt) := by
  obtain ⟨k,lo,hi,rfl⟩ := sdf
  have slow := multiple (by decide : (frac 5 100).units.natAbs ≤ 11*scale)
    (by unfold Band;decide : Band (frac 5 100) 50000 82) hi
  have full : Start (400*dt) :=
    .inl (fast time (by decide))
  refine ⟨?_,?_,.inr ⟨_,slow⟩,full⟩
  · by_cases eq : 10 ≤ g
    · exact .inl (fast time eq)
    obtain ⟨_,j,b⟩ := base time rate.1 (Int.lt_of_not_ge eq) (rate.2.resolve_left eq)
    exact .inr ⟨j,by simp only [Band,fine,Nat.reducePow] at b ⊢;omega⟩
  · by_cases high : 10 ≤ g
    · have b := fast time high
      have s : (scale:Int) ≤ (int k).units := by
        rw [integral _ (by omega) (by omega)]
        simp only [scale,Nat.reducePow];omega
      have top := Int.mul_le_mul_of_nonneg_left s (Int.le_trans (by decide) b)
      have lower := Int.le_trans (Int.mul_le_mul_of_nonneg_right b (by decide : (0:Int) ≤ scale)) top
      left
      have ok := round_le (by decide) lower (by decide : 0 < scale)
      exact Int.le_trans (by decide) ok
    · obtain ⟨mag,j,b⟩ := base time rate.1 (Int.lt_of_not_ge high) (rate.2.resolve_left high)
      have hit := multiple mag b hi
      right;exact ⟨j*k,hit⟩

def First (x : Scalar) := x < 1 → 0 < x → ∃ m, Close x m 15

private theorem plus (h : Start x) (time : Span dt n) (turns : k ≤ 33) :
    First (x + frac 1 2*dt*int k) := by
  let z := frac 1 2*dt
  let extra := z*int k
  obtain ⟨p,u,_,_,t⟩ := time
  have mag : z.units.natAbs ≤ 11*scale := by
    simp only [z,Band,scale,fine,Nat.reducePow] at t ⊢;omega
  have nonneg : 0 ≤ extra.units := by
    have zz : 0 ≤ z.units := by
      simp only [z,Band,scale,fine,Nat.reducePow] at t ⊢;omega
    have kk : 0 ≤ (int k).units := by
      rw [integral _ (by omega) (by omega)];exact Int.mul_nonneg (by omega) (by decide)
    have prod := Int.mul_nonneg zz kk
    change 0 ≤ (round (z.units*(int k).units) scale).units
    rw [round_value,if_neg (by omega)];omega
  have boost := multiple mag t (by omega : k ≤ 41)
  change Band extra (50000*n*k) 42 at boost
  change First (x+extra)
  intro small pos
  change (x+extra).units < (1:Scalar).units at small
  rw [unit_one] at small
  change (0:Scalar).units < (x+extra).units at pos
  rw [unit_zero] at pos
  by_cases large : (scale:Int)-fine ≤ x.units
  · have lower : (scale:Int)-fine ≤ (x+extra).units := almost _ (by omega)
    exact ⟨1000000,by simp only [Close,scale,fine,Nat.reducePow] at small lower ⊢;omega⟩
  have fit : (x.units+extra.units).natAbs < 2^1090*1 := by
    have l : 0 ≤ x.units+extra.units := by
      apply Int.not_lt.mp;intro neg
      change 0 < (round (x.units+extra.units) 1).units at pos
      rw [round_value,if_pos neg] at pos;omega
    have uk := Int.mul_le_mul_of_nonneg_right (show (50000:Int)*n ≤ 500000 by omega)
      (Int.ofNat_nonneg k)
    simp only [Band,scale,fine,Nat.reducePow] at large boost ⊢;omega
  have sum := accurate (x.units+extra.units) 1 (by decide) fit
  change _ ≤ (x+extra).units*1 ∧ (x+extra).units*1 ≤ _ at sum
  obtain ⟨j,b⟩ := h.resolve_left large
  exact ⟨j+50000*n*k,by simp only [Band,Close,scale,fine,Nat.reducePow] at sum b boost ⊢;omega⟩

theorem first (w : World) (s : State) (d : Fin 10) (forced : Bool)
    (rate : Rate s.gravity) (sdf : Sdf w.handling.sdf)
    (align : s.now.val%5 = 0) (legal : legalCut s d) :
    First (fallDistance w s (duration s d) forced) := by
  have time := span s d align legal
  obtain ⟨base',fast',slow,infinite⟩ := soft time rate sdf
  unfold fallDistance;dsimp only
  apply plus _ time (by omega)
  split
  · exact .inl (by decide)
  · split
    · exact base'
    · split
      · exact infinite
      · split
        · exact slow
        · exact fast'

end FirstLock.Phase
