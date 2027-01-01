import SwingEntry

/- Long-window two-gate screen. Work in 1/100000 microcells times the
   binary64 scale. A physical cut pays one final rounding, while the
   available per-beat charge includes the full .5001 allowance. -/
namespace FirstLock.GateLoss
open Scalar Aperture Dominance
open Agenda (here)
open OrbitEntry (minimum rows Flight)
open CoastWave (rate)
open BoundaryFlight.Stride (Grid cell cell_range sharp)
open RowBudget (unit fee)

variable {w : World} {root s : State} {b : Body} {d : Fin 10} {g x : Scalar}
  {n i j t : Nat}

def skip := (2:Scalar)-frac 149999 100000/1000000

def charge (turns : Nat) : Int := (63-(turns:Int))*50000

def cost (g : Scalar) := fee 2 g 63

-- The last door launches on a normalized grid. A 1.49999 microcell
-- slack is too small for a one-row crossing even from cell one.
-- Evaluate the real binary probe on each possible absolute row.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem last_cell {r : Int} (range : -2 ≤ r ∧ r ≤ 41) :
    (r+1)*1000000 ≤ OrbitSchedule.projected r 1 skip := by
  have all : ∀ i : Fin 44, let z := (i.val:Int)-2; (z+1)*1000000 ≤ OrbitSchedule.projected z 1 skip := by decide
  have cast := Int.toNat_of_nonneg (show 0 ≤ r+2 by omega)
  have step := all ⟨(r+2).toNat,by omega⟩
  dsimp only at step;rw [show ((r+2).toNat:Int)-2 = r by omega] at step;exact step

theorem gate_open (v : Reach.Valid w s.body) (grid : Grid s.body) (on' : s.done = false)
    (legal : legalCut s d) (aligned : s.now.val%5 = 0) (plain : s.soft = false)
    (pos : 0 ≤ s.gravity.units) (full : s.body.turns.val = 63)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece) (next : Grid (gravity w s d).body)
    (single : rows s.body (gravity w s d).body = 1) : minimum s.gravity 63 < skip := by
  apply Int.lt_of_not_ge;intro closed
  have least := RowBudget.least (w:=w) aligned legal plain pos
  rw [full] at least
  have fast : skip ≤ distance w s d := Int.le_trans closed least
  have active := TurnTravel.regular_active v.free (interior_regular _ grid.inside)
  have range : -2 ≤ s.body.pose.row ∧ s.body.pose.row ≤ 41 := by
    have := clear_y _ _ v.free;simp only [Pose.row,Kind.origin];split <;> omega
  have top := TurnTravel.room _ v.free
  have small : (distance w s d).floor ≤ 40 := by
    change (distance w s d).units/(scale:Int) ≤ 40
    simp only [scale,Nat.reducePow] at fit ⊢;omega
  have phase := cell_range s.body
  have above := OrbitSchedule.ordered_height active (show 1 ≤ skip by decide)
    ⟨Int.le_refl _,phase.1,phase.2⟩ small fast
  have eq := OrbitSchedule.exact_height active on' legal one fit next kind
  dsimp only at eq
  rw [single] at eq
  have := cell_range (gravity w s d).body
  have := last_cell range
  omega

-- From the threshold onward, monotonicity of the underlying clock
-- keeps every fully charged one-row entrance closed. Clamp only for
-- the monotonicity proof: 400G is far above the closing rate.
private theorem update (root : State) (t : Nat) :
    rate root (t+1) = rate root t ∨ rate root (t+1) = rate root t+increment := by
  let base := max (here root/10) 7200
  let f := fun i => (here root+i)/10-base
  have step : f (t+1) = f t ∨ f (t+1) = f t+1 := by dsimp only [f,base];omega
  unfold rate OrbitSchedule.rateAt
  dsimp only [f,base] at step
  rcases step with eq|eq
  · left;rw [eq]
  · right;rw [eq];rfl

theorem positive (initial : 0 ≤ root.gravity.units) (t : Nat) : 0 ≤ (rate root t).units := by
  induction t with
  | zero =>
    unfold rate OrbitSchedule.rateAt
    rw [show (here root+0)/10-max (here root/10) 7200 = 0 by omega];exact initial
  | succ t ih =>
    have up := BoundaryFlight.Stride.rising (s:={root with gravity:=rate root t})
      (q:={root with gravity:=rate root (t+1)}) (update root t) ih
    dsimp only at up
    have : 0 ≤ 400*(scale:Int) := by decide
    omega

theorem later (initial : 0 ≤ root.gravity.units) (order : i ≤ j)
    (closed : skip ≤ minimum (rate root i) 63) : skip ≤ minimum (rate root j) 63 := by
  induction order with
  | refl => exact closed
  | @step t _ ih =>
    have pos := positive initial t
    have up := BoundaryFlight.Stride.rising (s:={root with gravity:=rate root t})
      (q:={root with gravity:=rate root (t+1)}) (update root t) pos
    dsimp only at up
    by_cases low : (rate root t).units ≤ 400*(scale:Int)
    · have ge : rate root t ≤ rate root (t+1) := by
        change (rate root t).units ≤ (rate root (t+1)).units;omega
      have h := RowBudget.probe_mono (i:=63) (j:=63) pos ge (Nat.le_refl _) (by decide)
      exact Int.le_trans ih h
    · have step : (4:Scalar) ≤ rate root (t+1) :=
        Int.le_trans (by decide : (4:Scalar).units ≤ 400*(scale:Int)) (by omega)
      exact Int.le_trans (by decide : skip ≤ minimum 4 63)
        (RowBudget.probe_mono (i:=63) (j:=63) (by decide) step (Nat.le_refl _) (by decide))

theorem cool (enabled : minimum g 63 < skip) : g < frac 7 2 := by
  apply Int.lt_of_not_ge;intro over
  have closed := RowBudget.probe_mono (g:=frac 7 2) (h:=g) (i:=63) (j:=63) (by decide) over
    (Nat.le_refl _) (by decide)
  exact Int.not_le.mpr enabled (Int.le_trans (by decide : skip ≤ minimum (frac 7 2) 63) closed)

-- Compare the full-charge shortest probe against this real unsplit
-- cut. Missing turns are paid separately, not rounded per virtual beat.
theorem payment (pos : 0 ≤ s.gravity.units) (small : s.gravity < frac 7 2)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (charged : 30 ≤ s.body.turns.val) (fly : Flight w s.body b (distance w s d)) :
    ((d.val+1:Int)*2000000-CoastLine.displacement s.body b)*unit ≤
      (d.val+1:Int)*cost s.gravity+((d.val+1:Int)*charge s.body.turns.val)*unit := by
  have cap : s.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt small) (by decide)
  have whole := OrbitEntry.probe_error (i:=63) (g:=s.gravity) (by decide) ⟨pos,cap⟩
  have actual := OrbitEntry.travel_error (w:=w) aligned legal plain ⟨pos,cap⟩
  let n := (d.val+1:Int)
  let c := ((s.body.turns.val-30:Nat):Int)
  have high : 100000000000*(20*(minimum s.gravity 63).units-(2*s.gravity.units+33*scale)) ≤
      3*(scale:Int) := by
    rw [show ((↑(63-30:Nat)):Int) = 33 by decide] at whole;omega
  have scaled := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ n by dsimp only [n];omega)
  rw [Int.mul_left_comm n 100000000000,Int.mul_sub,Int.mul_left_comm n 20,
    Int.mul_add,Int.mul_left_comm n 2] at scaled
  have exact : BoundaryFlight.Stride.rate s = 2*s.gravity.units+c*scale := by
    unfold BoundaryFlight.Stride.rate;rw [Int.min_eq_left cap]
  rw [exact,Int.mul_add,Int.mul_left_comm _ 2,←Int.mul_assoc (d.val+1:Int) c] at actual
  have low := Int.mul_le_mul_of_nonneg_left (Int.le_max_right 0
    (((2:Int)*scale-(minimum s.gravity 63).units)*100000000000+50009*scale)) (show 0 ≤ n by dsimp only [n];omega)
  change _ ≤ n*cost s.gravity at low
  rw [Int.mul_add,←Int.mul_assoc,Int.mul_sub] at low
  have debt : charge s.body.turns.val = (33-c)*50000 := by dsimp only [charge,c];omega
  rw [debt,←Int.mul_assoc (d.val+1:Int) (33-c),Int.mul_sub (d.val+1:Int) 33]
  have paid := (CoastLine.rounded fly).1
  simp only [n,sharp,unit,scale,Nat.reducePow] at actual low scaled paid ⊢;omega

end FirstLock.GateLoss
