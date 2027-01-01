import Carry
import Lifetime

/- Graph::frame_arrivals. Only the original, not-yet-normalized phase
   can make the first probe cross two rows. Compute a lower endpoint
   once, but evaluate the partial step on the actual departure row. -/
namespace FirstLock.RawLaunch
open Scalar Dominance BoundaryFlight BoundaryFlight.Stride Aperture

variable {w : World} {b c : Body} {root s : State}

def Double (b : Body) := 64 - frac 1 2000000 - 63 ≤ b.y - int (b.pose.row-1)

def lattice := int (2^47:Nat)
def offset (y : Scalar) := int ((y-int y.ceil)*lattice).floor / lattice

private theorem rows (v : Reach.Valid w b) : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41 := by
  have := clear_y _ _ v.free
  simp only [Pose.row,Kind.origin];split <;> omega

private theorem Double.jump (h : Double b) : Jump b.y b.pose.row := by
  apply jump_start
  rwa [show 1-jumpMargin = 64 - frac 1 2000000 - 63 by decide]

-- The gap is smaller than 2^-20. A nonzero integral part cancels
-- exactly. Near zero retain the input's own binade, including both
-- signed zeros and subnormals. Leave 47 exponent bits for scaling.
private theorem binade (y : Scalar) (r : Int) (small : (y.units-r*scale).natAbs < 2^1054) :
    ∃ p ≤ 1007, ∃ k : Int, y.units-r*scale = k*↑(2^p:Nat) ∧
      (y.units-r*scale).natAbs < 2^(p+53) := by
  let e := y.bits.val % sign / hidden - 1
  have mag : ∃ m < 2^53, y.units.natAbs = m*2^e := by
    let f := y.bits.val % hidden
    have width : f < hidden := Nat.mod_lt _ (by decide)
    simp only [units,beq_iff_eq,Nat.shiftLeft_eq]
    by_cases sub : y.bits.val % sign / hidden = 0
    · refine ⟨f,Nat.lt_trans width (by decide),?_⟩
      simp only [sub,if_true,e,Nat.zero_sub,Nat.pow_zero,Nat.mul_one]
      split <;> first | rfl | rw [Int.natAbs_neg];rfl
    · refine ⟨hidden+f,by simp only [hidden,Nat.reducePow] at width ⊢;omega,?_⟩
      rw [if_neg sub];split <;> first | rfl | rw [Int.natAbs_neg];rfl
  obtain ⟨m,fit,eq⟩ := mag
  let p := min e 1007
  have short : p ≤ 1007 := Nat.min_le_right ..
  have divides : (↑(2^p:Nat):Int) ∣ y.units-r*scale := by
    have dy : (2^p:Nat) ∣ y.units.natAbs := by
      rw [eq];exact Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_left ..)) (Nat.dvd_mul_left ..)
    have dr : (2^p:Nat) ∣ scale := Nat.pow_dvd_pow _ (by omega)
    apply Int.dvd_sub _ (Int.dvd_trans (Int.ofNat_dvd.mpr dr) (Int.dvd_mul_left ..))
    rcases Int.natAbs_eq y.units with h|h <;> rw [h]
    · exact Int.ofNat_dvd.mpr dy
    · exact Int.dvd_neg.mpr (Int.ofNat_dvd.mpr dy)
  obtain ⟨k,div⟩ := divides
  refine ⟨p,short,k,div.trans (Int.mul_comm ..),?_⟩
  by_cases large : 1007 ≤ e
  · rw [show p = 1007 from Nat.min_eq_right large];exact Nat.lt_trans small (by decide)
  have bound : y.units.natAbs < 2^(e+53) := by
    rw [eq,Nat.add_comm,Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right fit (Nat.pow_pos (by decide))
  have tiny := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega : e+53 ≤ 1060))
  have zero : r = 0 := by simp only [scale,Nat.reducePow] at small tiny;omega
  rw [zero,Int.zero_mul,Int.sub_zero,show p = e from Nat.min_eq_left (by omega)]
  exact bound

private theorem scaled_size {z : Int} {p : Nat} (fit : z.natAbs < 2^(p+53)) :
    (z*↑(2^47:Nat)*scale).natAbs < 2^(p+47+53)*scale := by
  have factor : 2^(p+47+53) = 2^(p+53)*(2^47:Nat) := by rw [← Nat.pow_add]
  rw [Int.natAbs_mul,Int.natAbs_mul,factor]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right fit (show 0 < (2^47:Nat) by decide)) (show 0 < scale by decide)

private theorem scale_gap (y : Scalar) (r : Int) (row : -2 ≤ r ∧ r ≤ 41)
    (small : (y.units-r*scale).natAbs < 2^1054) :
    ((y-int r)*lattice).units = (y.units-r*scale)*↑(2^47:Nat) := by
  let z := y.units-r*scale
  obtain ⟨p,top,k,div,fit⟩ := binade y r small
  have sub : (y-int r).units = z := by
    have h := round_lattice_sharp p (by omega) z 1 k k (by decide) (by simpa using fit)
      (by simp only [z,div,Int.ofNat_one,Int.mul_one,Int.le_refl])
      (by simp only [z,div,Int.ofNat_one,Int.mul_one,Int.le_refl])
    change (round (y.units-(int r).units) 1).units = _
    rw [integral _ (by omega) (by omega),Int.le_antisymm h.2 h.1,←div]
  have mul : k*↑(2^(p+47):Nat) = z*↑(2^47:Nat) := by
    rw [Nat.pow_add,Int.ofNat_mul,← Int.mul_assoc,← div]
  change (round ((y-int r).units*lattice.units) scale).units = _
  rw [sub,show lattice.units = ↑(2^47:Nat)*(scale:Int) by decide,← Int.mul_assoc]
  have h := round_lattice_sharp (p+47) (by omega) (z*↑(2^47:Nat)*scale) scale k k (by decide)
    (scaled_size fit)
    (by rw [mul];exact Int.le_refl _) (by rw [mul];exact Int.le_refl _)
  exact (Int.le_antisymm h.2 h.1).trans mul

-- This proves the actual rounded subtraction, multiply, floor and
-- division. The upper inequality is strict even at an exact multiple.
theorem offset_floor (v : Reach.Valid w b) (h : Double b) :
    let z := b.y.units-b.pose.row*scale
    let q : Int := ↑(2^1027:Nat)
    (offset b.y).units = z/q*q ∧ -↑(2^1054:Nat) ≤ (offset b.y).units ∧
      (offset b.y).units ≤ z ∧ z < (offset b.y).units+q := by
  let r := b.pose.row
  let z := b.y.units-r*scale
  let q : Int := ↑(2^1027:Nat)
  have gap : r*scale-jumpMargin.units-↑(2^1020:Nat) ≤ b.y.units := h.jump
  have high := v.band.2
  have slack : jumpMargin.units+↑(2^1020:Nat) < ↑(2^1054:Nat) := by decide
  have bound : z.natAbs < 2^1054 ∧ z ≤ 0 := by dsimp only [z,r] at *;omega
  have ceil : b.y.ceil = r := by
    change -(-b.y.units/(scale:Int)) = r
    simp only [z,scale,Nat.reducePow] at bound ⊢;omega
  let k := ((b.y-int b.y.ceil)*lattice).floor
  have index : k = z/q := by
    change ((b.y-int b.y.ceil)*lattice).units/(scale:Int) = _
    rw [ceil,scale_gap _ _ (rows v) bound.1]
    simp only [z,q,scale,Nat.reducePow];omega
  have range : -134217728 ≤ k ∧ k ≤ 0 := by simp only [q,Nat.reducePow] at bound index;omega
  have exactOffset : (offset b.y).units = k*q := by
    change (round ((int k).units*scale) lattice.units.natAbs).units = _
    rw [integral _ (by omega) (by omega),show lattice.units.natAbs = 2^47*scale by decide]
    have fit := round_lattice 1027 (by decide) (k*(scale:Int)*scale) (2^47*scale) k k (by decide)
      (by simp only [scale,Nat.reducePow];omega)
      (by simp only [scale,Nat.reducePow];omega)
      (by simp only [scale,Nat.reducePow];omega)
    exact Int.le_antisymm fit.2 fit.1
  change (offset b.y).units = z/q*q ∧ -↑(2^1054:Nat) ≤ (offset b.y).units ∧
    (offset b.y).units ≤ z ∧ z < (offset b.y).units+q
  rw [exactOffset,index]
  have above := Int.lt_ediv_add_one_mul_self z (show 0 < q by decide)
  rw [Int.add_mul,Int.one_mul] at above
  refine ⟨rfl,?_,Int.ediv_mul_le _ (by decide),above⟩
  rw [←index];simp only [q,Nat.reducePow];omega

-- Traverse all actual raw SRS translations. On [-2,41], even the
-- coarsest binade still represents both endpoints of this band.
theorem endpoint {x : Scalar} {r : Int} (v : Reach.Valid w b) (h : Double b)
    (raw : Raw b.y b.pose.row x r) :
    (int r+offset b.y).units = r*scale+(offset b.y).units ∧
    (int r+offset b.y).ceil = r ∧ int r+offset b.y ≤ x ∧ Jump x r := by
  let q : Int := ↑(2^1027:Nat)
  let k := (b.y.units-b.pose.row*scale)/q
  obtain ⟨div,lo,hi,_⟩ := offset_floor v h
  have upper : (offset b.y).units ≤ 0 := Int.le_trans hi (Int.sub_nonpos_of_le v.band.2)
  have eq : (offset b.y).units = k*q := div
  have exactRow (a : Int) (bound : -2 ≤ a ∧ a ≤ 41) :
      (round (a*scale+(offset b.y).units) 1).units = a*scale+(offset b.y).units := by
    have e := round_lattice_sharp 1027 (by decide) (a*scale+(offset b.y).units) 1
      (a*140737488355328+k) (a*140737488355328+k) (by decide)
    simp only [scale,q,Nat.reducePow] at lo eq e ⊢;omega
  have translated : (-2 ≤ r ∧ r ≤ 41) ∧ r*scale+(offset b.y).units ≤ x.units ∧ Jump x r := by
    induction raw with
    | start => exact ⟨rows v,by omega,h.jump⟩
    | @add y a _ j range ih =>
      refine ⟨range,?_,ih.2.2.translate j (by omega) range⟩
      rw [← exactRow _ range]
      apply TurnTravel.ordered _ (by decide)
      rw [integral _ (by omega) (by omega),Int.add_mul];omega
  have sum : (int r+offset b.y).units = r*scale+(offset b.y).units := by
    change (round ((int r).units+_) 1).units = _
    rw [integral _ (by omega) (by omega)];exact exactRow r translated.1
  refine ⟨sum,?_,by change (int r+offset b.y).units ≤ x.units;rw [sum];exact translated.2.1,translated.2.2⟩
  change -(-(int r+offset b.y).units/(scale:Int)) = _
  simp only [scale,Nat.reducePow] at lo sum ⊢;omega

-- Test the actual binary64 advance, including its integer nudge.
-- A lower bound of zero does not suffice to start a gravity segment;
-- the strict test itself will rule it out.
def Signal (b c : Body) (least : Scalar) :=
  1 ≤ least ∨ int c.pose.row + 1 < advanceY (int c.pose.row + offset b.y) least

private theorem digits {y d : Scalar} {r : Int} (range : -2 ≤ r ∧ r ≤ 41) (row : y.ceil = r)
    (lo : 0 ≤ d.units) (hi : d < 1) (test : int r + 1 < advanceY y d) :
    0 < d ∧ (r+1)*1000000 ≤ ((y+d)*1000000+frac 1 2).floor := by
  let x := y+d
  let m := (x*1000000+frac 1 2).floor
  have band : (r-1)*scale ≤ y.units ∧ y.units ≤ r*scale := by
    change -(-y.units/(scale:Int)) = r at row
    simp only [scale,Nat.reducePow] at row ⊢;omega
  have limits : (r-1)*scale ≤ x.units ∧ x.units ≤ (r+1)*scale ∧ (d.units = 0 → x.units ≤ r*scale) := by
    change d.units < (1:Scalar).units at hi;rw [unit_one] at hi
    have span (a : Int) (fit : y.units+d.units ≤ a*scale) :
        (r-1)*scale ≤ x.units ∧ x.units ≤ a*scale := by
      have f := round_interval (y.units+d.units) 1 ((r-1)*1048576) (a*1048576) (by decide)
      change _ ≤ (round (y.units+d.units) 1).units ∧ (round (y.units+d.units) 1).units ≤ _
      simp only [scale,quantum,Nat.reducePow] at band hi fit f ⊢;omega
    have a := span (r+1) (by rw [Int.add_mul,Int.one_mul];omega)
    exact ⟨a.1,a.2,fun zero => (span r (by omega)).2⟩
  have floor : r-1 ≤ x.floor ∧ x.floor ≤ r+1 := by
    change _ ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) ≤ _
    simp only [scale,Nat.reducePow] at limits ⊢;omega
  have bound : x.floor*1000000 ≤ m ∧ m ≤ (x.floor+1)*1000000 ∧
      100*m*scale ≤ 100000000*x.units+51*scale := TurnMask.quantized x x.floor (by omega) rfl
  have inside : Inside (advanceY y d) (m/1000000+1) := unscale m (by omega) (by omega)
  have next : int r+1 = int (r+1) := by
    change round ((int r).units+(1:Scalar).units) 1 = round ((r+1)*scale) 1
    rw [integral _ (by omega) (by omega),unit_one,Int.add_mul,Int.one_mul]
  change (int r+1).units < (advanceY y d).units at test
  rw [next,integral _ (by omega) (by omega)] at test
  have high := inside.hi
  have passed : (r+1)*1000000 ≤ m := by simp only [scale,Nat.reducePow] at test high;omega
  refine ⟨?_,passed⟩
  change (0:Scalar).units < d.units;rw [unit_zero]
  simp only [scale,Nat.reducePow] at bound limits;omega

-- A faster first probe may be capped at one even when the minimum
-- was fractional. Compare integer projections, not nudged heights.
theorem probe {least x : Scalar} (start : Reach.Valid w b) (h : Double b)
    (v : Reach.Valid w c) (raw : Raw b.y b.pose.row c.y c.pose.row)
    (lo : 0 ≤ least.units) (test : Signal b c least) (speed : least ≤ x ∨ 1 ≤ x) :
    let d := if x < 1 then x else 1
    0 < x ∧ (advanceY c.y d).ceil = c.pose.row+2 := by
  obtain ⟨_,row,lower,jump⟩ := endpoint start h raw
  dsimp only;split
  · rename_i part
    have faster := speed.resolve_right (Int.not_le.mpr part)
    have slow : least < 1 := Int.lt_of_le_of_lt faster part
    have pass := test.resolve_left (Int.not_le.mpr slow)
    obtain ⟨pos,first⟩ := digits (rows v) row lo slow pass
    have ok : 0 < x := Int.lt_of_lt_of_le pos faster
    have next := TurnTravel.quantize_le (x:=int c.pose.row+offset b.y+least) (y:=c.y+x)
      (TurnTravel.ordered (Int.add_le_add lower faster) (by decide))
    obtain ⟨eq,_,upper,_⟩ := projection v x ok (Int.le_of_lt part)
    change _ = ((c.y+x)*1000000+frac 1 2).floor/1000000+1 at eq
    exact ⟨ok,by omega⟩
  · exact ⟨Int.lt_of_lt_of_le (by decide : (0:Scalar) < 1) (Int.not_lt.mp ‹_›),(jump_full v jump).1⟩

-- Keep the clock subtraction and multiplication order of frame_arrivals.
def least (s : State) (d : Fin 10) (turns : Nat) :=
  let dt := duration s d
  s.gravity*dt + frac 1 2*dt*int (turns-30:Nat)

-- For finite SDF either its floor dominates a base of at most .25,
-- or scaling by at least five already gives a whole probe. No bound
-- on restored gravity or on the size of the product is needed.
theorem speed {d : Fin 10} {turns : Nat} (pos : 0 ≤ s.gravity.units)
    (aligned : s.now.val%5 = 0) (sdf : TurnTravel.Sdf w.handling.sdf)
    (count : turns ≤ s.body.turns.val) (force : Bool) :
    let x := fallDistance w s (duration s d) force
    0 ≤ (least s d turns).units ∧ (least s d turns ≤ x ∨ 1 ≤ x) := by
  let dt := duration s d
  let base := s.gravity*dt
  let f := w.handling.sdf
  let extra (n : Nat) := frac 1 2*dt*int (n-30:Nat)
  have clock := elapsed s d
  have half : 0 ≤ (frac 1 2*dt).units := TurnTravel.mul_nonneg (by decide) clock
  have charge : 0 ≤ (extra turns).units ∧ (extra turns).units ≤ (extra s.body.turns.val).units := by
    have low : 0 ≤ (int (turns-30:Nat)).units := by
      rw [integral _ (by omega) (by omega)];exact Int.mul_nonneg (by omega) (by decide)
    have order : (int (turns-30:Nat)).units ≤ (int (s.body.turns.val-30:Nat)).units := by
      rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    exact ⟨TurnTravel.mul_nonneg half low,TurnTravel.ordered
      (Int.mul_le_mul_of_nonneg_left order half) (by decide)⟩
  let rate := if force then 20 else if !s.soft then base else if f == 41 then 400*dt
    else if base*f < frac 5 100*f then frac 5 100*f else base*f
  have lower : base ≤ rate ∨ 1 ≤ rate := by
    dsimp only [rate];split
    · exact .inr (by decide)
    split
    · exact .inl (Int.le_refl _)
    split
    · right
      obtain ⟨i,time⟩ := TimerPrecision.onGrid s d aligned
      have grid : ∀ i j : Fin 10, frac 1 100 ≤
          frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50 := by decide
      have bound : frac 1 100 ≤ dt := by dsimp only [dt];rw [time];exact grid i d
      exact Int.le_trans (by decide : (1:Scalar).units ≤ (400*frac 1 100).units)
        (TurnTravel.ordered (Int.mul_le_mul_of_nonneg_left bound (by decide)) (by decide))
    have factor : (5:Scalar).units ≤ f.units := by
      obtain ⟨i,l,u,e⟩ := sdf
      dsimp only [f];rw [e,integral _ (by omega) (by omega),show (5:Scalar).units = 5*(scale:Int) by decide]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    rcases Int.le_total base.units (frac 1 4).units with small|large
    · have slow : base.units ≤ (frac 5 100*f).units :=
        Int.le_trans small (Int.le_trans (by decide : (frac 1 4).units ≤ (frac 5 100*5).units)
          (TurnTravel.ordered (Int.mul_le_mul_of_nonneg_left factor (by decide)) (by decide)))
      left;split
      · exact slow
      · exact Int.le_trans slow (Int.not_lt.mp ‹_›)
    · have fast : (1:Scalar).units ≤ (base*f).units :=
        Int.le_trans (by decide : (1:Scalar).units ≤ (frac 1 4*5).units) (TurnTravel.ordered
          (Int.le_trans (Int.mul_le_mul_of_nonneg_left factor (by decide))
            (Int.mul_le_mul_of_nonneg_right large (Int.le_trans (by decide) factor))) (by decide))
      right;split
      · exact Int.le_trans fast (Int.le_of_lt ‹_›)
      · exact fast
  have nn : 0 ≤ base.units := TurnTravel.mul_nonneg pos clock
  refine ⟨Int.le_trans (by decide : 0 ≤ (round 0 1).units)
    (TurnTravel.ordered (Int.add_nonneg nn charge.1) (by decide)),?_⟩
  change base+extra turns ≤ rate+extra s.body.turns.val ∨ 1 ≤ rate+extra s.body.turns.val
  rcases lower with slow|whole
  · exact .inl (TurnTravel.ordered (Int.add_le_add slow charge.2) (by decide))
  · exact .inr (Int.le_trans (by decide : (1:Scalar).units ≤ (round ((1:Scalar).units+0) 1).units)
      (TurnTravel.ordered (Int.add_le_add whole (Int.le_trans charge.1 charge.2)) (by decide)))

private theorem fallen {d : Scalar} (v : Reach.Valid w b) (pos : 0 < d) (small : d ≤ 1)
    (hit : fallStep w b d = some c) :
    Reach.Valid w c ∧ c.total = b.total ∧
      signed b.pose.y-signed c.pose.y = (advanceY b.y d).ceil-b.pose.row := by
  obtain ⟨_,eq,inside,free,kind⟩ := Reach.normalized v.band pos small hit
  refine ⟨Reach.restored free inside.cell.2.1,?_,?_⟩
  · unfold fallStep at hit
    cases motion : fallMotion w b.pose b.y d with
    | none => rw [motion] at hit;cases hit
    | some pair =>
      rw [motion] at hit
      have e : b.recordFall pair.1 pair.2 = c := Option.some.inj hit
      rw [←e];unfold Body.recordFall;split <;> rfl
  · rw [←eq,inside.cell.2.1,Pose.row,Pose.row,kind];omega

-- New lows erase local charge, never the lifetime total. Include the
-- slam on expiry, which need not have a live successor.
private theorem descend_rows (v : Reach.Valid w s.body) (dt : Scalar) (force : Bool) (n : Nat)
    (x : Scalar) :
    let c := (descend w dt force n x s).body
    c.total = s.body.total ∧ signed c.pose.y ≤ signed s.body.pose.y := by
  induction n generalizing s x with
  | zero => exact ⟨rfl,Int.le_refl _⟩
  | succ n ih =>
    rw [descend];split
    · exact ⟨rfl,Int.le_refl _⟩
    rename_i positive
    let d := if x < 1 then x else 1
    have limits : 0 < d ∧ d ≤ 1 := by
      dsimp only [d];split
      · exact ⟨Int.lt_of_not_ge positive,Int.le_of_lt ‹_›⟩
      · decide
    dsimp only
    cases hit : fallStep w s.body d with
    | none =>
      dsimp only;split
      · let u := {s.body with locking:=s.body.locking+dt}
        have active : Reach.Valid w u := ⟨v.free,v.band,v.fresh⟩
        have course := (slam_course active 41).2
        exact ⟨course.total,course.down.1⟩
      · exact ⟨rfl,Int.le_refl _⟩
    | some a =>
      obtain ⟨valid,total,eq⟩ := fallen v limits.1 limits.2 hit
      have down : signed a.pose.y ≤ signed s.body.pose.y := by
        have := (projection v d limits.1 limits.2).2.1;omega
      let q := {s with body:=Timed.erased s.body a}
      have after : Reach.Valid w q.body ∧ q.body.total = a.total ∧ q.body.pose = a.pose := by
        dsimp only [q,Timed.erased];split <;> exact ⟨⟨valid.free,valid.band,valid.fresh⟩,rfl,rfl⟩
      have tail := ih after.1 (x-d)
      exact ⟨tail.1.trans (after.2.1.trans total),Int.le_trans tail.2 (by rw [after.2.2];exact down)⟩

-- The candidate, the whole probe and the slam on expiry all test the
-- same two poses. In particular we cannot jump a blocked second row.
private theorem same_probe {d : Scalar}
    (same : (advanceY b.y d).ceil = (advanceY b.y 1).ceil) (t : Scalar) :
    fallStep w b d = none ↔ fallStep w {b with locking:=t} 1 = none := by
  let check := if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1
  let p := b.pose.project (advanceY b.y 1)
  have eq : b.pose.project (advanceY b.y d) = p := by simp only [p,Pose.project,same]
  by_cases hit : (blocked w.board p || blocked w.board (b.pose.project check)) = true
  · have a : fallMotion w b.pose b.y d = none := if_pos (by rw [eq];exact hit)
    have z : fallMotion w b.pose b.y 1 = none := if_pos hit
    simp only [fallStep,a,z,Option.map]
  · have a : fallMotion w b.pose b.y d = some (b.pose.project (advanceY b.y d),advanceY b.y d) :=
      if_neg (by rw [eq];exact hit)
    have z : fallMotion w b.pose b.y 1 = some (p,advanceY b.y 1) := if_neg hit
    simp [fallStep,a,z]

def Exit (w : World) (b c : Body) (dt : Scalar) :=
  c = {b with locking:=b.locking+dt} ∨
    2 ≤ Timed.clearance w 41 b.pose ∧ 2 ≤ signed b.pose.y-signed c.pose.y

private theorem crossing {x : Scalar} (v : Reach.Valid w s.body) (dt : Scalar) (force : Bool)
    (pos : 0 < x) (jump : Jump s.body.y s.body.pose.row)
    (two : (advanceY s.body.y (if x < 1 then x else 1)).ceil = s.body.pose.row+2) :
    Exit w s.body (descend w dt force 41 x s).body dt := by
  let d := if x < 1 then x else 1
  have limits : 0 < d ∧ d ≤ 1 := by
    dsimp only [d];split
    · exact ⟨pos,Int.le_of_lt ‹_›⟩
    · decide
  have whole := (jump_full v jump).1
  have same := same_probe (w:=w) (b:=s.body) (d:=d) (two.trans whole.symm)
  rw [Exit,descend,if_neg (show ¬x ≤ 0 from Int.not_le.mpr pos)];dsimp only
  cases hit : fallStep w s.body d with
  | none =>
    have stop := (same (s.body.locking+dt)).mp hit
    left;dsimp only;split
    · simp only [lock,slam.eq_2 _ _ 40,stop]
    · rfl
  | some a =>
    right;constructor
    · cases ok : fallStep w s.body 1 with
      | none =>
        have miss := (same s.body.locking).mpr ok
        rw [hit] at miss;cases miss
      | some z =>
        have len := (full v ok).2.2.2
        have eq := (fallen v (by decide) (by decide) ok).2.2
        omega
    obtain ⟨valid,_,eq⟩ := fallen v limits.1 limits.2 hit
    change (advanceY s.body.y d).ceil = _ at two
    have moved : a.pose.y ≠ s.body.pose.y := by intro same;rw [same] at eq;omega
    dsimp only;rw [if_neg (show ¬(a.pose.y == s.body.pose.y) = true by simpa using moved)]
    let q := {s with body:={a with spin:=Spin.plain}}
    have next : Reach.Valid w q.body := ⟨valid.free,valid.band,valid.fresh⟩
    have tail := (descend_rows next dt force 40 (x-d)).2
    change signed (descend w dt force 40 (x-d) q).body.pose.y ≤ signed a.pose.y at tail
    have spent : 2 ≤ signed s.body.pose.y-signed a.pose.y := by omega
    exact Int.le_trans spent (Int.sub_le_sub_left tail _)

-- The actual segment, not just the geometric projection. This also
-- covers natural locks, soft drop, forced contact and frame boundaries.
theorem wait {d : Fin 10} {turns : Nat} (start : Reach.Valid w b) (h : Double b)
    (v : Reach.Valid w s.body) (raw : Raw b.y b.pose.row s.body.y s.body.pose.row)
    (on' : s.done = false) (cut : legalCut s d) (aligned : s.now.val%5 = 0)
    (pos : 0 ≤ s.gravity.units) (sdf : TurnTravel.Sdf w.handling.sdf)
    (count : turns ≤ s.body.turns.val) (test : Signal b s.body (least s d turns)) :
    Exit w s.body (gravity w s d).body (duration s d) := by
  let force := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  let q := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  obtain ⟨nn,fast⟩ := speed (d:=d) pos aligned sdf count force
  obtain ⟨positive,two⟩ := probe start h v raw nn test fast
  have result := crossing (s:=q) v (duration s d) force positive (endpoint start h raw).2.2.2 two
  rw [gravity,if_neg (by simp [on',cut])]
  dsimp only;split <;> exact result

-- These are the two fields of the packed approach used by the jump
-- test: the minimum lifetime count, and regular_resets == LATE.
structure Label where
  total : Nat
  late : Bool

def Label.merge (a z : Label) : Label := ⟨min a.total z.total,a.late && z.late⟩

-- A lowered test has its own seed priced from the root. Ordinary
-- off-row kicks reached while still raw must already be immune.
def Label.turn (a : Label) (b c : Body) (i : Nat) : Label :=
  let lower := i > 1 && c.lowerKick
  let reset := i > 1 && c.pose.y == b.pose.y && !b.y.isInt && a.total ≤ 30
  ⟨min 31 ((if lower then b.total.val else a.total)+1),a.late && !(lower || reset)⟩

-- Record only the part of the transfer needed here. A successful
-- probe may retire a raw label even on its original geometric row.
def Label.slide (a : Label) (c z : Body) : Label :=
  {a with late:=a.late && z.pose.y == c.pose.y && z.y == c.y}

variable {a z : Label} {u : Body}

structure Covers (b : Body) (a : Label) (c : Body) : Prop where
  base : b.total.val ≤ a.total
  total : a.total ≤ c.total.val
  raw : a.late → Raw b.y b.pose.row c.y c.pose.row
  young : a.late → c.total.val ≤ 30 → c.pose.y = b.pose.y ∧ c.y.units = b.y.units

theorem Covers.merge (x : Covers b a c) (y : Covers b z u) :
    Covers b (a.merge z) c ∧ Covers b (a.merge z) u := by
  have base := Nat.le_min.mpr ⟨x.base,y.base⟩
  have left : (a.merge z).late → a.late := fun h => ((Bool.and_eq_true ..).mp h).1
  have right : (a.merge z).late → z.late := fun h => ((Bool.and_eq_true ..).mp h).2
  exact ⟨⟨base,Nat.le_trans (Nat.min_le_left ..) x.total,x.raw ∘ left,x.young ∘ left⟩,
    ⟨base,Nat.le_trans (Nat.min_le_right ..) y.total,y.raw ∘ right,y.young ∘ right⟩⟩

private theorem Covers.slide (h : Covers b a c) (total : u.total = c.total)
    (kind : u.pose.piece = c.pose.piece) : Covers b (a.slide c u) u := by
  refine ⟨h.base,by rw [total];exact h.total,?_,?_⟩
  · intro late
    simp only [Label.slide,Bool.and_eq_true,beq_iff_eq] at late
    rw [late.2,show u.pose.row = c.pose.row by simp only [Pose.row,kind,late.1.2]]
    exact h.raw late.1.1
  · intro late young
    simp only [Label.slide,Bool.and_eq_true,beq_iff_eq] at late
    rw [late.2,late.1.2];exact h.young late.1.1 (by rwa [←total])

-- The age check is on entry, before paying for the rotation. A new
-- record later in the path cannot restore this permission.
theorem Covers.turned {r : Rotation} {p : Pose} {i : Nat}
    (h : Covers b a c) (v : Reach.Valid w c)
    (ok : turn w.board c.pose r c.lowerKick = some (p,i)) :
    let next := c.turn w p i
    let paid := a.turn b c i
    Covers b paid next ∧ next.total = cap 31 (c.total.val+1) ∧ next.turns = cap 63 (c.turns.val+1) ∧
      (i > 1 ∧ c.total.val ≤ 30 → paid.late = false ∧ Grid next ∧ cell next = 100000) := by
  let next := c.turn w p i
  let paid := a.turn b c i
  have counts : next.total = cap 31 (c.total.val+1) ∧ next.turns = cap 63 (c.turns.val+1) := by
    dsimp only [next,Body.turn,Body.resetDelay];split <;> exact ⟨rfl,rfl⟩
  have prev := h.total
  have base := h.base
  have budget : b.total.val ≤ paid.total ∧ paid.total ≤ next.total.val := by
    rw [counts.1];simp only [paid,Label.turn,cap];split <;> omega
  have reset (fresh : i > 1 ∧ c.total.val ≤ 30) : paid.late = false := by
    cases late : a.late
    · simp [paid,Label.turn,late]
    obtain ⟨place,y⟩ := h.young late fresh.2
    have whole : c.y.isInt = b.y.isInt := by rw [Scalar.isInt,y];rfl
    have unspent : a.total ≤ 30 := Nat.le_trans prev fresh.2
    cases integer : b.y.isInt <;>
      simp [paid,Label.turn,fresh.1,fresh.2,late,place,integer,unspent,Body.lowerKick,whole]
  have still (late : paid.late) : a.late ∧ ¬(i > 1 ∧ c.total.val ≤ 30) :=
    ⟨((Bool.and_eq_true ..).mp late).1,fun fresh => by rw [reset fresh] at late;cases late⟩
  refine ⟨⟨budget.1,budget.2,fun late =>
    shifted v ok (still late).2 (h.raw (still late).1),?_⟩,counts.1,counts.2,fun fresh => ?_⟩
  · intro late young
    change next.total.val ≤ 30 at young
    rw [counts.1] at young
    have prior := (kick_threshold _).mp young
    obtain ⟨open',none⟩ := still late
    obtain ⟨place,y⟩ := h.young open' (by omega)
    have same := (Reach.tests v.free ok).2.2.1 (by omega)
    have bound := v.band
    have row := rows v
    simp only [Body.turn,(after_delay _).1,(after_delay _).2.2,Bool.and_eq_true,decide_eq_true_eq,
      none,false_and,if_false,same,Int.sub_self]
    exact ⟨place,(zero_translation c.y (by
      simp only [Reach.Band,scale,Nat.reducePow] at bound;omega)).trans y⟩
  · obtain ⟨grid,eq⟩ := turn_grid v ok (.inr fresh)
    exact ⟨reset fresh,grid,by rwa [if_pos fresh] at eq⟩

-- Once the minimum is saturated, no arrival at this vertex can use
-- the .1 reset. Kicks retain a raw path or the same normalized cell.
theorem Covers.immune {r : Rotation} {p : Pose} {i : Nat}
    (h : Covers b a c) (v : Reach.Valid w c) (spent : 30 < a.total)
    (ok : turn w.board c.pose r c.lowerKick = some (p,i)) :
    let next := c.turn w p i
    let paid := a.turn b c i
    paid.total = 31 ∧ paid.late = a.late ∧
      (a.late → Raw b.y b.pose.row next.y next.pose.row) ∧
      (Grid c → Grid next ∧ cell next = cell c) := by
  have old : ¬c.total.val ≤ 30 := Nat.not_le.mpr (Nat.lt_of_lt_of_le spent h.total)
  have kept : (a.turn b c i).total = 31 ∧ (a.turn b c i).late = a.late := by
    simp [Label.turn,Body.lowerKick,old,Nat.not_le.mpr spent];omega
  refine ⟨kept.1,kept.2,fun late => (h.turned v ok).1.raw (kept.2.trans late),fun grid => ?_⟩
  simpa only [old,and_false,if_false] using turn_grid v ok (.inl grid)

def angular (w : World) (b : Body) (s : State) (a : Label) (r : Rotation) :=
  if s.done then a else
    match turn w.board s.body.pose r s.body.lowerKick with
    | none => a
    | some (_,i) => a.turn b s.body i

def advance (w : World) (b : Body) (s : State) (a : Label) : Action → Label
  | .press .cw => angular w b s a 1
  | .press .half => angular w b s a 2
  | .press .ccw => angular w b s a 3
  | k => a.slide s.body ((motion w).step s k).body

private theorem side (v : Reach.Valid w s.body) (dx : Int) :
    (shift w s dx).body.total = s.body.total := by
  simp only [shift];split
  · rfl
  rename_i clear
  let z := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  have valid : Reach.Valid w z := by
    refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
      simp only [Reach.Band,z,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
  have delay (b : Body) : b.resetDelay.total = b.total := by unfold Body.resetDelay;split <;> rfl
  rw [delay];split
  · exact (slam_course valid 41).2.total
  · rfl

theorem Covers.step (h : Covers b a s.body) (v : Reach.Valid w s.body) (held : s.held)
    (k : Action) : Covers b (advance w b s a k) ((motion w).step s k).body := by
  have trace := Reach.step v k
  have same := trace.kind
  rw [if_pos (held.trans (trace.held held).symm)] at same
  have flat := fun eq => h.slide eq same
  cases k with
  | wait d =>
    apply flat
    simp only [motion,Motion.step,gravity];split
    · rfl
    · split <;> exact (descend_rows (s:={s with
        now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}) v
        (duration s d) (TurnMask.forced w s) 41 (fallDistance w s (duration s d) (TurnMask.forced w s))).1
  | release k =>
    apply flat
    cases k <;> simp only [motion,Motion.step] <;> repeat' first | rfl | split
  | press k =>
    have rotateCost (r : Rotation) :
        Covers b (angular w b s a r) (if s.done then s else rotate w s r).body := by
      unfold angular;split
      · exact h
      rw [rotate]
      cases ok : turn w.board s.body.pose r s.body.lowerKick with
      | none => exact h
      | some pair =>
        obtain ⟨p,i⟩ := pair
        exact (h.turned v ok).1
    cases k with
    | cw | half | ccw => exact rotateCost _
    | left | right =>
      apply flat
      simp only [motion,Motion.step,press];split
      · rfl
      · exact side v _
    | soft | hold =>
      apply flat
      simp only [motion,Motion.step,press,swap,held,if_true];split <;> rfl
    | drop =>
      apply flat
      simp only [motion,Motion.step,press];split
      · rfl
      · split
        · rfl
        · exact (slam_course v 41).2.total

def follow (w : World) (b : Body) (s : State) (a : Label) : List Action → Label
  | [] => a
  | k::l => follow w b ((motion w).step s k) (advance w b s a k) l

theorem Covers.follow (h : Covers b a s.body) (v : Reach.Valid w s.body) (held : s.held)
    (l : List Action) : Covers b (RawLaunch.follow w b s a l) (Agenda.play w s l).body := by
  induction l generalizing a s with
  | nil => exact h
  | cons k l ih =>
    have step := Reach.step v k
    exact ih (h.step v held k) step.valid (step.held held)

-- Both frame-price callers have already spent Hold: a successful swap
-- would instead create a new piece with lifetime count zero. Follow any
-- input prefix, including stalled waits and repeated horizontal presses.
theorem launch (v : Reach.Valid w root.body) (held : root.held) (h : Double root.body)
    (aligned : root.now.val%5 = 0) (pos : 0 ≤ root.gravity.units)
    (sdf : TurnTravel.Sdf w.handling.sdf) (l : List Action) :
    let s := Agenda.play w root l
    let a := follow w root.body root ⟨root.body.total.val,true⟩ l
    Covers root.body a s.body ∧
      (a.late → ∀ (d : Fin 10) (turns : Nat), s.done = false → legalCut s d →
        turns ≤ s.body.turns.val → Signal root.body s.body (least s d turns) →
        Exit w s.body (gravity w s d).body (duration s d)) := by
  have start : Covers root.body ⟨root.body.total.val,true⟩ root.body :=
    ⟨Nat.le_refl _,Nat.le_refl _,fun _ => .start,fun _ _ => ⟨rfl,rfl⟩⟩
  have seen := start.follow v held l
  have grid := (Lifetime.grid w root l).elim (fun same => by rw [same];exact aligned) id
  exact ⟨seen,fun late _ _ on' cut count test => wait v h (Reach.trace v l).valid (seen.raw late)
    on' cut grid (Ramp.nonnegative w root l pos) sdf count test⟩

end FirstLock.RawLaunch
