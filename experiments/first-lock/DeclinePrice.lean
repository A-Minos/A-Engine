import GateLoss

/- Price decline in positive microcells. Each whole wait rounds only
   once. Its shortfall is relative to full charge, excluding the
   integral .05 lanes of the missing turns and any endpoint nudge. -/
namespace FirstLock.DeclinePrice
open Scalar Aperture
open OrbitEntry (minimum Flight rows)
open BoundaryFlight.Stride (cell cell_range sharp)
open SwingDrift (rebate)

variable {w : World} {s : State} {b : Body} {d : Fin 10} {g : Scalar} {n : Nat}

def short (g : Scalar) := (2-minimum g 63)*1000000

def raw (g : Scalar) (n : Nat) := short g*int n

def lower (g : Scalar) (n : Nat) := (raw g n+frac 4999 10000).floor

def upper (g : Scalar) (n : Nat) := (raw g n+frac 5001 10000).floor

-- One beat, in units of the smallest positive binary64 number.
def ideal (g : Scalar) : Int := 350000*scale-100000*g.units

def Gravity (g : Scalar) := 0 ≤ g.units ∧ g < frac 7 2

private theorem single (speed : Gravity g) :
    (1000000*((short g).units-ideal g)).natAbs ≤ 3*scale := by
  have cap : g.units ≤ 4*(scale:Int) := Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have lo := speed.1
  let v := minimum g 63
  have estimate := OrbitEntry.probe_error (g:=g) (i:=63) (by decide)
    ⟨lo,Int.le_trans cap (by decide)⟩
  change (20*v.units-(2*g.units+33*scale)).natAbs*100000000000 ≤ 3*scale at estimate
  have two : (2:Scalar).units = 2*(scale:Int) := by decide
  let diff := (2:Scalar).units-v.units
  let i := diff/(↑(2^1032:Nat):Int)
  have rounded := round_lattice 1032 (by decide) diff 1 i (i+1) (by decide)
    (by simp only [diff,two,scale,Nat.reducePow] at cap estimate ⊢;omega)
    (by simp only [i,Nat.reducePow];omega) (by simp only [i,Nat.reducePow];omega)
  change i*↑(2^1032:Nat) ≤ (2-v).units ∧ (2-v).units ≤ (i+1)*↑(2^1032:Nat) at rounded
  have product := precision ((2-v).units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [i,diff,two,scale,Nat.reducePow] at cap estimate rounded ⊢;omega)
  change _ ≤ (short g).units*scale ∧ (short g).units*scale ≤ _ at product
  rw [million] at product
  simp only [i,diff,two,ideal,quantum,scale,Nat.reducePow] at rounded product estimate ⊢;omega

-- Through ten beats the full-price error is at most .000032 cell,
-- leaving room for the actual gravity sample and .49995 rounding.
theorem accuracy (speed : Gravity g) (len : n ≤ 10) :
    1000000*(lower g n*scale-(n:Int)*ideal g) ≤ 499933*(scale:Int) ∧
    1000000*(upper g n*scale-(n:Int)*ideal g) ≥ -499933*(scale:Int) ∧
    0 ≤ lower g n ∧ lower g n ≤ upper g n ∧ upper g n ≤ 3500000 ∧
    1000000*((n:Int)*ideal g-lower g n*scale) ≤ 500133*(scale:Int) ∧
    1000000*(upper g n*scale-(n:Int)*ideal g) ≤ 500133*(scale:Int) := by
  have cap : g.units ≤ (frac 7 2).units := Int.le_of_lt speed.2
  have range : 0 ≤ ideal g ∧ ideal g ≤ 350000*(scale:Int) := by
    have low := speed.1
    have half : 2*(frac 7 2).units = 7*(scale:Int) := by decide
    unfold ideal;omega
  have min := Int.mul_nonneg (Int.ofNat_nonneg n) range.1
  have max := Int.mul_le_mul_of_nonneg_left range.2 (Int.ofNat_nonneg n)
  have near := single speed
  have error : ((n:Int)*(1000000*((short g).units-ideal g))).natAbs ≤ 30*scale := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat];have := Nat.mul_le_mul len near;omega
  rw [Int.mul_left_comm (n:Int) 1000000,Int.mul_sub] at error
  have prod := precision ((short g).units*(int n).units) scale (by decide)
    (by rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm _ (n:Int)]
        simp only [scale,Nat.reducePow] at max error ⊢;omega)
  change _ ≤ (raw g n).units*scale ∧ (raw g n).units*scale ≤ _ at prod
  rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm _ (n:Int)] at prod
  have left : 499899*(scale:Int) ≤ 1000000*(frac 4999 10000).units ∧
      1000000*(frac 4999 10000).units ≤ 499901*(scale:Int) := by decide
  have right : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      1000000*(frac 5001 10000).units ≤ 500101*(scale:Int) := by decide
  have a := precision ((raw g n).units+(frac 4999 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at left max error prod ⊢;omega)
  have z := precision ((raw g n).units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at right max error prod ⊢;omega)
  change _ ≤ (raw g n+frac 4999 10000).units*1 ∧ (raw g n+frac 4999 10000).units*1 ≤ _ at a
  change _ ≤ (raw g n+frac 5001 10000).units*1 ∧ (raw g n+frac 5001 10000).units*1 ≤ _ at z
  rw [show lower g n = (raw g n+frac 4999 10000).units/(scale:Int) by rfl,
    show upper g n = (raw g n+frac 5001 10000).units/(scale:Int) by rfl]
  simp only [scale,quantum,Nat.reducePow] at error max prod left right a z ⊢;omega

def Enabled (g : Scalar) :=
  Gravity g ∧ 1 ≤ lower g 1 ∧ lower g 1 < 50000

theorem least (active : Enabled g) (len : 1 ≤ n ∧ n ≤ 10) : lower g 1 ≤ lower g n := by
  have one := (accuracy (n:=1) active.1 (by decide)).1
  have pos := active.2.1
  have floor : 0 ≤ (short g).units := by
    have near := single active.1
    simp only [Int.ofNat_one,Int.one_mul,scale,Nat.reducePow] at one near;omega
  have order : (int (↑(1:Nat):Int)).units ≤ (int n).units := by
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have prod : (raw g 1).units ≤ (raw g n).units :=
    TurnTravel.ordered (Int.mul_le_mul_of_nonneg_left order floor) (by decide)
  have moved : (raw g 1+frac 4999 10000).units ≤ (raw g n+frac 4999 10000).units :=
    TurnTravel.ordered (Int.add_le_add_right prod _) (by decide)
  change _/(scale:Int) ≤ _/(scale:Int)
  simp only [scale,Nat.reducePow];omega

-- On a one-beat tie the rounded upper price already exceeds the
-- ideal per-beat deficit. Therefore even an unsplit longer interval
-- cannot charge more than this many cells per beat.
theorem tied (active : Enabled g) (tie : lower g 1 ≠ upper g 1) (len : 1 ≤ n ∧ n ≤ 10) :
    upper g n ≤ (n:Int)*upper g 1 := by
  obtain ⟨_,_,_,order,_,hi,_⟩ := accuracy (n:=1) active.1 (by decide)
  have unit : ideal g ≤ upper g 1*scale := by
    simp only [Int.ofNat_one,Int.one_mul,scale,Nat.reducePow] at hi ⊢;omega
  have bound := Int.mul_le_mul_of_nonneg_left unit (Int.ofNat_nonneg n)
  rw [←Int.mul_assoc] at bound
  have high := (accuracy active.1 len.2).2.2.2.2.2.2
  simp only [scale,Nat.reducePow] at bound high;omega

-- Removing missing turns changes the distance by an integer lane to
-- within the error of the *one* sampled physical duration.
private theorem distance_error (speed : Gravity s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) :
    let n := (d.val+1:Int)
    let x := distance w s d
    (1000000*((n*2000000-rebate s d)*scale-1000000*x.units-n*ideal s.gravity)).natAbs ≤ 2*scale := by
  have cap : s.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have paid := OrbitEntry.travel_error (w:=w) aligned legal plain ⟨speed.1,cap⟩
  let n := (d.val+1:Int)
  let c := ((s.body.turns.val-30:Nat):Int)
  have eq : BoundaryFlight.Stride.rate s = 2*s.gravity.units+c*scale := by
    unfold BoundaryFlight.Stride.rate;rw [Int.min_eq_left cap]
  rw [eq,Int.mul_add,Int.mul_left_comm n 2,←Int.mul_assoc n c] at paid
  dsimp only [rebate,ideal]
  rw [Int.mul_sub n 33,Int.mul_sub n (350000*scale),Int.mul_left_comm n 100000]
  simp only [n,c,scale,Nat.reducePow] at paid ⊢;omega

private theorem charged (speed : Gravity s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (full : s.body.turns.val = 63) :
    let n := (d.val+1:Int)
    (1000000*(n*2000000*scale-1000000*(distance w s d).units-n*ideal s.gravity)).natAbs ≤ 2*scale := by
  have sample := distance_error (w:=w) speed aligned legal plain
  dsimp only at sample ⊢
  rw [rebate,full,show 33-((63-30:Nat):Int) = 0 by decide,Int.mul_zero,Int.zero_mul,Int.sub_zero] at sample
  exact sample

-- All full-charge cuts need clearance for exactly two rows per beat.
-- Even one rounded cell of minimum loss puts the ideal rate more
-- than half a cell below two rows, strictly beyond the binary error.
theorem full_span (active : Enabled s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (full : s.body.turns.val = 63) :
    let n := (d.val+1:Int)
    let x := distance w s d
    (2*n-1)*scale < x.units ∧ x.units < 2*n*scale := by
  have sample := charged (w:=w) active.1 aligned legal plain full
  dsimp only at sample ⊢
  have range : (scale:Int)/2 ≤ ideal s.gravity ∧ ideal s.gravity ≤ 50000*(scale:Int) := by
    have one := accuracy (n:=1) active.1 (by decide)
    have := active.2
    simp only [Int.ofNat_one,Int.one_mul,scale,Nat.reducePow] at one ⊢;omega
  have pos : 0 ≤ (d.val+1:Int) := by omega
  have left := Int.mul_le_mul_of_nonneg_left range.1 pos
  have right := Int.mul_le_mul_of_nonneg_left range.2 pos
  simp only [scale,Nat.reducePow] at left right sample ⊢;omega

theorem payment (speed : Gravity s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (fly : Flight w s.body b (distance w s d)) :
    ∃ loss : Int, lower s.gravity (d.val+1) ≤ loss ∧ loss ≤ upper s.gravity (d.val+1) ∧
      let rawEnd := cell s.body+(d.val+1:Int)*2000000-rebate s d-loss-rows s.body b*1000000
      0 ≤ rawEnd ∧ rawEnd < 1000000 ∧ cell b = max 1 rawEnd := by
  obtain ⟨_,_,k,lo,hi,rem⟩ := fly
  have sample := distance_error (w:=w) speed aligned legal plain
  have price := accuracy (n:=d.val+1) speed (by omega)
  rw [Int.ofNat_succ] at price
  refine ⟨(d.val+1:Int)*2000000-rebate s d-k,?_,?_,?_⟩
  · simp only [sharp,scale,Nat.reducePow] at hi price sample;omega
  · simp only [sharp,scale,Nat.reducePow] at lo price sample;omega
  · dsimp only at rem ⊢;omega

-- This side of the 1.5-microcell boundary does not require positive
-- decline. A single beat reaches exactly two rows, even from cell
-- one; an uncut longer wait needs at least four clear rows.
theorem closed (speed : Gravity s.gravity) (cheap : upper s.gravity 1 ≤ 1)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d)
    (plain : s.soft = false) (full : s.body.turns.val = 63)
    (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (fly : Flight w s.body b (distance w s d)) :
    2 ≤ rows s.body b ∧ rows s.body b ≤ 2*(d.val+1:Int) ∧
      2*(d.val+1) ≤ Timed.clearance w 41 s.body.pose := by
  have sample := charged (w:=w) speed aligned legal plain full
  dsimp only at sample
  have bound : 1000000*ideal s.gravity ≤ 1499933*(scale:Int) := by
    have one := (accuracy (n:=1) speed (by decide)).2.1
    simp only [Int.ofNat_one,Int.one_mul,scale,Nat.reducePow] at one ⊢;omega
  have total := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ (d.val+1:Int) by omega)
  rw [Int.mul_left_comm _ 1000000] at total
  have high : rows s.body b ≤ 2*(d.val+1:Int) := by
    obtain ⟨k,lo,_,rem⟩ := payment speed aligned legal plain fly
    dsimp only at rem
    rw [rebate,full,show 33-((63-30:Nat):Int) = 0 by decide,Int.mul_zero,Int.zero_mul] at rem
    have := (accuracy (n:=d.val+1) speed (by omega)).2.2.1
    have := cell_range s.body
    omega
  refine ⟨OrbitSchedule.compensate fly 2 ?_,high,?_⟩ <;>
    simp only [scale,Nat.reducePow] at total sample fit ⊢ <;> omega

end FirstLock.DeclinePrice
