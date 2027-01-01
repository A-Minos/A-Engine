import CoastPrefix

/- Odd-entry screen. Measure the drift of the full-charge step from
   two rows per beat. Every lower charge differs by whole .05 lanes,
   apart from the bounded binary error already in the two probes. -/
namespace FirstLock.SwingDrift
open Scalar Aperture
open Agenda (here)
open CoastWave (rate)
open CoastLine (Speed)
open BoundaryFlight.Stride (sharp)

variable {root s : State} {w : World} {d : Fin 10} {x y : Scalar} {t : Nat} {a : Int}

-- Keep the order of the two endpoint divisions and both boost
-- multiplications in reverse::flight. The highest charge adds 33 lanes.
def launch (root : State) (t n : Nat) :=
  let sub := (here root+t)%10*5
  let dt := frac (sub+5*n) 50-frac sub 50
  rate root t*dt+frac 1 2*dt*int 33

def rebate (s : State) (d : Fin 10) :=
  ((d.val+1:Int)*(33-((s.body.turns.val-30:Nat):Int)))*50000

private def full (s : State) := {s with body:={s.body with turns:=63},soft:=false}

private theorem clock (aligned : s.now.val%5 = 0) (time : here s = here root+t)
    (same : s.gravity = rate root t) :
    launch root t (d.val+1) = distance w (full s) d := by
  have sub : (here root+t)%10*5 = s.now.val%50 := by unfold here at *;omega
  have stop : s.now.val%50+5*(d.val+1) = endTick s d-s.now.val+s.now.val%50 := by unfold endTick;omega
  simp only [launch,sub,stop,←same,distance,fallDistance,duration,full]
  rfl

theorem full_speed (aligned : s.now.val%5 = 0) (time : here s = here root+t)
    (same : s.gravity = rate root t) (plain : s.soft = false) (charged : s.body.turns.val = 63) :
    launch root t (d.val+1) = distance w s d := by
  rw [clock (w:=w) aligned time same]
  simp only [distance,fallDistance,full,plain,charged];rfl

-- Subtract the two physical estimates before rounding to cells.
-- A ten-beat interval needs no larger error than a one-beat interval.
private theorem relative (speed : Speed s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) :
    let z := distance w (full s) d
    0 ≤ z.units ∧ z.units ≤ 21*(scale:Int) ∧
    (1000000*z.units-1000000*(distance w s d).units-rebate s d*scale).natAbs*100000 ≤ scale := by
  have cap : s.gravity.units ≤ 4*(scale:Int) := Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have limit : s.gravity.units ≤ 400*(scale:Int) := Int.le_trans cap (by decide)
  have lo := OrbitEntry.travel_error (w:=w) aligned legal plain ⟨speed.1,limit⟩
  have hi := OrbitEntry.travel_error (w:=w) (s:=full s) aligned legal rfl ⟨speed.1,limit⟩
  have r : BoundaryFlight.Stride.rate (full s) = 2*s.gravity.units+33*scale := by
    unfold BoundaryFlight.Stride.rate;dsimp only [full];rw [Int.min_eq_left limit];rfl
  rw [r,Int.mul_add,Int.mul_left_comm _ 2] at hi
  unfold BoundaryFlight.Stride.rate at lo
  rw [Int.min_eq_left limit,Int.mul_add,Int.mul_left_comm _ 2,←Int.mul_assoc _ _ (scale:Int)] at lo
  have bot := Int.mul_nonneg (show 0 ≤ (d.val+1:Int) by omega) speed.1
  have top := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ (d.val+1:Int) by omega)
  dsimp only;unfold rebate;rw [Int.mul_sub]
  simp only [scale,Nat.reducePow] at top hi lo ⊢;omega

structure Band where
  low : Int
  high : Int

def probes (y : Scalar) : Band :=
  ⟨(y*1000000+frac 4999 10000).floor,(y*1000000+frac 5001 10000).floor⟩

-- Before the integer nudge, the exact carry fits between the two
-- padded prices. The estimate is on the entire cut, not per beat.
theorem bracket (range : 0 ≤ y.units ∧ y.units ≤ 21*(scale:Int))
    (close : (1000000*y.units-1000000*x.units-a*scale).natAbs*100000 ≤ scale) :
    0 ≤ (probes y).low ∧ (probes y).low ≤ sharp x.units+a ∧
    -sharp (-x.units)+a ≤ (probes y).high ∧ (probes y).high ≤ 21000000 := by
  have prod := precision (y.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at range ⊢;omega)
  change _ ≤ (y*1000000).units*scale ∧ (y*1000000).units*scale ≤ _ at prod
  rw [million] at prod
  have left : 499899*(scale:Int) ≤ 1000000*(frac 4999 10000).units ∧
      1000000*(frac 4999 10000).units ≤ 499901*(scale:Int) := by decide
  have right : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      1000000*(frac 5001 10000).units ≤ 500101*(scale:Int) := by decide
  have lo := precision ((y*1000000).units+(frac 4999 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at left range prod ⊢;omega)
  have hi := precision ((y*1000000).units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at right range prod ⊢;omega)
  change _ ≤ (y*1000000+frac 4999 10000).units*1 ∧ (y*1000000+frac 4999 10000).units*1 ≤ _ at lo
  change _ ≤ (y*1000000+frac 5001 10000).units*1 ∧ (y*1000000+frac 5001 10000).units*1 ≤ _ at hi
  rw [show (probes y).low = (y*1000000+frac 4999 10000).units/(scale:Int) by rfl,
    show (probes y).high = (y*1000000+frac 5001 10000).units/(scale:Int) by rfl]
  simp only [scale,quantum,sharp,Nat.reducePow] at *;omega

theorem prices (speed : Speed s.gravity) (aligned : s.now.val%5 = 0)
    (time : here s = here root+t) (same : s.gravity = rate root t)
    (legal : legalCut s d) (plain : s.soft = false) :
    let edge := probes (launch root t (d.val+1))
    edge.low ≤ sharp (distance w s d).units+rebate s d ∧
      -sharp (-(distance w s d).units)+rebate s d ≤ edge.high := by
  rw [clock (w:=w) aligned time same]
  obtain ⟨lo,hi,close⟩ := relative (w:=w) speed aligned legal plain
  have h := bracket ⟨lo,hi⟩ close
  exact ⟨h.2.1,h.2.2.1⟩

-- The witness reconstructs a lower integer row and optionally adds
-- one millionth before the first whole probe. At every board height
-- these two encodings agree bit-for-bit after that probe.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem zero_one {r : Int} (range : -2 ≤ r ∧ r ≤ 41) :
    advanceY (int (r-1)) 1 = advanceY (int (r-1)+int 1/1000000) 1 := by
  have all : ∀ i : Fin 44, let base := int ((i.val:Int)-3); advanceY base 1 =
      advanceY (base+int 1/1000000) 1 := by decide
  have cast := Int.toNat_of_nonneg (show 0 ≤ r+2 by omega)
  have eq := all ⟨(r+2).toNat,by omega⟩
  dsimp only at eq
  rw [show ((r+2).toNat:Int)-3 = r-1 by omega] at eq;exact eq

end FirstLock.SwingDrift
