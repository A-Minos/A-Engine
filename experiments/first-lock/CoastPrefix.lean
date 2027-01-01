import CoastLine
import OrbitSchedule

/- Cheapest legal same-frame partition of a prefix. Consecutive
   differences price virtual cuts; the edge inequality prices a real
   uncut wait, including an interval starting part-way through a frame. -/
namespace FirstLock
open Scalar CoastLine Aperture
open Agenda (here)
open BoundaryFlight.Stride (sharp)

variable {root s : State} {w : World} {b : Body} {d : Fin 10}
  {g : Scalar} {i j n t : Nat}

def CoastWave.rate (root : State) (t : Nat) := OrbitSchedule.rateAt root (here root+t)

namespace CoastPrefix

def quote (g : Scalar) (n : Nat) : Int := (g*100000*int n+frac 4999 10000).floor

-- The price is rounded once for the entire interval. Bound the two
-- binary multiplications and addition separately, in microcells.
theorem accuracy (speed : Speed g) (len : n ≤ 10) :
    -50012*(scale:Int) ≤ 100000*(quote g n*scale-100000*((n:Int)*g.units)) ∧
    100000*(quote g n*scale-100000*((n:Int)*g.units)) ≤ 49992*(scale:Int) := by
  have low := speed.1
  have cap : g.units ≤ 4*(scale:Int) := Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have unit : (100000:Scalar).units = 100000*(scale:Int) := by decide
  have raw := precision (g.units*(100000:Scalar).units) scale (by decide)
    (by simp only [unit,scale,Nat.reducePow] at cap ⊢;omega)
  change _ ≤ (g*100000).units*scale ∧ (g*100000).units*scale ≤ _ at raw
  rw [unit] at raw
  have range : -1*(scale:Int) ≤ (g*100000).units ∧ (g*100000).units ≤ 400001*(scale:Int) := by
    simp only [scale,quantum,Nat.reducePow] at raw cap ⊢;omega
  have lo := Int.mul_le_mul_of_nonneg_left range.1 (Int.ofNat_nonneg n)
  have hi := Int.mul_le_mul_of_nonneg_left range.2 (Int.ofNat_nonneg n)
  have prod := precision ((g*100000).units*(int n).units) scale (by decide)
    (by rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm _ (n:Int)]
        simp only [scale,Nat.reducePow] at lo hi ⊢;omega)
  change _ ≤ (g*100000*int n).units*scale ∧ (g*100000*int n).units*scale ≤ _ at prod
  rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm _ (n:Int)] at prod
  have pad : 499899*(scale:Int) ≤ 1000000*(frac 4999 10000).units ∧
      1000000*(frac 4999 10000).units ≤ 499901*(scale:Int) := by decide
  have add := precision ((g*100000*int n).units+(frac 4999 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at prod lo hi pad ⊢;omega)
  change _ ≤ (g*100000*int n+frac 4999 10000).units*1 ∧
    (g*100000*int n+frac 4999 10000).units*1 ≤ _ at add
  have travel : 100000*g.units-quantum ≤ (g*100000).units ∧
      (g*100000).units ≤ 100000*g.units+quantum := by
    simp only [scale,quantum,Nat.reducePow] at raw ⊢;omega
  have a := Int.mul_le_mul_of_nonneg_left travel.1 (Int.ofNat_nonneg n)
  have z := Int.mul_le_mul_of_nonneg_left travel.2 (Int.ofNat_nonneg n)
  rw [Int.mul_sub,Int.mul_left_comm (n:Int) 100000] at a
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 100000] at z
  rw [show quote g n = (g*100000*int n+frac 4999 10000).units/(scale:Int) by rfl]
  simp only [scale,quantum,Nat.reducePow] at prod add pad a z ⊢;omega

-- In particular a single beat costs at most high-1. Removing a beat
-- from the last interval saves at least the old (.0499) steady price.
theorem edges (speed : Speed g) (len : n < 10) :
    natural g ≤ quote g (n+1)-quote g n ∧ quote g 1 ≤ upper g-1 := by
  have old := prices speed
  have first := accuracy (n:=1) speed (by decide)
  have before := accuracy (n:=n) speed (by omega)
  have after := accuracy (n:=n+1) speed (by omega)
  rw [Int.ofNat_succ,Int.add_mul,Int.one_mul] at after
  have near := Int.mul_le_mul_of_nonneg_left old.1 (Int.ofNat_nonneg n)
  rw [Int.mul_left_comm (n:Int) 100000,Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm (n:Int) 100000] at near
  have afterLow : ((n:Int)*natural g+natural g) ≤ quote g (n+1) := by
    simp only [scale,Nat.reducePow] at near after old ⊢;omega
  constructor
  · by_cases far : 10*(scale:Int) ≤ 100000*(100000*g.units-natural g*scale)
    · simp only [scale,Nat.reducePow] at far before after;omega
    · have tight := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_of_not_ge far)) (Int.ofNat_nonneg n)
      rw [Int.mul_left_comm (n:Int) 100000,Int.mul_sub,Int.mul_left_comm (n:Int) 100000,
        ←Int.mul_assoc (n:Int) (natural g)] at tight
      simp only [scale,Nat.reducePow] at tight before;omega
  · simp only [scale,Int.ofNat_one,Int.one_mul,Nat.reducePow] at old first;omega

theorem charged (speed : Speed s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false)
    (fly : OrbitEntry.Flight w s.body b (distance w s d)) :
    quote s.gravity (d.val+1)+(d.val+1:Int)*boost s.body.turns.val ≤ displacement s.body b := by
  have cap : s.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have sample := OrbitEntry.travel_error (w:=w) aligned legal plain ⟨speed.1,cap⟩
  have raw := (accuracy (n:=d.val+1) speed (by omega)).2
  unfold BoundaryFlight.Stride.rate at sample
  rw [Int.min_eq_left cap,Int.mul_add,Int.mul_left_comm _ 2,←Int.mul_assoc _ _ (scale:Int)] at sample
  apply Int.le_trans _ (rounded fly).1
  unfold boost
  rw [←Int.mul_assoc]
  rw [Int.ofNat_succ] at raw
  simp only [sharp,scale,Nat.reducePow] at raw sample ⊢;omega

def best (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | i+1 => min (best f i) (f (i+1))

private theorem best_le (f : Nat → Int) (fit : i ≤ n) : best f n ≤ f i := by
  induction fit with
  | refl => cases i <;> simp [best] <;> omega
  | step _ ih => rw [best];omega

private theorem best_hit (f : Nat → Int) (n : Nat) : ∃ i, i ≤ n ∧ best f n = f i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨i,fit,hit⟩ := ih
    rw [best]
    by_cases cheaper : best f n ≤ f (n+1)
    · exact ⟨i,by omega,by omega⟩
    · exact ⟨n+1,by omega,by omega⟩

-- Slot t may end a wait starting i slots earlier, 0 ≤ i ≤ slot.
-- Only already-written entries are used by the recurrence.
private def table (root : State) : Nat → Nat → Int
  | 0 => fun _ => 0
  | t+1 =>
    let prev := table root t
    let low := best (fun i => prev (t-i)+quote (CoastWave.rate root t) (i+1)) (min t ((here root+t)%10))
    fun j => if j = t+1 then low else prev j

def paid (root : State) (t : Nat) := table root t t

def debit (root : State) (t : Nat) := paid root (t+1)-paid root t

private theorem earlier (fit : i ≤ t) : table root t i = paid root i := by
  induction fit with
  | refl => rfl
  | step h ih => rw [table];dsimp only;rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))];exact ih

theorem recurrence (root : State) (t : Nat) : paid root (t+1) =
    best (fun i => paid root (t-i)+quote (CoastWave.rate root t) (i+1)) (min t ((here root+t)%10)) := by
  unfold paid at *
  rw [table];dsimp only;rw [if_pos rfl]
  have prev (i : Nat) : table root t (t-i) = table root (t-i) (t-i) := earlier (by omega)
  simp only [prev]

theorem rate_inside (frame : (here root+t)%10+n ≤ 10) (early : i < n) :
    CoastWave.rate root (t+i) = CoastWave.rate root t := by
  unfold CoastWave.rate OrbitSchedule.rateAt
  rw [show (here root+(t+i))/10 = (here root+t)/10 by omega]

theorem interval (frame : (here root+t)%10+n ≤ 10) :
    paid root (t+n)-paid root t ≤ quote (CoastWave.rate root t) n := by
  cases n with
  | zero =>
    have zero : quote (CoastWave.rate root t) 0 = 0 := by
      unfold quote;rw [Int.ofNat_zero]
      rw [show (CoastWave.rate root t*100000*int 0) = 0 by
        change round (_*(int 0).units) scale = _;rw [show (int 0).units = 0 by decide,Int.mul_zero];decide]
      decide
    rw [zero,Nat.add_zero,Int.sub_self];decide
  | succ n =>
    rw [Nat.add_succ,recurrence]
    have h := best_le (fun i => paid root (t+n-i)+quote (CoastWave.rate root (t+n)) (i+1))
      (show n ≤ min (t+n) ((here root+(t+n))%10) by omega)
    rw [rate_inside frame (Nat.lt_succ_self _)] at h ⊢
    simp only [Nat.add_sub_cancel] at h;omega

theorem step (speed : Speed (CoastWave.rate root t)) :
    natural (CoastWave.rate root t) ≤ debit root t ∧ debit root t ≤ quote (CoastWave.rate root t) 1 := by
  refine ⟨?_,interval (n:=1) (by omega)⟩
  obtain ⟨i,fit,hit⟩ := best_hit (fun i => paid root (t-i)+quote (CoastWave.rate root t) (i+1))
    (min t ((here root+t)%10))
  have frame : (here root+(t-i))%10+(i+1) ≤ 10 := by omega
  have before := interval (t:=t-i) (root:=root) (n:=i) (by omega)
  have same := rate_inside frame (Nat.lt_succ_self i)
  rw [show t-i+i = t by omega] at same before
  rw [←same] at before
  have := (edges (n:=i) speed (by omega)).1
  unfold debit;rw [recurrence];omega

theorem initial (root : State) : debit root 0 = quote (CoastWave.rate root 0) 1 := by
  simp [debit,recurrence,best];omega

-- Nonnegative differences, the same three-cell spread budget, and
-- plenty of space in the u32 prefix accumulator over twenty beats.
theorem width (speed : Speed (CoastWave.rate root t)) :
    0 ≤ debit root t ∧ debit root t ≤ 400000 ∧
    1 ≤ upper (CoastWave.rate root t)-debit root t ∧
      upper (CoastWave.rate root t)-debit root t ≤ 3 := by
  have cap : (CoastWave.rate root t).units ≤ 4*(scale:Int) :=
    Int.le_trans (Int.le_of_lt speed.2) (by decide)
  have high := (accuracy (n:=1) speed (by decide)).2
  have bounds := prices speed
  have right := (edges (n:=0) speed (by decide)).2
  have cost := step speed
  simp only [scale,Nat.reducePow,Int.ofNat_one,Int.one_mul] at high cap;omega

theorem range (speed : ∀ i, i < t → Speed (CoastWave.rate root i)) :
    0 ≤ paid root t ∧ paid root t ≤ (t:Int)*400000 := by
  induction t with
  | zero => change 0 ≤ (0:Int) ∧ _;simp [paid,table]
  | succ t ih =>
    have prior := ih (fun i early => speed i (by omega))
    have next := width (speed t (by omega))
    unfold debit at next;omega

-- Also bound every candidate *before* taking the minimum: neither
-- the cast from binary64 nor the u32 addition can saturate or wrap.
theorem candidate (speed : ∀ j, j ≤ t → Speed (CoastWave.rate root j)) (window : t < 20)
    (choice : i ≤ min t ((here root+t)%10)) :
    let edge := quote (CoastWave.rate root t) (i+1)
    0 ≤ edge ∧ edge ≤ 4000000 ∧
      0 ≤ paid root (t-i)+edge ∧ paid root (t-i)+edge ≤ 8000000 := by
  have valid := speed t (Nat.le_refl _)
  have cost := accuracy (n:=i+1) valid (by omega)
  have cap : (CoastWave.rate root t).units ≤ 4*(scale:Int) :=
    Int.le_trans (Int.le_of_lt valid.2) (by decide)
  have high := Int.mul_le_mul_of_nonneg_left cap (Int.ofNat_nonneg (i+1))
  have low := Int.mul_nonneg (Int.ofNat_nonneg (i+1)) valid.1
  have prior := range (root:=root) (t:=t-i) (fun j early => speed j (by omega))
  dsimp only
  simp only [scale,Nat.reducePow] at cost high;omega

theorem segment (speed : Speed s.gravity) (same : s.gravity = CoastWave.rate root t)
    (frame : (here root+t)%10+(d.val+1) ≤ 10) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false)
    (fly : OrbitEntry.Flight w s.body b (distance w s d)) :
    paid root (t+(d.val+1))-paid root t+(d.val+1:Int)*boost s.body.turns.val ≤
      displacement s.body b := by
  have low := interval frame
  rw [←same] at low
  exact Int.le_trans (Int.add_le_add_right low _) (charged speed aligned legal plain fly)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let root := {OrbitEntry.opening with now:=0,gravity:=frac 304999945 100000000}
    natural root.gravity = 304999 ∧ paid root 9 = 2745000 ∧
    debit root 9 = 304999 ∧ paid root 10 = 3049999 := by
  dsimp only;decide

end CoastPrefix
end FirstLock
