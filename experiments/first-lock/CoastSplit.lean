import CoastPrefix

/- Project one real wait onto virtual beats. First reserve every
   prefix debit, then spend the excess as early as each beat's upper
   limit permits. These virtual points are not physical wait cuts. -/
namespace FirstLock.CoastSplit
open Scalar CoastLine CoastPrefix Aperture
open Agenda (here)
open CoastWave (rate)
open BoundaryFlight.Stride (cell)
open OrbitEntry (rows minimum)

variable {w : World} {root s : State} {b c : Body} {d : Fin 10}
  {g : Scalar} {n t i charge : Nat}

def roof (g : Scalar) (charge : Nat) :=
  let high := upper g+boost charge
  if g < frac 7 2 then min high 2000000 else high

def due (root : State) (t charge i : Nat) :=
  CoastPrefix.paid root (t+i)-CoastPrefix.paid root t+(i:Int)*boost charge

def cut (root : State) (t : Nat) (b c : Body) (n i : Nat) :=
  let carry := due root t b.turns.val
  cell b + min ((i:Int)*roof (rate root t) b.turns.val) (displacement b c-carry n+carry i)

structure Budget (root : State) (t : Nat) (b c : Body) (n : Nat) : Prop where
  speed : Speed (rate root t)
  frame : (here root+t)%10+n ≤ 10
  steady : 1000000 ≤ natural (rate root t)+boost b.turns.val
  physical : Bounds (rate root t) b.turns.val n (displacement b c)
  covered : due root t b.turns.val n ≤ displacement b c

theorem budget (speed : Speed s.gravity) (same : s.gravity = rate root t)
    (one : 1 ≤ minimum s.gravity s.body.turns.val) (frame : (here root+t)%10+(d.val+1) ≤ 10)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : OrbitEntry.Flight w s.body c (distance w s d)) : Budget root t s.body c (d.val+1) := by
  refine ⟨same ▸ speed,frame,?_,?_,?_⟩
  · rw [←same];exact natural_min speed one
  · rw [←same];exact physical speed one aligned legal plain fly
  · rw [due,Int.ofNat_succ];exact segment speed same frame aligned legal plain fly

private theorem ceiling (speed : Speed g) (cap : charge ≤ 63) :
    quote g 1+boost charge ≤ roof g charge := by
  have high := (edges (n:=0) speed (by decide)).2
  unfold roof;dsimp only;split
  · rename_i narrow
    have raw := (accuracy (n:=1) speed (by decide)).2
    change g.units < (frac 7 2).units at narrow
    rw [show (frac 7 2).units = 7*↑(2^1073:Nat) by decide] at narrow
    simp only [scale,Int.ofNat_one,Int.one_mul,Nat.reducePow,boost] at narrow raw ⊢;omega
  · omega

private theorem Budget.high (h : Budget root t b c n) :
    displacement b c ≤ (n:Int)*roof (rate root t) b.turns.val := by
  have hi := h.physical.hi
  unfold roof;dsimp only;split
  · rename_i narrow
    have two := h.physical.stop narrow
    by_cases room : upper (rate root t)+boost b.turns.val ≤ 2000000
    · rw [Int.min_eq_left room];exact hi
    · rw [Int.min_eq_right (Int.le_of_lt (Int.lt_of_not_ge room))];exact two
  · exact hi

private theorem due_step (root : State) (t charge i : Nat) :
    due root t charge (i+1) = due root t charge i + (debit root (t+i)+boost charge) := by
  unfold due debit;rw [Int.ofNat_succ,Int.add_mul,Int.one_mul,←Nat.add_assoc];omega

private theorem local_price (h : Budget root t b c n) (early : i < n) :
    natural (rate root t) ≤ debit root (t+i) ∧ debit root (t+i) ≤ quote (rate root t) 1 := by
  have eq := rate_inside h.frame early
  have speed : Speed (rate root (t+i)) := by rw [eq];exact h.speed
  have next := CoastPrefix.step speed
  rw [eq] at next;exact next

-- The cheapest partition is no more expensive than repeated single
-- beats, even when the real wait does not start at the frame edge.
theorem singles (h : Budget root t b c n) (le : i ≤ n) :
    due root t b.turns.val i ≤ (i:Int)*(quote (rate root t) 1+boost b.turns.val) := by
  induction i with
  | zero => simp [due]
  | succ i ih =>
    have old := ih (by omega)
    have price := local_price h (show i < n by omega)
    rw [due_step,Int.ofNat_succ,Int.add_mul,Int.one_mul];omega

theorem endpoints (h : Budget root t b c n) :
    cut root t b c n 0 = cell b ∧ cut root t b c n n = rows b c*1000000+cell c := by
  have zero : due root t b.turns.val 0 = 0 := by simp [due]
  have lo := h.covered
  have hi := h.high
  simp only [cut,zero,Int.ofNat_zero,Int.zero_mul,displacement] at lo hi ⊢;omega

theorem interpolate (h : Budget root t b c n) (early : i < n) :
    let delta := cut root t b c n (i+1)-cut root t b c n i
    Bounds (rate root t) b.turns.val 1 delta ∧ debit root (t+i)+boost b.turns.val ≤ delta := by
  have price := local_price h early
  have limit := ceiling h.speed (show b.turns.val ≤ 63 by omega)
  have cost :
      debit root (t+i)+boost b.turns.val ≤ cut root t b c n (i+1)-cut root t b c n i ∧
      cut root t b c n (i+1)-cut root t b c n i ≤ roof (rate root t) b.turns.val := by
    simp only [cut,due_step,Int.ofNat_succ,Int.add_mul,Int.one_mul];omega
  have down := h.steady
  dsimp only
  refine ⟨⟨?_,?_,?_,?_⟩,cost.1⟩
  · simp only [Int.ofNat_one,Int.one_mul];omega
  · simp only [Int.ofNat_one,Int.one_mul];unfold roof at cost;dsimp only at cost;split at cost <;> omega
  · omega
  · intro narrow;rw [roof] at cost;dsimp only at cost;rw [if_pos narrow] at cost;omega

-- An extra cell over the all-single price fits under the first cap
-- and is still available after reserving every remaining debit.
theorem opening_surplus (h : Budget root t b c n) (pos : 0 < n)
    (plus : (n:Int)*(quote (rate root t) 1+boost b.turns.val) < displacement b c) :
    cell b+debit root t+boost b.turns.val+1 ≤ cut root t b c n 1 := by
  have room : quote (rate root t) 1+boost b.turns.val < roof (rate root t) b.turns.val := by
    apply Int.lt_of_not_ge
    intro bad
    have impossible := Int.mul_le_mul_of_nonneg_left bad (Int.ofNat_nonneg n)
    have := h.high;omega
  have low := singles h (Nat.le_refl n)
  have one := local_price h pos
  have due1 : due root t b.turns.val 1 = debit root t+boost b.turns.val := by simp [due,debit]
  simp only [cut,due1,Int.ofNat_one,Int.one_mul,Nat.add_zero] at one ⊢;omega

-- A real two-beat wait beginning at slot one. Uniform ceiling
-- interpolation would spend 1555000 first, leaving only 1554999
-- for a second beat whose debit plus charge is 1555000.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let w : World := ⟨[1048576,0,0,0,0,0,0,0,0,0],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let s : State := ⟨⟨Pose.make .i 3 19,frac 35 2,coord (-1),.plain,15,55,31,0⟩,
      0,frac 3049996 1000000,false,true,0,false,false⟩
    let a := gravity w s 0
    let b := gravity w a 1
    let path := cut s 1 a.body b.body 2
    a.done = false ∧ b.done = false ∧ debit s 1 = 304999 ∧ debit s 2 = 305000 ∧
      displacement a.body b.body = 3109999 ∧ path 1-path 0 = 1554999 ∧ path 2-path 1 = 1555000 := by
  dsimp only;decide

end FirstLock.CoastSplit
