import SwingDrift

/- The signed coordinate needed before an odd terminal cut. Keep the
   missing full-charge turns in .05 lanes and ignore whole-row wraps.
   The low endpoint of a nonempty window may be negative. -/
namespace FirstLock.SwingReach
open Scalar Aperture SwingDrift
open Agenda (here)
open CoastWave (rate)
open CoastLine (Speed)
open OrbitEntry (Flight rows)
open BoundaryFlight.Stride (cell cell_range)

variable {root s : State} {w : World} {d : Fin 10} {b : Body}
  {t n last i j turns after : Nat} {x y z k bump : Int} {a r : Band}

def Cut (root : State) (last t n : Nat) :=
  0 < n ∧ t+n ≤ last ∧ (here root+t)%10+n ≤ 10

theorem cut (time : here s = here root+t) (legal : legalCut s d) (within : t+(d.val+1) ≤ last) :
    Cut root last t (d.val+1) := by
  refine ⟨by omega,within,?_⟩
  rw [←time]
  have le := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  unfold endTick at le;unfold here;omega

def nominal (n : Nat) := (n:Int)*2000000

def edge (root : State) (t n : Nat) := probes (launch root t n)

def deficit (n turns : Nat) := (n:Int)*(63-(turns:Int))

private theorem monotone (n : Nat) (raise : turns ≤ after) (cap : after ≤ 63) :
    0 ≤ deficit n after ∧ deficit n after ≤ deficit n turns := by
  unfold deficit
  exact ⟨Int.mul_nonneg (Int.ofNat_nonneg _) (by omega),
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _)⟩

-- Integer unwrapping of an actual cut. The last probe has already
-- rounded the distance; bump records exactly the integer nudge.
structure Travel (root : State) (t n turns : Nat) (x y rows k bump : Int) : Prop where
  price : (edge root t n).low ≤ k ∧ k ≤ (edge root t n).high
  raw : 0 ≤ x+k-deficit n turns*50000-rows*1000000 ∧
    x+k-deficit n turns*50000-rows*1000000 < 1000000
  endpoint : y = x+k-deficit n turns*50000-rows*1000000+bump
  nudge : bump = 0 ∨ bump = 1 ∧ y = 1

theorem travel (speed : Speed s.gravity) (aligned : s.now.val%5 = 0)
    (time : here s = here root+t) (same : s.gravity = rate root t)
    (legal : legalCut s d) (plain : s.soft = false) (charged : 30 ≤ s.body.turns.val)
    (fly : Flight w s.body b (distance w s d)) :
    ∃ k bump, Travel root t (d.val+1) s.body.turns.val (cell s.body) (cell b) (rows s.body b) k bump := by
  have price := prices (w:=w) speed aligned time same legal plain
  obtain ⟨_,_,k,lo,hi,rem⟩ := fly
  dsimp only at rem price
  refine ⟨k+rebate s d,if cell s.body+k-rows s.body b*1000000 = 0 then 1 else 0,?_⟩
  have equal : rebate s d = deficit (d.val+1) s.body.turns.val*50000 := by
    rw [rebate,deficit,Int.ofNat_succ,show 33-((s.body.turns.val-30:Nat):Int) = 63-s.body.turns.val by omega]
  constructor
  · unfold edge;omega
  · omega
  · split <;> omega
  · split <;> omega

def Includes (a b : Band) := a.low ≤ b.low ∧ b.high ≤ a.high

-- gap and spread use the upper end of the launch interval, so the
-- remaining deficit can only decrease the gap. Use Euclidean remainders
-- even when a.low lies above the launch or is negative.
def loss (amount : Int) (beats : Nat) :=
  ((amount+(beats:Int)*50000-1)/((beats:Int)*50000)).toNat

def limit (a r : Band) (beats : Nat) : Nat :=
  if a.low > a.high then 0 else
  let gap := (r.high-a.low)%1000000
  let spread := a.high-a.low+(r.high-r.low)
  if gap ≤ spread then 63
  else if beats = 0 ∨ gap%50000 > spread then 0
  else 63-loss (gap-spread) beats

private theorem loss_le (amount : 0 < x) (pos : 0 < n) :
    loss x n ≤ i ↔ x ≤ (i:Int)*((n:Int)*50000) := by
  have den : 0 < (n:Int)*50000 := by omega
  have iff := Int.ediv_lt_iff_lt_mul (a:=x+(n:Int)*50000-1) (b:=(i:Int)+1) den
  rw [Int.add_mul,Int.one_mul] at iff
  have cast := Int.toNat_of_nonneg ((Int.le_ediv_iff_mul_le den).mpr
    (show (0:Int)*((n:Int)*50000) ≤ x+(n:Int)*50000-1 by rw [Int.zero_mul];omega))
  unfold loss;omega

-- When the ceil branch runs, at most 20 whole lanes suffice to
-- pay the sub-row gap, so neither the u8 cast nor subtraction wraps.
theorem loss_bound (amount : 0 < x ∧ x < 1000000) (pos : 0 < n) : loss x n ≤ 20 := by
  rw [loss_le amount.1 pos];omega

private theorem admitted (ordered : r.low ≤ r.high) (paid : 30 ≤ turns) (cap : turns ≤ 63) :
    let gap := (r.high-a.low)%1000000
    let spread := a.high-a.low+(r.high-r.low)
    turns ≤ limit a r n ↔ a.low ≤ a.high ∧ gap%50000 ≤ spread ∧ gap ≤ spread+deficit n turns*50000 := by
  have nonneg := (monotone n (Nat.le_refl turns) cap).1
  dsimp only [limit]
  split
  · omega
  split
  · omega
  split
  · rename_i miss
    rcases miss with eq|off
    · subst n;simp only [deficit,Int.ofNat_zero,Int.zero_mul];omega
    · omega
  rename_i cost
  have pos : 0 < n := by omega
  have gate := loss_le (x:=(r.high-a.low)%1000000-(a.high-a.low+(r.high-r.low))) (i:=63-turns)
    (by omega) pos
  rw [Int.ofNat_sub cap,show (↑(63:Nat):Int) = 63 by rfl,←Int.mul_assoc,Int.mul_comm _ (n:Int)] at gate
  unfold deficit;omega

-- A signed window offers v, a launch contributes x, and each missing
-- turn contributes one lane. This representation ignores geometry;
-- its lane count need not be attainable by an actual turn schedule.
def Meets (a : Band) (turns beats : Nat) (x : Int) :=
  ∃ v u q : Int, a.low ≤ v ∧ v ≤ a.high ∧ 0 ≤ u ∧ u ≤ deficit beats turns ∧
    x = v+u*50000+q*1000000

-- Exact for the relaxed interval, including singleton and negative
-- windows. Remove as many whole .05 lanes from the gap as permitted.
theorem overlap (ordered : r.low ≤ r.high) (paid : 30 ≤ turns) (cap : turns ≤ 63) :
    turns ≤ limit a r n ↔ ∃ x, r.low ≤ x ∧ x ≤ r.high ∧ Meets a turns n x := by
  have eq := admitted (a:=a) (n:=n) ordered paid cap
  dsimp only at eq;rw [eq]
  constructor
  · rintro ⟨both,small,big⟩
    let gap := (r.high-a.low)%1000000
    let removed := min (deficit n turns) (gap/50000)
    let rest := gap-removed*50000
    have nonneg := (monotone n (Nat.le_refl turns) cap).1
    have le : 0 ≤ removed ∧ removed ≤ deficit n turns := by dsimp only [removed,gap];omega
    have size : 0 ≤ rest ∧ rest ≤ a.high-a.low+(r.high-r.low) := by
      dsimp only [rest,removed,gap];omega
    let v := min a.high (a.low+rest)
    refine ⟨r.high-rest+(v-a.low),?_,?_,v,removed,(r.high-a.low)/1000000,?_,?_,le.1,le.2,?_⟩
    all_goals dsimp only [v,rest,gap] at size ⊢;omega
  · rintro ⟨x,lo,hi,v,u,q,left,right,pos,top,eq⟩;omega

theorem Meets.weaken (h : Meets a after i x) (wide : Includes r a) (raise : turns ≤ after)
    (cap : after ≤ 63) (time : i ≤ j) : Meets r turns j x := by
  obtain ⟨v,u,q,lo,hi,bottom,top,eq⟩ := h
  have more : deficit i turns ≤ deficit j turns :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  exact ⟨v,u,q,Int.le_trans wide.1 lo,Int.le_trans hi wide.2,bottom,
    Int.le_trans top (Int.le_trans (monotone _ raise cap).2 more),eq⟩

def prior (root : State) (t n : Nat) (tail : Band) : Band :=
  let e := edge root t n
  ⟨tail.low+nominal n-e.high-(if tail.low%50000 = 1 then 1 else 0),tail.high+nominal n-e.low⟩

-- If the raw carry was nudged, y = 1. Thus the exact suffix coordinate
-- is congruent to 1. A lower endpoint not itself congruent already
-- has at least one spare cell, so needs no additional correction.
theorem Meets.before (h : Meets a after i y) (raise : turns ≤ after) (cap : after ≤ 63)
    (run : Travel root t n turns x y z k bump) : Meets (prior root t n a) turns (n+i) x := by
  obtain ⟨v,u,q,lo,hi,bottom,top,eq⟩ := h.weaken (r:=a) ⟨Int.le_refl _,Int.le_refl _⟩ raise cap (Nat.le_refl _)
  obtain ⟨price,_,endpoint,nudge⟩ := run
  have allowance := (monotone n (Nat.le_refl turns) (by omega)).1
  refine ⟨v+nominal n-k-bump,u+deficit n turns,q+z-(n:Int)*2,?_,?_,by omega,?_,?_⟩
  · dsimp only [prior];split <;> omega
  · dsimp only [prior];omega
  · rw [show deficit (n+i) turns = deficit n turns+deficit i turns by
      unfold deficit;rw [Int.ofNat_add,Int.add_mul]];omega
  · unfold nominal;omega

def entrance (root : State) (t n height : Nat) :=
  let z := (height:Int)*1000000
  let e := edge root t n
  let offset := if z > nominal n then 1000000 else 0
  Band.mk (max (z-e.high) 1-offset) (min (z+999999-e.low) 999999-offset)

-- The offset is a representative modulo the row, not a constraint on
-- the sign of the reverse envelope at an earlier launch.
theorem terminal (run : Travel root t n 63 x y i k bump) (range : 1 ≤ x ∧ x < 1000000) :
    Meets (entrance root t n i) 63 (n-1) x := by
  obtain ⟨price,raw,_,_⟩ := run
  simp only [deficit,show (63:Int)-(↑(63:Nat):Int) = 0 by decide,Int.mul_zero] at raw
  let offset := if (i:Int)*1000000 > nominal n then 1000000 else (0:Int)
  refine ⟨x-offset,0,offset/1000000,?_,?_,by omega,by simp [deficit],?_⟩ <;>
    dsimp only [entrance,offset] <;> split <;> omega

end FirstLock.SwingReach
