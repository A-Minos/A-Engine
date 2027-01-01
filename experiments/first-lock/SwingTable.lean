import SwingReach

/- A reverse table indexed by departure and arrival. At a reached
   label, the opening and the suffix must pass in the same column.
   Do not merge different deadlines or reallocate the last beat. -/
namespace FirstLock.SwingTable
open Scalar SwingDrift SwingReach
open Agenda (here)

structure Plan (root : State) where
  horizon : Nat
  full : Bool
  exits : List (Nat × Nat)
  start : Band
  grounded : Bool

variable {root : State} {p : Plan root} {t i j n k m z room turns after bound : Nat}
  {x y u bump height : Int} {exits : List (Nat × Nat)}

def Plan.canIdle (p : Plan root) := root.body.resets.val < 15 ∧ p.grounded

def empty : Band := ⟨2147483647,-2147483648⟩

def merge (a b : Band) : Band := ⟨min a.low b.low,max a.high b.high⟩

private def collect (f : Nat → Band) : Nat → Band
  | 0 => empty
  | i+1 => merge (collect f i) (f (i+1))

private theorem covers (f : Nat → Band) (pos : 0 < i) (le : i ≤ n) : Includes (collect f n) (f i) := by
  induction le with
  | refl =>
    cases i with
    | zero => omega
    | succ i => simp only [collect,merge,Includes];omega
  | step _ ih => simp only [collect,merge,Includes] at ih ⊢;omega

private def gates (root : State) (t n : Nat) : List (Nat × Nat) → Band
  | [] => empty
  | (z,room)::tail =>
    let v := entrance root t n z
    let old := gates root t n tail
    if launch root t n ≤ int room ∧ v.low ≤ v.high then merge old v else old

private theorem found (member : (z,room) ∈ exits) (fit : launch root t n ≤ int room)
    (valid : (entrance root t n z).low ≤ (entrance root t n z).high) :
    Includes (gates root t n exits) (entrance root t n z) := by
  induction exits with
  | nil => cases member
  | cons hd tail ih =>
    obtain ⟨height,space⟩ := hd
    rcases List.mem_cons.mp member with eq|inside
    · cases eq
      rw [gates];dsimp only;rw [if_pos ⟨fit,valid⟩];simp only [merge,Includes];omega
    · have old := ih inside
      rw [gates];dsimp only;split
      · simp only [Includes,merge] at old ⊢;omega
      · exact old

private def span (root : State) (t k : Nat) := min (k-t) (10-(here root+t)%10)

-- For this arrival, a cut either terminates now or has at least one
-- further beat. The sentinel never participates in arithmetic.
private def propagate (p : Plan root) (t k n : Nat) (tail : Band) :=
  if t+n = k then gates root t n p.exits
  else if tail.low ≤ tail.high then prior root t n tail else empty

private def table (p : Plan root) (k : Nat) : Nat → Nat → Band
  | 0 => fun _ => empty
  | i+1 =>
    let t := k-(i+1)
    let later := table p k i
    let next := collect (fun n => propagate p t k n (later (t+n))) (span root t k)
    let v := if root.body.resets.val < 15 ∧ p.grounded = false then merge next (later (t+1)) else next
    fun j => if j = t then v else later j

def Plan.due (p : Plan root) (t k : Nat) := table p k (k-t) t

private theorem suffix (ready : k-t ≤ i) (le : i ≤ k) : table p k i t = p.due t k := by
  unfold Plan.due
  induction i with
  | zero => rw [show k-t = 0 by omega]
  | succ i ih =>
    by_cases fresh : k-t = i+1
    · rw [fresh]
    rw [table];dsimp only;rw [if_neg (show t ≠ k-(i+1) by omega)]
    exact ih (by omega) (by omega)

theorem overrun (spare : root.body.resets.val < 15) (air : p.grounded = false) (early : t < k) :
    Includes (p.due t k) (p.due (t+1) k) := by
  rw [Plan.due,show k-t = k-t-1+1 by omega,table];dsimp only
  rw [show k-(k-t-1+1) = t by omega,if_pos rfl,if_pos ⟨spare,air⟩,suffix (by omega) (by omega)]
  simp only [Includes,merge];omega

private theorem reverse (p : Plan root) (legal : Cut root k t n) :
    Includes (p.due t k) (propagate p t k n (p.due (t+n) k)) := by
  obtain ⟨pos,end',frame⟩ := legal
  have limit : n ≤ span root t k := by unfold span;omega
  have found := covers (fun m => propagate p t k m (table p k (k-t-1) (t+m))) pos limit
  dsimp only at found
  rw [suffix (by omega) (by omega)] at found
  rw [Plan.due,show k-t = k-t-1+1 by omega,table];dsimp only
  rw [show k-(k-t-1+1) = t by omega,if_pos rfl];split
  · simp only [Includes,merge] at found ⊢;omega
  · exact found

-- k identifies the final live entrance, which has no charge debt.
-- Reserve at least one beat for this terminal interval.
def Needed (p : Plan root) (bound t turns : Nat) (x : Int) :=
  ∃ k, t < k ∧ k ≤ bound ∧ Meets (p.due t k) turns (k-t-1) x

theorem terminal (legal : Cut root bound t n) (member : (z,room) ∈ p.exits)
    (fit : launch root t n ≤ int room) (run : Travel root t n 63 x y z u bump)
    (range : 1 ≤ x ∧ x < 1000000) : Needed p bound t 63 x := by
  have hit := SwingReach.terminal run range
  have valid : (entrance root t n z).low ≤ (entrance root t n z).high := by
    obtain ⟨_,_,_,lo,hi,_⟩ := hit;omega
  have step := reverse (k:=t+n) (t:=t) (n:=n) p ⟨legal.1,Nat.le_refl _,legal.2.2⟩
  rw [propagate,if_pos rfl] at step
  have gates := found member fit valid
  exact ⟨t+n,Nat.lt_add_of_pos_right legal.1,legal.2.1,
    hit.weaken ⟨Int.le_trans step.1 gates.1,Int.le_trans gates.2 step.2⟩ (Nat.le_refl _) (by decide) (by omega)⟩

private theorem previous (hit : Meets (p.due (t+n) k) after (k-(t+n)-1) y)
    (late : t+n < k) (raise : turns ≤ after) (cap : after ≤ 63)
    (legal : Cut root bound t n) (run : Travel root t n turns x y height u bump) :
    Meets (p.due t k) turns (k-t-1) x := by
  have tail : (p.due (t+n) k).low ≤ (p.due (t+n) k).high := by
    obtain ⟨_,_,_,lo,hi,_⟩ := hit;omega
  have step := reverse (k:=k) (t:=t) (n:=n) p ⟨legal.1,by omega,legal.2.2⟩
  rw [propagate,if_neg (Nat.ne_of_lt late),if_pos tail] at step
  exact (hit.before raise cap run).weaken step (Nat.le_refl _) (by omega) (by omega)

theorem Needed.before (h : Needed p bound (t+n) after y) (raise : turns ≤ after) (cap : after ≤ 63)
    (legal : Cut root bound t n) (run : Travel root t n turns x y height u bump) : Needed p bound t turns x := by
  obtain ⟨k,late,within,hit⟩ := h
  exact ⟨k,by omega,within,previous hit late raise cap legal run⟩

private theorem idle (hit : Meets (p.due (t+n) k) turns (k-(t+n)-1) x) (late : t+n < k)
    (cap : turns ≤ 63) (spare : root.body.resets.val < 15) (air : p.grounded = false) :
    Meets (p.due t k) turns (k-t-1) x := by
  induction n with
  | zero => exact hit
  | succ n ih =>
    rw [Nat.add_succ] at hit
    exact ih (hit.weaken (overrun spare air (by omega)) (Nat.le_refl _) cap (by omega)) (by omega)

theorem Needed.idle (h : Needed p bound (t+n) turns x) (cap : turns ≤ 63)
    (spare : root.body.resets.val < 15) (air : p.grounded = false) : Needed p bound t turns x := by
  obtain ⟨k,late,within,hit⟩ := h
  exact ⟨k,by omega,within,SwingTable.idle hit late cap spare air⟩

local instance (p : Plan root) : Decidable p.canIdle := by unfold Plan.canIdle;infer_instance

private def someSlot (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => f i || someSlot f i

private theorem someSlot_iff (f : Nat → Bool) : someSlot f k ↔ ∃ i, i < k ∧ f i := by
  induction k with
  | zero => simp [someSlot];intro i h;omega
  | succ k ih =>
    rw [someSlot,Bool.or_eq_true,ih]
    constructor
    · rintro (hit|⟨i,lt,hit⟩)
      · exact ⟨k,by omega,hit⟩
      · exact ⟨i,by omega,hit⟩
    · rintro ⟨i,lt,hit⟩
      by_cases same : i = k
      · subst i;left;exact hit
      · exact Or.inr ⟨i,by omega,hit⟩

def Plan.feasible (p : Plan root) (k : Nat) : Bool :=
  !p.full || someSlot (fun t => decide ((p.canIdle ∨ t = 0) ∧
    root.body.turns.val ≤ limit (p.due t k) p.start (k-t-1))) k

-- Leave every column open unless all entrances need full charge.
-- With a grounded spare, any earlier slot may be the launch.
theorem feasible_iff (ordered : p.start.low ≤ p.start.high) (paid : 30 ≤ root.body.turns.val) :
    p.feasible k ↔ p.full = false ∨
      ∃ t, t < k ∧ (p.canIdle ∨ t = 0) ∧
        ∃ x, p.start.low ≤ x ∧ x ≤ p.start.high ∧ Meets (p.due t k) root.body.turns.val (k-t-1) x := by
  have off : (!p.full) = true ↔ p.full = false := by cases p.full <;> decide
  simp only [Plan.feasible,Bool.or_eq_true,off,someSlot_iff,decide_eq_true_eq,overlap ordered paid (by omega)]

private theorem opened (hit : Meets (p.due t k) root.body.turns.val (k-t-1) x)
    (late : t < k) (paid : 30 ≤ root.body.turns.val) (start : p.canIdle ∨ t = 0)
    (range : p.start.low ≤ x ∧ x ≤ p.start.high) : p.feasible k :=
  (feasible_iff (Int.le_trans range.1 range.2) paid).mpr (Or.inr ⟨t,late,start,x,range.1,range.2,hit⟩)

-- The prefix is just the cell/charge projection of the actual moves.
-- A continuation witnessed in column k at any such label propagates
-- back to that very column at launch, including a delayed departure.
inductive Prefix (p : Plan root) : Nat → Nat → Int → Prop where
  | start {t x} (allowed : p.canIdle ∨ t = 0) (range : p.start.low ≤ x ∧ x ≤ p.start.high) :
      Prefix p t root.body.turns.val x
  | tap {t turns after x} (pre : Prefix p t turns x) (raise : turns ≤ after) (cap : after ≤ 63) :
      Prefix p t after x
  | wait {t n turns after x y z u bump} (pre : Prefix p t turns x) (raise : turns ≤ after)
      (cap : after ≤ 63) (legal : Cut root p.horizon t n) (run : Travel root t n turns x y z u bump) :
      Prefix p (t+n) after y
  | idle {t n turns x} (pre : Prefix p t turns x) (cap : turns ≤ 63)
      (spare : root.body.resets.val < 15) (air : p.grounded = false) : Prefix p (t+n) turns x

theorem Prefix.feasible (pre : Prefix p t turns x) (paid : 30 ≤ root.body.turns.val)
    (late : t < k) (hit : Meets (p.due t k) turns (k-t-1) x) : p.feasible k := by
  induction pre with
  | start allowed range => exact opened hit late paid allowed range
  | tap _ raise cap ih =>
    exact ih late (hit.weaken ⟨Int.le_refl _,Int.le_refl _⟩ raise cap (Nat.le_refl _))
  | wait _ raise cap legal run ih => exact ih (by omega) (previous hit late raise cap legal run)
  | idle _ cap spare air ih => exact ih (by omega) (SwingTable.idle hit late cap spare air)

private def maximum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (maximum f i) (f i)

private theorem maximum_iff (f : Nat → Nat) (pos : 0 < turns) :
    turns ≤ maximum f n ↔ ∃ i, i < n ∧ turns ≤ f i := by
  induction n with
  | zero => simp [maximum,Nat.not_le.mpr pos];intro i lt;omega
  | succ n ih =>
    rw [maximum];constructor
    · intro h
      by_cases old : turns ≤ maximum f n
      · obtain ⟨i,lt,le⟩ := ih.mp old;exact ⟨i,by omega,le⟩
      · exact ⟨n,by omega,by omega⟩
    · rintro ⟨i,lt,le⟩
      by_cases eq : i = n
      · subst i;omega
      · have := ih.mpr ⟨i,by omega,le⟩;omega

def Plan.cap (p : Plan root) (bound t : Nat) (x : Int) :=
  maximum (fun i => if p.feasible (t+i+1) then limit (p.due t (t+i+1)) ⟨x,x⟩ i else 0) (bound-t)

-- The cap tests each exact arrival separately. A large budget in one
-- column cannot pay a shortfall in another, even of the opposite sign.
theorem cap_iff (paid : 30 ≤ turns) (cap : turns ≤ 63) :
    turns ≤ p.cap bound t x ↔
      ∃ k, t < k ∧ k ≤ bound ∧ p.feasible k ∧ Meets (p.due t k) turns (k-t-1) x := by
  rw [Plan.cap,maximum_iff _ (by omega)]
  constructor
  · rintro ⟨i,lt,price⟩
    split at price
    · rename_i feasible
      obtain ⟨y,lo,hi,hit⟩ := (overlap (r:=⟨x,x⟩) (Int.le_refl _) paid cap).mp price
      have eq : y = x := Int.le_antisymm hi lo
      exact ⟨t+i+1,by omega,by omega,feasible,by rw [show t+i+1-t-1 = i by omega,←eq];exact hit⟩
    · omega
  · rintro ⟨k,late,within,feasible,hit⟩
    refine ⟨k-t-1,by omega,?_⟩
    rw [show t+(k-t-1)+1 = k by omega,if_pos feasible]
    exact (overlap (r:=⟨x,x⟩) (Int.le_refl _) paid cap).mpr ⟨x,Int.le_refl _,Int.le_refl _,hit⟩

theorem Needed.fits (h : Needed p bound t turns x) (pre : p.full → Prefix p t turns x)
    (initial : 30 ≤ root.body.turns.val) (paid : 30 ≤ turns) (cap : turns ≤ 63) :
    turns ≤ p.cap bound t x := by
  obtain ⟨k,late,within,hit⟩ := h
  apply (cap_iff paid cap).mpr
  have allowed : p.feasible k := by
    cases all : p.full with
    | false => simp [Plan.feasible,all]
    | true => exact (pre all).feasible initial late hit
  exact ⟨k,late,within,allowed,hit⟩

private def least (f : Nat → Nat) (miss : Nat) : Nat → Nat
  | 0 => miss
  | i+1 => min (least f miss i) (f i)

private theorem least_le (f : Nat → Nat) (miss : Nat) (lt : i < n) : least f miss n ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [least]
    by_cases eq : i = n
    · subst i;omega
    · have := ih (by omega);omega

-- The sign of a winning window is intentionally absent. It may guide
-- witness order but cannot reject an arrival of either direction.
def Plan.earliest (p : Plan root) :=
  let miss := p.horizon+1
  if p.full then least (fun i => if p.feasible (i+1) then i+1 else miss) miss p.horizon else 1

theorem Needed.earliest (h : Needed p bound t root.body.turns.val x) (within : bound ≤ p.horizon)
    (paid : 30 ≤ root.body.turns.val) (all : p.full) (start : p.canIdle ∨ t = 0)
    (range : p.start.low ≤ x ∧ x ≤ p.start.high) : p.earliest ≤ bound := by
  obtain ⟨k,late,limit,hit⟩ := h
  have ok := opened hit late paid start range
  rw [Plan.earliest];dsimp only;rw [if_pos all]
  apply Nat.le_trans (least_le _ _ (show k-1 < p.horizon by omega))
  rw [show k-1+1 = k by omega,if_pos ok];exact limit

def Screen (p : Plan root) (bound t turns : Nat) (x : Int) := ¬Needed p bound t turns x

theorem Screen.prune (pre : p.full → Prefix p t turns x) (initial : 30 ≤ root.body.turns.val)
    (paid : 30 ≤ turns) (cap : turns ≤ 63) (drop : p.cap bound t x < turns) : Screen p bound t turns x :=
  fun hit => Nat.not_le.mpr drop (hit.fits pre initial paid cap)

theorem Screen.tap (h : Screen p bound t turns x) (raise : turns ≤ after) (cap : after ≤ 63) :
    Screen p bound t after x := by
  rintro ⟨k,late,limit,hit⟩
  exact h ⟨k,late,limit,hit.weaken ⟨Int.le_refl _,Int.le_refl _⟩ raise cap (Nat.le_refl _)⟩

theorem Screen.advance (h : Screen p bound t turns x) (legal : Cut root bound t n)
    (raise : turns ≤ after) (cap : after ≤ 63) (run : Travel root t n turns x y height u bump) :
    Screen p bound (t+n) after y := fun tail => h (tail.before raise cap legal run)

-- Two early beats each lose a microcell; one two-beat cut loses just
-- one. The third beat, after a rise, needs phase 999995 or higher.
-- With no allowance the initial cell 999995 is too low. An airborne
-- spare can skip both beats; a grounded one can start at slot two.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let body := {OrbitEntry.opening.body with turns:=63,y:=frac 17999995 1000000,total:=31}
    let s := {OrbitEntry.opening with now:=360040,gravity:=frac 3499994 1000000,body:=body}
    let start : Band := ⟨OrbitEntry.lower body,OrbitEntry.upper body⟩
    let fixed : Plan s := ⟨3,true,[(3,4)],start,false⟩
    let spare := {s with body:={body with resets:=14}}
    let air : Plan spare := ⟨3,true,[(3,4)],start,false⟩
    let ground : Plan spare := {air with grounded:=true}
    (fixed.due 2 3).low = -5 ∧ (fixed.due 2 3).high = -1 ∧
      (fixed.due 0 3).low = -4 ∧ (fixed.due 0 3).high = 1 ∧ fixed.earliest = 4 ∧
      (air.due 0 3).low = -5 ∧ air.earliest = 3 ∧
      (ground.due 0 3).low = -4 ∧ ground.earliest = 3 ∧
      limit (fixed.due 2 3) ⟨999995,999995⟩ 0 = 63 ∧ fixed.cap 3 2 999995 = 0 ∧
      air.cap 3 2 999995 = 63 ∧ ground.cap 3 2 999995 = 63 ∧
      (prior s 2 1 ⟨-49999,-49998⟩).low = -50005 ∧
      (prior s 2 1 ⟨-50000,-49998⟩).low = -50005 := by
  dsimp only;decide

-- One beat before the rise, the first arrival needs a low launch and
-- the next a high one. After the rise, a locally valid high cell is
-- rejected if only the first arrival passed the opening test.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem separate :
    let b := {OrbitEntry.opening.body with turns:=63,total:=31}
    let s := {OrbitEntry.opening with now:=360045,gravity:=frac 3499953 1000000,body:=b}
    let p : Plan s := ⟨2,true,[(1,3),(3,4)],⟨1,1⟩,false⟩
    let q : Plan s := {p with full:=false}
    (p.due 0 1).low = 1 ∧ (p.due 0 1).high = 4 ∧ (p.due 1 2).low = -1 ∧
      p.feasible 1 = true ∧ p.feasible 2 = false ∧
      p.cap 2 1 999999 = 0 ∧ q.cap 2 1 999999 = 63 ∧ p.cap 2 0 1 = 63 ∧
      limit ⟨-50001,-50001⟩ ⟨899999,899999⟩ 2 = 53 ∧
      limit ⟨-50001,-50001⟩ ⟨900000,900000⟩ 2 = 0 := by
  dsimp only;decide

end FirstLock.SwingTable
