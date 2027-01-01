import LeakageLane

/- Two screens before the first saturated departure. Only the phase
   at the join matters: an already priced saturated continuation does
   not need a witness for every mark. Use the same compressed clock
   and the same unsplit flights as LeakageLane. -/
namespace FirstLock.LeakageLimit
open Scalar Aperture
open Agenda (here)
open BoundaryFlight.Stride (cell cell_range Grid)
open DeclineBound (target width)
open DeclinePrice (upper Enabled)
open LeakageLane (Label Early spent quote)

variable {w : World} {root s : State} {d : Fin 10} {a i x y z : Int}
  {t n k q first last : Nat}

-- Compute one entry of the backward pass. The frame boundary limits
-- the allowed durations; do not replace a whole interval by n singles.
def sweep (root : State) (phase limit : Nat → Int) (t : Nat) : Nat → Int
  | 0 => phase t
  | n+1 => max (sweep root phase limit t n) (limit (t+(n+1))+upper root.gravity (n+1))

def span (root : State) (last t : Nat) := min (last-t) (10-(here root+t)%10)

structure Plan (root : State) (a : Int) (first last : Nat) where
  floor : Int
  phase : Nat → Int
  limit : Nat → Int
  active : Enabled root.gravity
  initial : 1 ≤ a
  strict : upper root.gravity (width root.gravity)*last < min (target root.gravity a) 50000*width root.gravity
  seed : phase first ≤ target root.gravity a
  -- A usable nonwrapping single at each slot suffices; longer cuts
  -- and any other predecessors can only lower the stored mark.
  single : ∀ t, first ≤ t → t < last → ∃ k : Nat,
    (k:Int) ≤ phase t ∧ phase (t+1) ≤ max 1 (phase t-k)
  off : ∀ t, t < first → limit t = 1000000
  back : ∀ t, first ≤ t → t ≤ last → limit t = sweep root phase limit t (span root last t)

variable {p : Plan root a first last}

private theorem prices (p : Plan root a first last) (t n : Nat) :
    p.phase t ≤ sweep root p.phase p.limit t n ∧
      ∀ j, 0 < j → j ≤ n → p.limit (t+j)+upper root.gravity j ≤ sweep root p.phase p.limit t n := by
  induction n with
  | zero => exact ⟨Int.le_refl _,by omega⟩
  | succ n ih =>
    rw [sweep]
    refine ⟨by omega,fun j pos fit => ?_⟩
    by_cases same : j = n+1
    · rw [same];exact Int.le_max_right ..
    have := ih.2 j pos (by omega);omega

theorem Plan.reverse (p : Plan root a first last) (begun : first ≤ t) (within : t ≤ last) :
    p.phase t ≤ p.limit t ∧ ∀ n, Leakage.Cut root last t n → p.limit (t+n)+upper root.gravity n ≤ p.limit t := by
  obtain ⟨base,edge⟩ := prices p t (span root last t)
  rw [p.back t begun within]
  exact ⟨base,fun n cut => edge n cut.1 (by unfold span;unfold Leakage.Cut at cut;omega)⟩

theorem Plan.ceiling (p : Plan root a first last) (begun : first ≤ t) (within : t ≤ last) :
    p.phase t ≤ target root.gravity a := by
  induction begun with
  | refl => exact p.seed
  | @step j earlier ih =>
    obtain ⟨k,_,step⟩ := p.single j earlier within
    have prior := ih (by omega)
    have := (DeclineBound.target_range a p.initial root.gravity).1
    change p.phase (j+1) ≤ _;omega

-- The maximum is attained, so the same best-ratio budget bounds
-- the entire reverse pass, not just each individual term.
private theorem winner (p : Plan root a first last) (t n : Nat) :
    let best := sweep root p.phase p.limit t n
    best = p.phase t ∨ ∃ j, 0 < j ∧ j ≤ n ∧ best = p.limit (t+j)+upper root.gravity j := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [sweep]
    by_cases old : p.limit (t+(n+1))+upper root.gravity (n+1) ≤ sweep root p.phase p.limit t n
    · rw [Int.max_eq_left old]
      exact ih.imp_right fun ⟨j,pos,fit,same⟩ => ⟨j,pos,by omega,same⟩
    · exact Or.inr ⟨n+1,by omega,Nat.le_refl _,Int.max_eq_right (by omega)⟩

private theorem Plan.cap (p : Plan root a first last) (begun : first ≤ t) (within : t ≤ last) :
    (p.limit t-target root.gravity a)*width root.gravity ≤
      upper root.gravity (width root.gravity)*(↑(last-t:Nat):Int) := by
  have positive := (DeclineBound.arithmetic p.active p.initial).1
  generalize count : last-t = n
  induction n using Nat.strongInductionOn generalizing t with
  | ind n ih =>
    rw [p.back _ begun within]
    rcases winner p t (span root last t) with base|⟨j,pos,fit,eq⟩
    · have top := p.ceiling begun within
      have lo := Int.mul_nonneg (Int.le_of_lt positive) (Int.ofNat_nonneg n)
      have hi := Int.mul_le_mul_of_nonneg_right top (Int.ofNat_nonneg (width root.gravity))
      rw [base,Int.sub_mul];omega
    · unfold span at fit
      have tail := ih (last-(t+j)) (by omega) (t:=t+j) (by omega) (by omega) rfl
      have part := (DeclineBound.maximum root.gravity).2.2 j pos (by omega)
      rw [eq,show p.limit (t+j)+upper root.gravity j-target root.gravity a =
        p.limit (t+j)-target root.gravity a+upper root.gravity j by omega,Int.add_mul,
        show n = last-(t+j)+j by omega,Int.ofNat_add,Int.mul_add]
      exact Int.add_le_add tail part

private theorem Plan.bound (p : Plan root a first last) {v : Int} (within : t ≤ last)
    (cost : v*width root.gravity ≤ upper root.gravity (width root.gravity)*t) :
    v < min (target root.gravity a) 50000 := by
  have price := (DeclineBound.arithmetic p.active p.initial).1
  have budget := Int.le_trans cost (Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr within) (Int.le_of_lt price))
  apply Int.lt_of_not_ge;intro bad
  exact Int.not_le.mpr (Int.lt_of_le_of_lt budget p.strict)
    (Int.mul_le_mul_of_nonneg_right bad (Int.ofNat_nonneg _))

-- No addition in a priced row can reach the sentinel (or overflow
-- the runtime u32). Before the seed all tests stay disabled.
theorem Plan.hot (p : Plan root a first last) (within : t ≤ last) :
    (first ≤ t ∧ p.limit t < 150000) ∨ (t < first ∧ p.limit t = 1000000) := by
  by_cases begun : first ≤ t
  · have bound := p.bound (Nat.sub_le last t) (p.cap begun within)
    have := (DeclineBound.target_range a p.initial root.gravity).2.1
    exact Or.inl ⟨begun,by omega⟩
  · exact Or.inr ⟨by omega,p.off _ (by omega)⟩

-- The extra raw bit is distinct from every paid phase: returning
-- to the same cell would require losing an entire .05 lane.
theorem Plan.paid (p : Plan root a first last) (h : Label root.gravity a t i x)
    (within : t ≤ last) : x ≠ a ↔ 0 < spent root.gravity a i x := by
  have bound := p.bound within h.cost
  have phase := (DeclineBound.target_range a p.initial root.gravity).2.2.2
  have cost := h.loss
  dsimp only [spent] at cost bound ⊢;omega

-- Strictness below 50000 matters when the target was lifted. The
-- cell of any nonzero remaining lane then exceeds even that target.
theorem Plan.large (p : Plan root a first last) (h : Label root.gravity a t i x)
    (begun : first ≤ t) (within : t ≤ last) (lane : 0 < i) : p.phase t < x := by
  have head := p.ceiling begun within
  have paid := p.bound within h.cost
  unfold spent at paid;omega

-- Potential measured in missing .05 lanes. At most two rows can be
-- gained for each turn *other than* the one that reaches charge 63:
-- that last kick is too late to pay for another slow flight.
def debt (p : Plan root a first last) (t q : Nat) (y : Int) :=
  (63-(q:Int))*min ((last:Int)-t) (y-p.floor+2*(62-(q:Int)))

def lane (x : Int) := (x-1)/50000

theorem key_debt (p : Plan root a first last) {r : Nat} {v : Int}
    (cool : q < 63) (within : t ≤ last) (above : p.floor ≤ y)
    (step : q ≤ r ∧ r ≤ 63 ∧ v-y ≤ 2*((r:Int)-q)) : debt p t r v ≤ debt p t q y := by
  unfold debt
  have less : min ((last:Int)-t) (v-p.floor+2*(62-(r:Int))) ≤
      min ((last:Int)-t) (y-p.floor+2*(62-(q:Int))) := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left less (by omega))
    (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))

theorem flight_debt (p : Plan root a first last) (t : Nat) {v : Int}
    (down : (d.val+1:Int) ≤ signed s.body.pose.y-v) :
    debt p (t+(d.val+1)) s.body.turns.val v+LeakageLane.missing s d ≤
      debt p t s.body.turns.val (signed s.body.pose.y) := by
  let q := s.body.turns.val
  have pay : LeakageLane.missing s d ≤ (63-(q:Int))*(d.val+1:Int) := by
    rw [Int.mul_comm]
    unfold LeakageLane.missing;dsimp only [q]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  apply Int.le_trans (Int.add_le_add_left pay _)
  unfold debt;dsimp only [q];rw [←Int.mul_add]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

-- Keep just the fields read by the screens. A shift or instant slam
-- cannot rise. A successful rotation consumes a charge and can climb
-- at most two rows. The final tap may climb too, but ends the prefix.
-- The priced wait is evaluated at the actual row and clock slot.
inductive Finish (p : Plan root a first last) (k : Nat) (z : Int) : Nat → Nat → Int → Int → Prop where
  | full {y} : Finish p k z k 63 y z
  | key {t q r : Nat} {y x v : Int} (cool : q < 63) (above : p.floor ≤ y)
      (step : q ≤ r ∧ r ≤ 63 ∧ v-y ≤ 2*((r:Int)-q))
      (tail : Finish p k z t r v x) : Finish p k z t q y x
  | flight {w s d t x} (cut : LeakageLane.Cut w s d) (cool : s.body.turns.val < 63)
      (same : s.gravity = root.gravity) (slot : here s%10 = (here root+t)%10)
      (tail : Finish p k z (t+(d.val+1)) s.body.turns.val
        (signed s.body.pose.y-quote w s d x/1000000) (quote w s d x%1000000)) :
      Finish p k z t s.body.turns.val (signed s.body.pose.y) x

private theorem Finish.time (path : Finish p k z t q y x) : t ≤ k := by
  induction path <;> omega

-- Once the first wait has normalized the piece, every real
-- record-free press or release has the stated phase and lift bound.
theorem Finish.tap {b : State} {kick : Bool} (sdf : w.handling.sdf = 41)
    (valid : Reach.Valid w s.body) (grid : Grid s.body) (immune : 30 < s.body.total.val)
    (cool : s.body.turns.val < 63) (above : p.floor ≤ signed s.body.pose.y)
    (pos : 0 ≤ s.gravity.units) (move : Move w s b 0 kick) (old : b.body.low = s.body.low)
    (tail : Finish p k z t b.body.turns.val (signed b.body.pose.y) (cell b.body)) :
    Finish p k z t s.body.turns.val (signed s.body.pose.y) (cell s.body) := by
  have active := TurnTravel.regular_active valid.free (Dominance.interior_regular _ grid.inside)
  have kept := ((CoastMotion.tap (root:=s.body) valid (CoastMotion.active_probes active)
    (TurnMask.Good.kick active.good) move).2.1 immune).2 grid
  have base : Base s 2000000 := by simp only [Base,scale,Nat.reducePow];omega
  have up := ((report sdf valid pos move base).change.resolve_right
    (fun fresh => by have := fresh.1;rw [old] at this;omega)).2
  rw [kept.2] at tail
  refine Finish.key (r:=b.body.turns.val) (v:=signed b.body.pose.y) cool above ⟨up,by omega,?_⟩ tail
  rcases RowBudget.change sdf valid move with flat|⟨charge,r,v,j,_,hit,turn⟩
  · omega
  · have lift := (Reach.tests valid.free hit).2.2.2
    have pose : b.body.pose = v := by rw [turn];simp only [Body.turn,Body.resetDelay];split <;> rfl
    rw [pose];dsimp only at lift;split at lift <;> omega

-- The very same edge also represents a real unclipped natural
-- wait. The clearance, first probe and unspent charge are local
-- checks; neither the endpoint phase nor the row count is assumed.
theorem Finish.actual (cut : LeakageLane.Cut w s d) (single : OrbitEntry.Aligned w s.body)
    (cool : s.body.turns.val < 63) (same : s.gravity = root.gravity)
    (slot : here s%10 = (here root+t)%10) (within : t+(d.val+1) ≤ last)
    (h : Label root.gravity a t i (cell s.body))
    (kept : (gravity w s d).body.turns = s.body.turns)
    (tail : let b := (gravity w s d).body
      Finish p k z (t+(d.val+1)) b.turns.val (signed b.pose.y) (cell b)) :
    Finish p k z t s.body.turns.val (signed s.body.pose.y) (cell s.body) := by
  have early := Early.window p.active p.initial within p.strict
  rw [←same] at h early
  obtain ⟨rows,offer⟩ := cut.flight single h early
  have point := offer.exact
  rw [←rows] at point
  unfold OrbitEntry.rows at point
  have := cell_range (gravity w s d).body
  apply Finish.flight cut cool same slot
  dsimp only at tail;rw [kept] at tail
  rw [show signed s.body.pose.y-quote w s d (cell s.body)/1000000 =
      signed (gravity w s d).body.pose.y by omega,
    show quote w s d (cell s.body)%1000000 = cell (gravity w s d).body by omega]
  exact tail

private theorem location (h : Label root.gravity a t i x) (paid : 0 < spent root.gravity a i x) :
    lane x = i ∧ residue x = target root.gravity a-spent root.gravity a i x := by
  have pos := h.unique
  dsimp only [lane,residue] at pos ⊢;omega

-- Preserve either reason for rejection across a complete slow cut.
-- The small loss uses its upper price only once, and the lane debit
-- uses the departure charge times the actual duration.
private theorem advance (cut : LeakageLane.Cut w s d) (same : s.gravity = root.gravity)
    (slot : here s%10 = (here root+t)%10) (begun : first ≤ t) (within : t+(d.val+1) ≤ last)
    (h : Label root.gravity a t i x) (paid : 0 < spent root.gravity a i x) :
    let next := quote w s d x%1000000
    let j := (i-LeakageLane.missing s d)%20
    Label root.gravity a (t+(d.val+1)) j next ∧ 0 < spent root.gravity a j next ∧
      (p.limit t ≤ residue x → p.limit (t+(d.val+1)) ≤ residue next) ∧
      (debt p t s.body.turns.val (signed s.body.pose.y) < lane x →
        debt p (t+(d.val+1)) s.body.turns.val (signed s.body.pose.y-quote w s d x/1000000) < lane next) := by
  have early := Early.window p.active p.initial within p.strict
  have offer := (cut.price (i:=i) (a:=a) (f:=t) (x:=x)
    (by rw [same];exact h) (by rw [same];exact early)).1
  have label := offer.paid
  have price := offer.loss
  dsimp only at price
  rw [same] at label price
  have min := DeclinePrice.least (n:=d.val+1) p.active (by omega)
  have := p.active.2.1
  have positive : 0 < spent root.gravity a ((i-LeakageLane.missing s d)%20) (quote w s d x%1000000) := by omega
  obtain ⟨before,old⟩ := location h paid
  obtain ⟨after,now⟩ := location label positive
  refine ⟨label,positive,fun slow => ?_,fun high => ?_⟩
  · have legal := cut.legal
    have align := cut.aligned
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq] at legal
    have span : Leakage.Cut root last t (d.val+1) :=
      ⟨by omega,within,by unfold here at slot ⊢;omega⟩
    have := (p.reverse begun (by omega)).2 _ span
    omega
  · have rows : (d.val+1:Int) ≤ signed s.body.pose.y-
        (signed s.body.pose.y-quote w s d x/1000000) := by
      have := offer.down
      have := offer.exact
      have := label.inside
      omega
    have credit := flight_debt p t rows
    have cap := h.group
    have positiveGap : 0 ≤ LeakageLane.missing s d := Int.mul_nonneg (by omega) (by omega)
    omega

-- Both tests hold for every continuation to its first full charge.
-- Equality suffices for the reverse price; the lane test requires a
-- strict excess and guarantees that at least one entire lane remains.
theorem Finish.screens (path : Finish p k z t q y x) (within : k ≤ last) (begun : first ≤ t)
    (h : Label root.gravity a t i x) (paid : 0 < spent root.gravity a i x) :
    (p.limit t ≤ residue x → p.phase k ≤ z) ∧
    (debt p t q y < lane x → 0 < lane z ∧ p.phase k < z) := by
  induction path generalizing i with
  | full =>
    constructor
    · intro slow
      have := (p.reverse begun within).1
      have := h.inside
      unfold residue at slow;omega
    · intro high
      have := (location h paid).1
      rw [debt,show 63-(↑(63:Nat):Int) = 0 by decide,Int.zero_mul] at high
      exact ⟨high,p.large h begun within (by omega)⟩
  | key cool above step tail ih =>
    have cost := key_debt p cool (Nat.le_trans tail.time within) above step
    have next := ih begun h paid
    exact ⟨next.1,fun high => next.2 (Int.lt_of_le_of_lt cost high)⟩
  | flight cut _ same slot tail ih =>
    obtain ⟨label,positive,slow,high⟩ := advance cut same slot begun (Nat.le_trans tail.time within) h paid
    have next := ih (by omega) label positive
    exact ⟨fun low => next.1 (slow low),fun low => next.2 (high low)⟩

-- The runtime tests 'hot' and 'notRaw' before discarding an arrival.
-- Even if another prefix has already improved the incumbent at k,
-- the discarded phase cannot change that minimum. This says nothing
-- about replaying the incumbent's earlier price as a physical plan.
theorem Finish.discard (path : Finish p k z t q y x) (within : k ≤ last)
    (hot : p.limit t ≠ 1000000) (h : Label root.gravity a t i x) (notRaw : x ≠ a)
    (skip : p.limit t ≤ residue x ∨ debt p t q y < lane x)
    {best : Int} (improved : best ≤ p.phase k) : min best z = best := by
  have begun : first ≤ t := Nat.le_of_not_gt (fun early => hot (p.off _ early))
  have paid := (p.paid h (Nat.le_trans path.time within)).mp notRaw
  obtain ⟨slow,high⟩ := path.screens within begun h paid
  exact Int.min_eq_left (Int.le_trans improved (skip.elim slow (fun low => Int.le_of_lt (high low).2)))

end FirstLock.LeakageLimit
