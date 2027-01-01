import LeakageStep

/- A lower-bound trace for Graph::leakage. Every mature departure is
   priced at the actual slot and absolute launch row. In the relaxed
   prefix any duration still costs its conservative global upper price,
   including a cut which straddles the maturity boundary. -/
namespace FirstLock.Leakage
open Scalar Aperture
open Agenda (here)
open OrbitEntry (rows Flight)
open BoundaryFlight.Stride (cell cell_range)
open DeclinePrice (Enabled upper lower)
open DeclineBound (target width)
open LeakageStep (loss low high Span)

variable {w : World} {root s : State} {b : Body} {d : Fin 10}
  {a x y r k : Int} {t n last young e : Nat}

-- Use the stable launch gravity even though the clock slot changes.
def step (root : State) (t n : Nat) :=
  let sub := (here root+t)%10*5
  let dt := frac (sub+5*n) 50-frac sub 50
  root.gravity*dt+frac 1 2*dt*int 33

def Cut (root : State) (last t n : Nat) :=
  0 < n ∧ t+n ≤ last ∧ (here root+t)%10+n ≤ 10

private theorem span (active : Enabled root.gravity) (cut : Cut root last t n) :
    Span n (step root t n) := by
  let sub := (here root+t)%10
  have size : 0 < n ∧ sub+n ≤ 10 := ⟨cut.1,cut.2.2⟩
  let d : Fin 10 := ⟨n-1,by omega⟩
  let w : World := ⟨[],none,false,⟨0,0,0,41,false,false,false⟩⟩
  let s := {root with now:=⟨sub*5,by omega⟩,soft:=false,body:={root.body with turns:=63}}
  have align : s.now.val%5 = 0 := by change sub*5%5 = 0;omega
  have legal : legalCut s d := by
    simp only [legalCut,endTick,s,d,Bool.and_eq_true,decide_eq_true_eq];omega
  have same : step root t n = distance w s d := by
    have stop : sub*5+5*n = endTick s d-s.now.val+s.now.val%50 := by simp only [endTick,s,d];omega
    have eq : s.now.val%50 = sub*5 := by change sub*5%50 = _;omega
    dsimp only [step,distance,duration,fallDistance];rw [stop,eq];rfl
  have h := LeakageStep.span (w:=w) (s:=s) active align legal rfl rfl
  rw [show d.val+1 = n by dsimp only [d];omega,←same] at h;exact h

-- The marks are lower phases of the first pass only. A witness is
-- not assumed to realize these marks. Include one available port on
-- every single beat and every eligible row for a longer duration.
structure Table (root : State) (a : Int) (young last : Nat) where
  mark : Nat → Int
  slot : Nat → Int → Prop
  gate : Int → Prop
  active : Enabled root.gravity
  initial : 1 ≤ a
  warm : 0 < young
  anchor : ∃ r, gate r
  port : ∀ r, gate r → slot 1 r
  source : mark 0 ≤ target root.gravity a
  positive : ∀ t, t ≤ last → 1 ≤ mark t
  early : ∀ t n, Cut root last t n → t < young →
    mark (t+n) ≤ max 1 (mark t-upper root.gravity n) ∧ (n = 1 → upper root.gravity n ≤ mark t)
  mature : ∀ t n r, Cut root last t n → young ≤ t → slot n r →
    let price := loss r (mark t) n (step root t n)
    mark (t+n) ≤ max 1 (mark t-price) ∧ (n = 1 → gate r → price ≤ mark t)

variable {p : Table root a young last}

-- The queue needs only one mark per beat. A row selected for the
-- larger loss minimizes the next mark. At a tie, only a gate row
-- winning that loss can terminate from a phase equal to lo.
open Classical in
theorem row_offer {v : Scalar} {slots gates : Int → Prop} (span : Span n v) (available : slots r)
    (chosen : k = if low n v ≠ high n v ∧ ¬∃ j, slots j ∧ ¬LeakageStep.wins j x n v
      then low n v else high n v)
    (next : y ≤ max 1 (x-k))
    (miss : n = 1 → (∃ j, gates j ∧ (low n v = high n v ∨ x < low n v ∨ ¬LeakageStep.wins j x n v)) → k ≤ x) :
    y ≤ max 1 (x-loss r x n v) ∧ (n = 1 → gates r → loss r x n v ≤ x) := by
  have order := (LeakageStep.prices span).2.1
  have below : loss r x n v ≤ k := by
    rw [chosen];unfold loss;split <;> split
    · omega
    · omega
    · rename_i no all
      exact False.elim (all.2 ⟨r,available,fun hit => no ⟨all.1,hit⟩⟩)
    · omega
  refine ⟨by omega,fun single gate => ?_⟩
  by_cases hit : low n v = high n v ∨ x < low n v ∨ ¬LeakageStep.wins r x n v
  · exact Int.le_trans below (miss single ⟨r,gate,hit⟩)
  · have won : LeakageStep.wins r x n v := Classical.byContradiction (fun bad => hit (.inr (.inr bad)))
    rw [loss,if_pos ⟨fun eq => hit (.inl eq),won⟩]
    exact Int.not_lt.mp (fun early => hit (.inr (.inl early)))

-- Even if a landing can spend time without changing its phase, a
-- one-beat offer at an available row cannot increase the lower mark.
theorem Table.decreasing (p : Table root a young last) (order : t ≤ n) (within : n ≤ last) :
    p.mark n ≤ p.mark t := by
  induction order with
  | refl => exact Int.le_refl _
  | @step i _ ih =>
    have old := ih (by omega)
    have positive := p.positive i (by omega)
    have cut : Cut root last i 1 := ⟨by decide,within,by omega⟩
    by_cases first : i < young
    · have price := (p.early _ _ cut first).1
      have a := (DeclinePrice.accuracy (n:=1) p.active.1 (by decide)).2.2
      change p.mark (i+1) ≤ _;omega
    · obtain ⟨r,port⟩ := p.anchor
      have new := (p.mature _ _ _ cut (by omega) (p.port _ port)).1
      have a := LeakageStep.prices (span p.active cut)
      change p.mark (i+1) ≤ _;unfold loss at new;split at new <;> omega

-- The best upper price can be attained by a cut longer than one
-- beat. Grant the floor of its rational price for each effective age,
-- not a separately rounded price per beat. This is not a witness.
def allowance (g : Scalar) (e : Nat) := upper g (width g)*e/(width g:Int)

def Table.Prefix (p : Table root a young last) :=
  ∀ e, e ≤ young → e ≤ last → p.mark e ≤ max 1 (target root.gravity a-allowance root.gravity e)

-- Merging the adjacent differences gives the same bound as merging
-- the whole prefix price directly, even after clamping to cell one.
theorem Table.prefix_steps (p : Table root a young last)
    (offer : ∀ i, i < young → i < last →
      p.mark (i+1) ≤ max 1 (p.mark i-(allowance root.gravity (i+1)-allowance root.gravity i))) :
    p.Prefix := by
  intro e age within
  induction e with
  | zero => simp [allowance];exact Int.le_trans p.source (Int.le_max_right ..)
  | succ i ih =>
    have old := ih (by omega) (by omega)
    have next := offer i (by omega) (by omega)
    have pos : 0 < (width root.gravity:Int) := by have := (DeclineBound.maximum root.gravity).1;omega
    have monotone : allowance root.gravity i ≤ allowance root.gravity (i+1) := by
      have paid := (DeclineBound.arithmetic p.active p.initial).1
      unfold allowance;rw [Int.ofNat_succ,Int.mul_add,Int.mul_one]
      apply (Int.le_ediv_iff_mul_le pos).mpr
      exact Int.le_trans (Int.ediv_mul_le _ (by omega)) (by omega)
    change p.mark (i+1) ≤ max 1 (target root.gravity a-allowance root.gravity (i+1))
    omega

-- No extra offer is needed when one beat already has the best
-- price. This includes the old half-cell tie case.
theorem Table.prefix_bound (p : Table root a young last)
    (single : width root.gravity = 1 ∨ lower root.gravity 1 ≠ upper root.gravity 1) : p.Prefix := by
  obtain ⟨lo,hi,_⟩ := DeclineBound.maximum root.gravity
  have unit : upper root.gravity (width root.gravity) ≤ upper root.gravity 1*width root.gravity := by
    rcases single with eq|tie
    · rw [eq,Int.ofNat_one,Int.mul_one];exact Int.le_refl _
    · rw [Int.mul_comm];exact DeclinePrice.tied p.active tie ⟨lo,hi⟩
  have pos : 0 < (width root.gravity:Int) := by omega
  apply p.prefix_steps
  intro i early inside
  have first := (p.early i 1 ⟨by decide,inside,by omega⟩ early).1
  have step : allowance root.gravity (i+1) < allowance root.gravity i+upper root.gravity 1+1 := by
    have old := (Int.ediv_lt_iff_lt_mul pos).mp
      (show upper root.gravity (width root.gravity)*i/(width root.gravity:Int) <
        allowance root.gravity i+1 by unfold allowance;omega)
    apply (Int.ediv_lt_iff_lt_mul pos).mpr
    rw [Int.ofNat_succ,Int.mul_add,Int.mul_one,Int.add_mul,Int.add_mul]
    rw [Int.add_mul] at old;omega
  omega

-- Effective age e may be smaller than wall time t. The first e
-- offers already cover the loss; later offers cannot raise the mark.
theorem Table.young_bound (p : Table root a young last) (prefix' : p.Prefix)
    (age : e ≤ young) (before : e ≤ t) (within : t ≤ last)
    (positive : 1 ≤ x) (prior : DeclineBound.Credit root.gravity a e x) : p.mark t ≤ x := by
  obtain ⟨u,lo,cost,zero,used,phase⟩ := prior
  have pos : 0 < (width root.gravity:Int) := by have := (DeclineBound.maximum root.gravity).1;omega
  have total : u ≤ allowance root.gravity e := (Int.le_ediv_iff_mul_le pos).mpr cost
  have max := Int.le_trans (p.decreasing before within) (prefix' e age (by omega))
  have initial := DeclineBound.target_range a p.initial root.gravity
  by_cases fresh : u = 0
  · have := zero fresh;omega
  by_cases past : u < target root.gravity a
  · have congruent := phase past
    have min := used (by omega)
    have narrow : target root.gravity a-u < 50000 := by dsimp only [target,Aperture.residue];split <;> omega
    omega
  · omega

-- With the reset cap already spent there are no positive idle cuts.
-- Follow the actual partition in the early DP. After the first
-- effective cut a mark below 50000 tracks the positive residue;
-- initially we must also allow the lifted opening target.
theorem Table.direct (p : Table root a young last) (frame : Cut root last t n)
    (early : t < young) (prior : x = a ∨ p.mark t ≤ residue x)
    (paid : lower root.gravity n ≤ k ∧ k ≤ upper root.gravity n)
    (step : ∃ r : Int, 0 ≤ r ∧ r < 1000000 ∧ y = max 1 r ∧ (r-x+k)%50000 = 0) :
    p.mark (t+n) ≤ residue y := by
  have price := (p.early _ _ frame early).1
  obtain ⟨pos,within,span⟩ := frame
  have least := DeclinePrice.least (n:=n) p.active (by omega)
  have floor := p.active.2.1
  have start := Int.le_trans (p.decreasing (Nat.zero_le t) (by omega)) p.source
  have range := DeclineBound.target_range a p.initial root.gravity
  obtain ⟨r,_,_,eq,congruent⟩ := step
  by_cases done : p.mark t ≤ k
  · unfold residue;omega
  have bound : ∃ v : Int, p.mark t ≤ v ∧ v-k < 50000 ∧ (x-v)%50000 = 0 := by
    rcases prior with fresh|small
    · subst x
      exact ⟨target root.gravity a,start,by dsimp only [target,residue];split <;> omega,by omega⟩
    · exact ⟨residue x,small,by unfold residue;omega,by unfold residue;omega⟩
  obtain ⟨v,lo,hi,same⟩ := bound
  unfold residue;omega

-- A mature mark is strictly below the unnormalized launch, except
-- at cell one when even the upper single-beat price cannot pass it.
theorem Table.raw (p : Table root a young last) (late : young ≤ t) (within : t ≤ last) :
    p.mark t < a ∨ a = 1 ∧ upper root.gravity 1 ≤ 1 := by
  have warm := p.warm
  have early := p.early 0 1 ⟨by decide,by omega,by omega⟩ warm
  have paid := early.2 rfl
  have stand := p.decreasing (show 0+1 ≤ t by omega) within
  have init := p.source
  have high := (DeclineBound.target_range a p.initial root.gravity).2.2.1
  have pos := (DeclinePrice.accuracy (n:=1) p.active.1 (by decide)).2.2.2.1
  have := p.active.2.1
  omega

-- Two ways to price an unsaturated prefix. In the first case the
-- indices are identical by construction. In the second case the
-- extra price is available even if some wall-clock beats were idle.
inductive Slow (p : Table root a young last) : Nat → Nat → Int → Prop where
  | direct {t x} (locked : root.body.resets.val = 15) (phase : x = a ∨ p.mark t ≤ residue x) :
      Slow p t t x
  | padded {e t x} (extra : p.Prefix) (time : e ≤ t) (credit : DeclineBound.Credit root.gravity a e x) :
      Slow p e t x

theorem Slow.idle (h : Slow p e t x) (free : root.body.resets.val = 15 → n = 0) :
    Slow p e (t+n) x := by
  cases h with
  | direct locked phase => rw [free locked];exact .direct locked phase
  | padded extra time credit => exact .padded extra (by omega) credit

theorem Table.unsaturated (p : Table root a young last) (clock : here s = here root+t)
    (age : e+(d.val+1) ≤ young) (within : t+(d.val+1) ≤ last)
    (same : s.gravity = root.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (fly : Flight w s.body b (distance w s d))
    (prior : Slow p e t (cell s.body)) :
    Slow p (e+(d.val+1)) (t+(d.val+1)) (cell b) ∧ p.mark (t+(d.val+1)) ≤ cell b := by
  have active : Enabled s.gravity := by rw [same];exact p.active
  cases prior with
  | direct locked phase =>
    obtain ⟨k,lo,hi,rem⟩ := DeclinePrice.payment active.1 aligned legal plain fly
    rw [same] at lo hi
    dsimp only at rem
    have next := p.direct (y:=cell b) (SwingReach.cut clock legal within) (by omega) phase ⟨lo,hi⟩
      ⟨_,rem.1,rem.2.1,rem.2.2,by unfold SwingDrift.rebate;omega⟩
    have := cell_range b
    exact ⟨.direct locked (.inr next),by unfold residue at next;omega⟩
  | padded extra time credit =>
    rw [←same] at credit
    have next := (credit.flight active p.initial aligned legal plain fly).1
    rw [same] at next
    exact ⟨.padded extra (by omega) next,p.young_bound extra age (by omega) within (cell_range _).1 next⟩

-- A full-charge step, including a long interval starting before the
-- boundary and ending after it. The last gate uses its actual launch
-- row, not the best tie observed in some unrelated column.
theorem Table.flight (p : Table root a young last) (time : here s = here root+t)
    (same : s.gravity = root.gravity) (aligned : s.now.val%5 = 0) (legal : legalCut s d)
    (plain : s.soft = false) (full : s.body.turns.val = 63) (live : s.done = false)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (fly : Flight w s.body (gravity w s d).body (distance w s d))
    (early : t+(d.val+1) ≤ last) (lower : p.mark t ≤ cell s.body)
    (grid : young ≤ t → p.mark t = cell s.body → TurnTravel.Active w s.body)
    (launch : young ≤ t → p.slot (d.val+1) s.body.pose.row) :
    let b := (gravity w s d).body
    p.mark (t+(d.val+1)) ≤ cell b ∧
      (d.val+1 = 1 → p.gate s.body.pose.row → rows s.body b ≠ 1) := by
  have frame : Cut root last t (d.val+1) := SwingReach.cut time legal early
  have active : Enabled s.gravity := by rw [same];exact p.active
  by_cases first : t < young
  · obtain ⟨loose,no⟩ := p.early _ _ frame first
    obtain ⟨v,lo,hi,rem⟩ := DeclinePrice.payment active.1 aligned legal plain fly
    rw [same] at lo hi
    have min := DeclinePrice.least (n:=d.val+1) p.active (by omega)
    have pos := p.active.2.1
    dsimp only at rem ⊢
    rw [SwingDrift.rebate,full,show 33-((63-30:Nat):Int) = 0 by decide,Int.mul_zero,Int.zero_mul] at rem
    have := cell_range s.body
    have := cell_range (gravity w s d).body
    refine ⟨by omega,fun single _ eq => ?_⟩
    have := no single;omega
  have late := Nat.le_of_not_lt first
  have eq : step root t (d.val+1) = distance w s d := by
    have sub : (here root+t)%10*5 = s.now.val%50 := by unfold here at *;omega
    have stop : s.now.val%50+5*(d.val+1) = endTick s d-s.now.val+s.now.val%50 := by unfold endTick;omega
    simp only [step,sub,stop,←same,distance,fallDistance,duration,plain,full];rfl
  obtain ⟨offered,miss⟩ := p.mature _ _ _ frame late (launch late)
  rw [eq] at offered miss
  obtain ⟨step',gate⟩ := LeakageStep.physical active aligned legal plain full (grid late) live fits kind fly lower
  exact ⟨Int.le_trans offered step',fun single port row =>
    Int.not_le.mpr (gate (by omega)) (miss single port)⟩

end FirstLock.Leakage
