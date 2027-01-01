import LeakagePath

/- A stricter, row-preserving price for the unsaturated prefix. The
   residual part of the start belongs to the lifted target until the
   first paid cut. Thereafter whole .05 lanes and the small loss can
   be carried separately. A mark is a price, not an execution. -/
namespace FirstLock.LeakageLane
open Scalar Dominance Aperture
open Agenda (here)
open BoundaryFlight.Stride (cell cell_range)
open OrbitEntry (minimum rows Flight Aligned)
open DeclinePrice (Enabled upper lower)
open DeclineBound (width target)

variable {w : World} {s root : State} {d : Fin 10} {g : Scalar}
  {a i x y k m r z : Int} {e f t n young last idle : Nat}

-- Equality may already need a nudge. The non-strict bound from
-- 'crossing' is therefore insufficient to identify the next lane.
def Early (g : Scalar) (a : Int) (e : Nat) := upper g (width g)*e < target g a*width g

-- The common scan guard covers the whole uncut flight, including
-- a delayed start. Use 'young' or 'young+9' for f.
theorem Early.window (active : Enabled g) (initial : 1 ≤ a) (within : e ≤ f)
    (guard : upper g (width g)*f < min (target g a) 50000*width g) : Early g a e := by
  have positive := (DeclineBound.arithmetic active initial).1
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt positive))
    (Int.lt_of_lt_of_le guard (Int.mul_le_mul_of_nonneg_right (Int.min_le_left ..) (Int.ofNat_nonneg _)))

def lane (g : Scalar) (a missed : Int) := ((a-target g a)/50000-missed)%20

def spent (g : Scalar) (a i x : Int) := target g a+i*50000-x

-- 'e' is a budget: the effective age or the compressed wall time.
-- Zero loss retains the actual opening cell, even after waiting. Its
-- lane is not necessarily (a-1)/50000 if the target was lifted.
structure Label (g : Scalar) (a : Int) (e : Nat) (i x : Int) : Prop where
  group : 0 ≤ i ∧ i < 20
  inside : 1 ≤ x ∧ x < 1000000
  cost : spent g a i x*width g ≤ upper g (width g)*e
  loss : let u := spent g a i x
         (u = 0 ∧ x = a) ∨ (0 < u ∧ lower g 1 ≤ u ∧ u < target g a)

theorem start (inside : 1 ≤ a ∧ a < 1000000) (g : Scalar) : Label g a 0 (lane g a 0) a := by
  have := DeclineBound.target_range a inside.1 g
  have eq : spent g a (lane g a 0) a = 0 := by unfold spent lane;omega
  exact ⟨by unfold lane;omega,inside,by simp [eq],Or.inl ⟨eq,rfl⟩⟩

theorem Label.delay (h : Label g a e i x) (active : Enabled g) (initial : 1 ≤ a) (later : e ≤ f) :
    Label g a f i x := by
  have price := (DeclineBound.arithmetic active initial).1
  exact ⟨h.group,h.inside,Int.le_trans h.cost (Int.mul_le_mul_of_nonneg_left
    (by omega) (Int.le_of_lt price)),h.loss⟩

theorem lane_step (g : Scalar) (a z m : Int) : (lane g a z-m)%20 = lane g a (z+m) := by
  unfold lane;omega

private theorem remainder (positive : 0 < k) (paid : lower g 1 ≤ k) (room : k < target g a) :
    1 ≤ target g a-k ∧ target g a-k < 50000 := by
  exact ⟨by omega,by dsimp only [target,residue];split <;> omega⟩

-- Zero loss is the raw prefix only. The lifted target and the
-- minimum positive price force a unique ordinary lane thereafter.
theorem Label.unique (h : Label g a e i x) :
    let u := spent g a i x
    (u = 0 ∧ x = a ∧ i = lane g a 0) ∨
      (0 < u ∧ 1 ≤ target g a-u ∧ target g a-u < 50000 ∧
        x = i*50000+(target g a-u) ∧ x/50000 = i) := by
  rcases h.loss with ⟨fresh,eq⟩|⟨positive,paid,room⟩
  · have := h.group
    exact Or.inl ⟨fresh,eq,by unfold spent at fresh;unfold lane;omega⟩
  · have range := remainder positive paid room
    right;dsimp only [spent] at positive range ⊢;omega

-- 'm' missing boost lanes are subtracted before reducing modulo 20.
-- Euclidean division here is floor division, even when i-m is negative.
theorem Label.pay (h : Label g a e i x) (active : Enabled g) (early : Early g a (e+n))
    (len : 1 ≤ n ∧ n ≤ 10) (price : lower g n ≤ k ∧ k ≤ upper g n)
    (step : let raw := x+(n:Int)*2000000-m*50000-k-r*1000000
            0 ≤ raw ∧ raw < 1000000 ∧ y = max 1 raw) :
    let j := (i-m)%20
    r = 2*(n:Int)+(i-m)/20 ∧ Label g a (e+n) j y ∧ spent g a j y = spent g a i x+k := by
  obtain ⟨_,_,rate⟩ := DeclineBound.maximum g
  have part := Int.le_trans (Int.mul_le_mul_of_nonneg_right price.2 (Int.ofNat_nonneg (width g)))
    (rate n len.1 len.2)
  have old := h.cost
  have cost : (spent g a i x+k)*width g ≤ upper g (width g)*(↑(e+n:Nat):Int) := by
    rw [Int.add_mul,Int.ofNat_add,Int.mul_add];omega
  have room : spent g a i x+k < target g a := by
    apply Int.lt_of_not_ge;intro bad
    exact Int.not_le.mpr early (Int.le_trans (Int.mul_le_mul_of_nonneg_right bad (Int.ofNat_nonneg (width g))) cost)
  have paid := Int.le_trans (DeclinePrice.least active len) price.1
  have floor := active.2.1
  have prior := h.loss
  dsimp only at prior
  have remain := remainder (by omega) (by omega) room
  unfold spent at remain
  dsimp only at step ⊢
  have rows : r = 2*(n:Int)+(i-m)/20 := by omega
  have eq : spent g a ((i-m)%20) y = spent g a i x+k := by unfold spent;omega
  exact ⟨rows,⟨by omega,by omega,by rw [eq];exact cost,Or.inr ⟨by omega,by omega,by omega⟩⟩,eq⟩

def missing (s : State) (d : Fin 10) := (d.val+1:Int)*(33-((s.body.turns.val-30:Nat):Int))

def falling (s : State) (d : Fin 10) (i : Int) := 2*(d.val+1:Int)+(i-missing s d)/20

-- Do not cut an interval at each virtual beat. 'distance' samples
-- its two clock endpoints using the actual charge. The projected
-- absolute height resolves ties at the actual launch row.
def quote (w : World) (s : State) (d : Fin 10) (x : Int) :=
  OrbitSchedule.projected s.body.pose.row x (distance w s d)-(s.body.pose.row-1)*1000000

structure Cut (w : World) (s : State) (d : Fin 10) : Prop where
  active : Enabled s.gravity
  valid : Reach.Valid w s.body
  on : s.done = false
  aligned : s.now.val%5 = 0
  legal : legalCut s d
  plain : s.soft = false
  whole : 1 ≤ minimum s.gravity s.body.turns.val
  fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale

private theorem Cut.one (c : Cut w s d) : 1 ≤ distance w s d :=
  Int.le_trans c.whole (RowBudget.least c.aligned c.legal c.plain c.active.1.1)

-- On a positive, unclipped interval 'fast' updates the landing body
-- without ever going through the blocked-probe lock test.
private theorem free (w : World) (s : State) (dt x : Scalar) (k : Nat) (one : 1 ≤ x)
    (fit : ¬int k < x) :
    (BoundaryFlight.fast w s dt x k).done = s.done ∧ (BoundaryFlight.fast w s dt x k).held = s.held := by
  have pos : ¬x ≤ 0 := fun le => Int.not_lt.mpr one (Int.lt_of_le_of_lt le (by decide))
  have empty : ¬0 < x-x := by
    change ¬ (0:Scalar).units < (round (x.units-x.units) 1).units
    rw [Int.sub_self];decide
  have off : ¬decide (0 < x-(if int k < x then int k else x)) = true := by
    rw [if_neg fit];simpa using empty
  suffices ∃ b, BoundaryFlight.fast w s dt x k = {s with body:=b} by
    obtain ⟨_,eq⟩ := this;rw [eq];exact ⟨rfl,rfl⟩
  rw [BoundaryFlight.fast,if_neg pos]
  change ∃ b : Body, (if decide (0 < x-(if int k < x then int k else x))
    then _ else ({s with body:=_} : State)) = {s with body:=b}
  rw [if_neg off];exact ⟨_,rfl⟩

-- The unclipped natural cut is still live. This also applies to a
-- synthetic source whose only changed field is the sub-row height.
private theorem Cut.live (c : Cut w s d) (single : Aligned w s.body) :
    (gravity w s d).done = false ∧ (gravity w s d).held = s.held := by
  let x := distance w s d
  let k := Timed.clearance w 41 s.body.pose
  have a := c.fit
  have cap : k < 41 := TurnTravel.room _ c.valid.free
  have lo : (scale:Int) ≤ x.units := by rw [←unit_one];exact c.one
  have air : grounded w.board s.body.pose = false := by
    cases grounded' : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos grounded',Int.ofNat_zero,Int.zero_mul] at a
      exact False.elim (Int.not_le.mpr (by decide : 0 < (scale:Int)) (Int.le_trans lo a))
  obtain ⟨b,hit,down⟩ := single air
  have steps : BoundaryFlight.steps w s.body b = k := by
    unfold rows at down;simp only [BoundaryFlight.steps,down,Int.sub_add_cancel,Int.toNat_ofNat]
  have enough : ¬int k < x := by
    change ¬(int k).units < _;rw [integral _ (by omega) (by omega)];exact Int.not_lt.mpr a
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=FirstLock.cap 7 (s.safe.val-1)}
  have live := free w t (duration s d) x k c.one enough
  have ok : t.done = false := c.on
  rw [ok] at live
  rw [BoundaryFlight.first_wait c.valid hit c.on c.legal,steps];split <;> exact live

-- Both a physical cell and a virtual smaller mark use this identical
-- transition. In particular the price is positive and the cut moves
-- at least one row per beat, including when the last probe was a tie.
structure Offer (w : World) (s : State) (d : Fin 10) (a : Int) (e : Nat) (i x y : Int) : Prop where
  paid : Label s.gravity a (e+(d.val+1)) ((i-missing s d)%20) y
  loss : let k := spent s.gravity a ((i-missing s d)%20) y-spent s.gravity a i x
         lower s.gravity (d.val+1) ≤ k ∧ k ≤ upper s.gravity (d.val+1)
  down : (d.val+1:Int) ≤ falling s d i
  exact : quote w s d x = falling s d i*1000000+y

-- 'z' is the sum of earlier missing lanes, not a chosen phase.
-- The whole-interval charge is strictly positive, so no raw label
-- can reappear after this transition.
theorem Offer.progress (o : Offer w s d a e i x y) (h : Label s.gravity a e i x)
    (active : Enabled s.gravity) (history : i = lane s.gravity a z) :
    let j := lane s.gravity a (z+missing s d)
    let u := spent s.gravity a j y
    spent s.gravity a i x < u ∧ 1 ≤ target s.gravity a-u ∧ target s.gravity a-u < 50000 ∧
      y = j*50000+(target s.gravity a-u) ∧ y/50000 = j ∧ x < quote w s d x := by
  rw [←lane_step,←history]
  have prior := h.loss
  have price := o.loss
  have floor := DeclinePrice.least (n:=d.val+1) active (by omega)
  have rate := active.2.1
  have lane := o.paid.unique
  have start := h.inside
  have stop := o.paid.inside
  have down := o.down
  have measured := o.exact
  dsimp only at prior price lane ⊢;omega

private theorem Cut.probe (c : Cut w s d) (single : Aligned w s.body) :
    let q := gravity w s d
    q.done = false ∧ Flight w s.body q.body (distance w s d) ∧
      quote w s d (cell s.body) = rows s.body q.body*1000000+cell q.body := by
  obtain ⟨live,held⟩ := c.live single
  have fly := (OrbitEntry.aligned_probe c.valid single c.on c.legal c.one live).resolve_right
    (fun over => Int.not_lt.mpr c.fit over.1) |>.2
  have kind := (Reach.step (s:=s) c.valid (.wait d)).kind
  rw [if_pos (show s.held = ((motion w).step s (.wait d)).held from held.symm)] at kind
  have exact := OrbitSchedule.aligned_height c.valid single c.on c.legal c.one c.fit fly.1 kind
  dsimp only at exact ⊢
  exact ⟨live,fly,by unfold quote;omega⟩

theorem Cut.flight (c : Cut w s d) (single : Aligned w s.body)
    (h : Label s.gravity a e i (cell s.body)) (early : Early s.gravity a (e+(d.val+1))) :
    let q := gravity w s d
    rows s.body q.body = falling s d i ∧ Offer w s d a e i (cell s.body) (cell q.body) := by
  obtain ⟨_,fly,exact⟩ := c.probe single
  obtain ⟨k,lo,hi,rem⟩ := DeclinePrice.payment c.active.1 c.aligned c.legal c.plain fly
  obtain ⟨rows',next,add⟩ := h.pay (n:=d.val+1) (m:=missing s d)
    (y:=cell (gravity w s d).body) (r:=rows s.body (gravity w s d).body)
    c.active early (by omega) ⟨lo,hi⟩ (by rw [Int.ofNat_succ];exact rem)
  rw [Int.ofNat_succ] at rows'
  have speed : CoastLine.Speed s.gravity := ⟨c.active.1.1,Int.lt_trans c.active.1.2 (by decide)⟩
  have down := (CoastLine.physical speed c.whole c.aligned c.legal c.plain fly).down
  unfold CoastLine.displacement at down
  have := h.inside
  have := next.inside
  exact ⟨rows',next,by dsimp only;omega,by unfold falling;omega,by unfold falling;omega⟩

-- Realize a candidate price locally by replacing only y. The board,
-- absolute row, input, clock, gravity, charge and the entire uncut
-- duration stay fixed. This does not claim the prefix can reach it.
private theorem Cut.sample (c : Cut w s d) (inside : 1 ≤ x ∧ x < 1000000) :
    ∃ z : Scalar, let v := {s with body:={s.body with y:=z}}
      Cut w v d ∧ TurnTravel.Active w v.body ∧ cell v.body = x := by
  let r := s.body.pose.row
  have row : -2 ≤ r ∧ r ≤ 41 := by
    have := clear_y _ _ c.valid.free;simp only [r,Pose.row,Kind.origin];split <;> omega
  let y := int ((r-1)*1000000+x)/1000000
  let z := if y.isInt then y+frac 1 1000000 else y
  let v := {s with body:={s.body with y:=z}}
  have near : Micro.Near z ((r-1)*1000000+x) := by
    have h := Micro.Near.unscale r x (by omega) (by omega) (by omega) inside.2
    rw [show max 1 x = x by omega] at h;exact h
  have good := near.inside inside.1 inside.2
  have active : TurnTravel.Active w v.body :=
    TurnTravel.regular_active c.valid.free (interior_regular _ good)
  have whole : Micro.Step 1 1000000 1000000 41000000 := by unfold Micro.Step;decide
  obtain ⟨k,lo,hi,eq⟩ := near.quantize (by omega) (by omega) whole
  refine ⟨z,⟨c.active,Reach.restored c.valid.free good.cell.2.1,c.on,c.aligned,c.legal,c.plain,c.whole,c.fit⟩,
    active,?_⟩
  change max 1 ((((z+1)*1000000+frac 1 2).floor)%1000000) = x
  rw [eq];omega

-- A virtual price needs no corresponding reachable prefix. Locally
-- the normalized launch above suffices to price every available cut.
theorem Cut.price (c : Cut w s d) (mark : Label s.gravity a f i x)
    (early : Early s.gravity a (f+(d.val+1))) :
    Offer w s d a f i x (quote w s d x%1000000) ∧
      ∀ z, x ≤ z → z < 1000000 → quote w s d x ≤ quote w s d z := by
  obtain ⟨y,small,active,same⟩ := c.sample mark.inside
  let v := {s with body:={s.body with y:=y}}
  have label : Label v.gravity a f i (cell v.body) := by rw [same];exact mark
  have next := (small.flight (OrbitEntry.aligned active) label early).2
  rw [same] at next
  have h : Offer w s d a f i x (cell (gravity w v d).body) := ⟨next.paid,next.loss,next.down,next.exact⟩
  have low := h.exact
  have inside := h.paid.inside
  have eq : quote w s d x%1000000 = cell (gravity w v d).body := by omega
  refine ⟨by rw [eq];exact h,fun z lower high => ?_⟩
  have lim := TurnTravel.room _ c.valid.free
  have fit := c.fit
  have short : (distance w s d).floor ≤ 40 := by
    change (distance w s d).units/(scale:Int) ≤ 40
    simp only [scale,Nat.reducePow] at fit ⊢;omega
  exact Int.sub_le_sub_right (OrbitSchedule.ordered_height active c.one ⟨mark.inside.1,lower,high⟩ short
    (Int.le_refl _)) _

-- Every admissible duration at the larger phase is admitted at the
-- smaller one, with identical whole-row motion and a no-larger cell.
theorem Cut.dominate (c : Cut w s d) (single : Aligned w s.body)
    (actual : Label s.gravity a e i (cell s.body)) (mark : Label s.gravity a f i x)
    (lower : x ≤ cell s.body) (first : Early s.gravity a (e+(d.val+1)))
    (second : Early s.gravity a (f+(d.val+1))) :
    let q := gravity w s d
    let y := quote w s d x%1000000
    rows s.body q.body = falling s d i ∧ Offer w s d a e i (cell s.body) (cell q.body) ∧
      Offer w s d a f i x y ∧ y ≤ cell q.body := by
  obtain ⟨down,real⟩ := c.flight single actual first
  obtain ⟨next,order⟩ := c.price mark second
  have high := real.exact
  have low := next.exact
  have le := order _ lower actual.inside.2
  exact ⟨down,real,next,by omega⟩

-- Attach the refined price to the original slow transition. The age
-- used by the lane table can be a compressed time, whereas the basin
-- continues to use the actual clock and its effective-height proof.
theorem slow {p : Leakage.Table root a young last} {b : LeakagePath.Basin p}
    (h : LeakagePath.At b t s (cell s.body)) (c : Cut w s d) (single : Aligned w s.body)
    (time : here s = here root+t) (same : s.gravity = root.gravity) (cool : s.body.turns.val < 63)
    (within : t+(d.val+1) ≤ last) (kept : (gravity w s d).body.turns = s.body.turns)
    (height : b.floor ≤ signed (gravity w s d).body.pose.y)
    (actual : Label root.gravity a e i (cell s.body)) (mark : Label root.gravity a e i x)
    (lower : x ≤ cell s.body) (early : Early root.gravity a (e+(d.val+1))) :
    let q := gravity w s d
    let j := (i-missing s d)%20
    let y := quote w s d x%1000000
    LeakagePath.At b (t+(d.val+1)) q (cell q.body) ∧
      rows s.body q.body = falling s d i ∧ Label root.gravity a (e+(d.val+1)) j (cell q.body) ∧
      Label root.gravity a (e+(d.val+1)) j y ∧ y ≤ cell q.body := by
  have next := h.slow time same cool within kept height c.aligned c.legal c.plain (c.probe single).2.1
  rw [←same] at actual mark early ⊢
  obtain ⟨down,paid,small,le⟩ := c.dominate single actual mark lower early early
  exact ⟨next,down,paid.paid,small.paid,le⟩

-- Advance the schedule, not the body, by deleting whole idle frames
-- at the initial support. The last launch in the constant-gravity
-- epoch may finish at a rising boundary; price it before that rise.
def earlier (s : State) (idle : Nat) :=
  {s with now:=⟨s.now.val-idle/10*50,by have := s.now.isLt;omega⟩}

-- The event timestamp and the possible rate increment are external
-- to the fall. A matching pair of binary endpoints has the same
-- physical result, not just the same rounded price.
private theorem body_at {s q : State} (same : s.body = q.body) (w : World) (dt : Scalar)
    (forced : Bool) (fuel : Nat) (x : Scalar) :
    (descend w dt forced fuel x s).body = (descend w dt forced fuel x q).body := by
  induction fuel generalizing s q x with
  | zero => exact same
  | succ n ih =>
    rw [descend,descend]
    split
    · exact same
    dsimp only;rw [same];split
    · split <;> rfl
    · apply ih;rfl

theorem Cut.frame (c : Cut w s d) (time : here s = here root+idle+t)
    (same : s.gravity = root.gravity) (stable : here s/10 ≤ max (here root/10) 7200) :
    let q := earlier s idle
    here q = here root+idle%10+t ∧ q.target = s.target ∧ q.body = s.body ∧
      q.gravity = OrbitSchedule.rateAt root (here q) ∧ Cut w q d ∧ duration q d = duration s d ∧
      distance w q d = distance w s d ∧ (gravity w q d).body = (gravity w s d).body ∧
      ∀ x, quote w q d x = quote w s d x := by
  let q := earlier s idle
  have tick : q.now.val = s.now.val-idle/10*50 := rfl
  have clock : here q = here root+idle%10+t := by unfold here at *;omega
  have unchanged : q.gravity = OrbitSchedule.rateAt root (here q) := by
    rw [OrbitSchedule.rateAt,show here q/10-max (here root/10) 7200 = 0 by omega];exact same
  have cut := c.legal
  have aligned := c.aligned
  have slot : q.now.val%50 = s.now.val%50 := by unfold here at time;omega
  have step : endTick q d-q.now.val = endTick s d-s.now.val := by unfold endTick;omega
  have legal : legalCut q d := by
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq] at cut ⊢;omega
  have span : duration q d = duration s d := by rw [duration,duration,slot,step]
  have eq : distance w q d = distance w s d := by rw [distance,span];rfl
  have offer : Cut w q d :=
    ⟨c.active,c.valid,c.on,by omega,legal,c.plain,c.whole,by rw [eq];exact c.fit⟩
  refine ⟨clock,rfl,rfl,unchanged,offer,span,eq,?_,fun x => ?_⟩
  · change (gravity w q d).body = _
    simp only [gravity,offer.on,c.on,legal,c.legal,span,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> split <;> apply body_at <;> rfl
  · change quote w q d x = _
    rw [quote,eq];rfl

end FirstLock.LeakageLane
