import Leakage
import LeakageYoung

/- Physical interface to the minimum-phase lower bound. Follow a useful
   prefix up to its very first gate; the launch mask excludes sources
   already inside the gate. No witness or repeatable return is assumed. -/
namespace FirstLock.LeakagePath
open Scalar Aperture
open Agenda (here)
open BoundaryFlight.Stride (Grid cell cell_range)
open OrbitEntry (Flight rows minimum)
open LeakageYoung (Plan Fits space)

variable {w : World} {root s q : State} {d : Fin 10} {a x : Int}
  {young last t n e j : Nat} {p : Leakage.Table root a young last}

structure Basin (p : Leakage.Table root a young last) where
  floor : Int
  prices : Plan
  start : prices.initial = root.body.turns.val
  stable : prices.gravity = root.gravity
  height : prices.room = (signed root.body.pose.y-floor+1)*1000000-a-1
  age : prices.young ≤ (young:Int)
  -- A capped route uses only the actual early offers; the extra
  -- prefix bound is needed only if an idle can precede a slow flight.
  extra : root.body.resets.val < 15 → root.body.turns.val < 63 → p.Prefix

variable {b : Basin p}

def room (b : Basin p) (s : State) (x : Int) := (signed s.body.pose.y-b.floor+1)*1000000-x-1

-- The normalized cell is known at the instant of the first successful
-- whole step. Up to then use the unique launch cell a, even if a raw
-- restore can first spend time on support.
structure At (b : Basin p) (t : Nat) (s : State) (x : Int) : Prop where
  lower : p.mark t ≤ x
  norm : x = a ∨ Grid s.body
  cool : s.body.turns.val < 63 → ∃ j e, s.body.turns.val = b.prices.initial+j ∧
    Fits b.prices j e (room b s x) ∧ Leakage.Slow p e t x

theorem start (b : Basin p) : At b 0 root a := by
  refine ⟨Int.le_trans p.source (DeclineBound.target_range a p.initial _).2.2.1,
    Or.inl rfl,fun cool => ⟨0,0,b.start.symm,?_,?_⟩⟩
  · rw [room,←b.height];exact LeakageYoung.start _
  · by_cases locked : root.body.resets.val = 15
    · exact .direct locked (.inl rfl)
    · exact .padded (b.extra (by omega) cool) (Nat.le_refl _) (DeclineBound.start ..)

-- Failed presses, flags, shifts, instant slams and blocked intervals
-- have this same projection. Advancing wall time spends no effective
-- beat and cannot make the stored lower bound larger.
theorem At.idle (h : At b t s x) (within : t+n ≤ last) (free : root.body.resets.val = 15 → n = 0)
    (same : q.body.turns = s.body.turns)
    (down : signed q.body.pose.y ≤ signed s.body.pose.y) (phase : Grid s.body → Grid q.body) :
    At b (t+n) q x := by
  refine ⟨Int.le_trans (p.decreasing (by omega) within) h.lower,h.norm.imp_right phase,fun cool => ?_⟩
  rw [same] at cool
  obtain ⟨j,e,stage,fit,prior⟩ := h.cool cool
  refine ⟨j,e,by rw [same,stage],?_,prior.idle free⟩
  unfold Fits at fit ⊢;unfold room at fit ⊢;omega

-- The first lift bound comes from the useful outgoing edges whose
-- source has minimum charge no higher than the opening charge. Later
-- turns may use the full two-row kick bound, including unsuccessful
-- re-entry attempts which move back down first.
theorem At.turn (h : At b t s x) (amount : q.body.turns.val = min 63 (s.body.turns.val+1))
    (height : b.floor ≤ signed s.body.pose.y) (inside : x < 1000000)
    (first : s.body.turns.val = root.body.turns.val → signed q.body.pose.y-signed s.body.pose.y ≤ b.prices.lift)
    (later : signed q.body.pose.y-signed s.body.pose.y ≤ 2) (phase : Grid s.body → Grid q.body) :
    At b t q x := by
  refine ⟨h.lower,h.norm.imp_right phase,fun cool => ?_⟩
  obtain ⟨j,e,stage,fit,prior⟩ := h.cool (by omega)
  refine ⟨j+1,e,by omega,fit.turn (by unfold room;omega) (by omega) ?_,prior⟩
  unfold room;split
  · rename_i zero
    have := first (by rw [stage,zero,b.start,Nat.add_zero]);omega
  · omega

-- Between the last slow flight and the first full flight an arbitrary
-- number of such idle or turn edges may have changed the clock slot.
theorem At.slow (h : At b t s (cell s.body)) (time : here s = here root+t) (same : s.gravity = root.gravity)
    (cool : s.body.turns.val < 63) (within : t+(d.val+1) ≤ last)
    (kept : q.body.turns = s.body.turns) (height : b.floor ≤ signed q.body.pose.y)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : Flight w s.body q.body (distance w s d)) : At b (t+(d.val+1)) q (cell q.body) := by
  obtain ⟨j,e,stage,fit,prior⟩ := h.cool cool
  obtain ⟨next,bound⟩ := fit.flight (same.trans b.stable.symm) stage cool height aligned legal plain fly
  have enough := b.age
  obtain ⟨credit,lower⟩ := p.unsaturated time (by omega) within same aligned legal plain fly prior
  exact ⟨lower,Or.inr fly.1,fun _ => ⟨j,e+(d.val+1),by rw [kept,stage],next,credit⟩⟩

-- One full flight covers both a whole transition crossing 'young'
-- and a mature row-specific tie. At cell one with no possible gate,
-- neither the price nor the gate test needs a normalized departure.
theorem At.full (h : At b t s (cell s.body)) (time : here s = here root+t)
    (same : s.gravity = root.gravity) (within : t+(d.val+1) ≤ last)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (hot : s.body.turns.val = 63) (live : s.done = false) (valid : Reach.Valid w s.body)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (fly : Flight w s.body (gravity w s d).body (distance w s d))
    (slot : 2*(d.val+1) ≤ Timed.clearance w 41 s.body.pose → p.slot (d.val+1) s.body.pose.row) :
    let q := gravity w s d
    ((q.body.turns = s.body.turns) → At b (t+(d.val+1)) q (cell q.body)) ∧
      (p.gate s.body.pose.row → rows s.body q.body ≠ 1) := by
  have active : DeclinePrice.Enabled s.gravity := by rw [same];exact p.active
  suffices p.mark (t+(d.val+1)) ≤ cell (gravity w s d).body ∧
      (p.gate s.body.pose.row → rows s.body (gravity w s d).body ≠ 1) from
    ⟨fun kept => ⟨this.1,Or.inr fly.1,fun cold => False.elim (by rw [kept,hot] at cold;omega)⟩,this.2⟩
  by_cases tiny : a = 1 ∧ DeclinePrice.upper root.gravity 1 ≤ 1
  · have closed := DeclinePrice.closed active.1 (by rw [same];exact tiny.2) aligned legal plain hot fits fly
    have mark := Int.le_trans (p.decreasing (Nat.zero_le _) within) p.source
    have high := (DeclineBound.target_range a p.initial root.gravity).2.2.1
    have := cell_range (gravity w s d).body
    exact ⟨by omega,by omega⟩
  have span := LeakageStep.span (w:=w) active aligned legal plain hot
  have grid (late : young ≤ t) (eq : p.mark t = cell s.body) : TurnTravel.Active w s.body := by
    rcases h.norm with raw|norm
    · have := (p.raw late (by omega)).resolve_right tiny;omega
    · exact TurnTravel.regular_active valid.free (Dominance.interior_regular _ norm.inside)
  obtain ⟨lo,closed⟩ := p.flight time same aligned legal plain hot live fits kind fly within h.lower grid
    (fun _ => slot (LeakageStep.clearance span fits))
  exact ⟨lo,fun port one => closed (LeakageStep.gate_duration span fly one) port one⟩

-- With the same owner and low, the engine's fuel cannot refund a
-- reset, whether this is one move or a whole prefix.
private theorem no_refund (path : Reach.Trace w root s) (held : s.held = root.held)
    (old : s.body.low = root.body.low) : root.body.resets.val ≤ s.body.resets.val := by
  have fuel := path.cost
  change min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16) ≤
    min 40 (root.body.low.val-126)*16+(15-root.body.resets.val)+(if root.held then 0 else 41*16) at fuel
  rw [held,old] at fuel;omega

-- Unlimited soft drop and a natural overrun may change the clock
-- without changing the phase. Neither must be charged to young.
theorem At.overrun (h : At b t s (cell s.body)) (within : t+(d.val+1) ≤ last)
    (valid : Reach.Valid w s.body) (sdf : w.handling.sdf = 41)
    (single : OrbitEntry.Aligned w s.body) (on' : s.done = false)
    (legal : legalCut s d) (one : 1 ≤ distance w s d) (live : (gravity w s d).done = false)
    (aligned : s.now.val%5 = 0) (unchanged : (gravity w s d).body.low = s.body.low)
    (held : root.held) (old : s.body.low = root.body.low) (path : Reach.Trace w root (gravity w s d))
    (over : (Timed.clearance w 41 s.body.pose:Int)*scale < (distance w s d).units) :
    let q := gravity w s d
    At b (t+(d.val+1)) q (cell q.body) := by
  obtain ⟨_,same,spare⟩ := (OrbitEntry.aligned_probe valid single on' legal one live).resolve_left
    (fun fit => Int.not_le.mpr over fit.1)
  have free := Nat.lt_of_le_of_lt
    (no_refund path ((path.held held).trans held.symm) (unchanged.trans old)) spare
  dsimp only;rw [same]
  obtain ⟨_,idle|⟨course,down,grid,_⟩⟩ := BoundaryFlight.Stride.carry_wait valid sdf on' legal live
    aligned (fun _ _ => one)
  · exact h.idle within (by omega) (by rw [idle]) (by rw [idle];exact Int.le_refl _)
      (fun old => by rw [idle];exact old.copy rfl rfl)
  · obtain ⟨_,_,turns,_⟩ := course.counters.resolve_left (fun reset => by
      have low := reset.1;rw [←reset.2.1,unchanged] at low;omega)
    exact h.idle within (by omega) turns (Int.le_of_lt down) (fun _ => grid)

-- A grounded spare can idle at the root, but any departure with
-- positive clearance has spent that reset. An airborne spare does
-- not satisfy this test: its first overrun may remain live.
theorem capped (sdf : w.handling.sdf = 41) (held : root.held) (path : Reach.Trace w root s)
    (old : s.body.low = root.body.low)
    (mode : root.body.resets.val = 15 ∨ root.body.resets.val = 14 ∧ grounded w.board root.body.pose ∧
      ∃ t, Route w SwingEntry.Inherited root s t)
    (room : 0 < Timed.clearance w 41 s.body.pose) : s.body.resets.val = 15 := by
  rcases mode with cap|⟨spare,ground,t,pre⟩
  · have := no_refund path ((path.held held).trans held.symm) old;omega
  apply Nat.le_antisymm (by omega);apply Nat.le_of_not_lt;intro left
  have pose := (((SwingEntry.untouched sdf spare pre).2 left).2 ground).1
  rw [pose,Timed.clearance,if_pos ground] at room;omega

-- This excludes an overrun on a capped, record-free departure for
-- every legal duration, in particular one beat just above clearance.
theorem live_flight (valid : Reach.Valid w s.body) (single : OrbitEntry.Aligned w s.body)
    (on' : s.done = false) (legal : legalCut s d) (one : 1 ≤ distance w s d)
    (cap : s.body.resets.val = 15) (live : (gravity w s d).done = false)
    (old : (gravity w s d).body.low = s.body.low) :
    (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale ∧
      Flight w s.body (gravity w s d).body (distance w s d) := by
  apply (OrbitEntry.aligned_probe valid single on' legal one live).resolve_right
  intro over
  have up : s.body.resets.val ≤ (gravity w s d).body.resets.val :=
    no_refund (Reach.step (s:=s) valid (.wait d)) (Approach.gravity_held w s d) old
  have := over.2.2;omega

private theorem ray (on' : s.done = false) (legal : legalCut s d) (live : (gravity w s d).done = false)
    (down : 0 < rows s.body (gravity w s d).body)
    (room : rows s.body (gravity w s d).body ≤ (Timed.clearance w 41 s.body.pose:Int)) :
    ∃ i : Nat, (i:Int) = rows s.body (gravity w s d).body ∧ i ≤ Timed.clearance w 41 s.body.pose ∧
      (gravity w s d).target = TurnTravel.row s.target i := by
  have cast := Int.toNat_of_nonneg (Int.le_of_lt down)
  exact ⟨_,cast,by omega,fall_location on' legal live cast.symm (by omega)⟩

-- No positive launch loss or minimum-phase table is required here.
-- Check the real departure clock, including intervals ending on the
-- first rise. A direct lock at the bottom would already put the source
-- in the zero-wait gate. Only live productive destinations need the
-- no-new-low property, which follows from the layout's height labels.
theorem stable_gate {wanted : Spatial.Signature → Prop} {layout : CoastWave.Layout w root wanted}
    {scan : SwingEntry.Scan layout}
    (vertex : layout.vertex s.target) (outside : ¬layout.gate s.target)
    (label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val)
    (all : scan.trace.full) (ports : ∀ gap room, (gap,room) ∈ scan.trace.exits → gap = 1 ∨ room < 4)
    (useful : ∀ z, layout.vertex z → layout.gate z → layout.productive z)
    (initial : DeclinePrice.Gravity root.gravity) (cheap : DeclinePrice.upper root.gravity 1 ≤ 1)
    (whole : 1 ≤ minimum root.gravity root.body.turns.val) (sdf : w.handling.sdf = 41)
    (start : root.now.val%5 = 0) (rate : s.gravity = CoastWave.rate root t)
    (within : t+(d.val+1) ≤ RowBudget.stable root) (aligned : s.now.val%5 = 0)
    (on' : s.done = false) (legal : legalCut s d) (valid : Reach.Valid w s.body)
    (single : OrbitEntry.Aligned w s.body) (old : s.body.low = root.body.low)
    (pressure : 0 < Timed.clearance w 41 s.body.pose → s.body.resets.val = 15) :
    let q := gravity w s d
    (q.done = false ∧ ¬layout.gate q.target) ∨ (q.done ∧ ¬wanted q.target.key) := by
  obtain ⟨length,first⟩ := GateLedger.launch start
  have same : s.gravity = root.gravity := by
    have stable := GateLedger.same_rate (root:=root) (t:=0) (n:=t+1)
      (by unfold GateLedger.remaining at length;omega) (Nat.lt_succ_self t)
    rw [Nat.zero_add] at stable;exact rate.trans (stable.trans first)
  have up : root.gravity ≤ s.gravity := by rw [same];exact Int.le_refl _
  have one : 1 ≤ distance w s d := by
    cases soft : s.soft with
    | false =>
      have bound := RowBudget.probe_mono initial.1 up
        (show root.body.turns.val ≤ s.body.turns.val by omega) (by omega)
      exact Int.le_trans (Int.le_trans whole bound)
        (RowBudget.least aligned legal soft (Int.le_trans initial.1 up))
    | true =>
      exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
        (OrbitEntry.infinite_floor sdf soft aligned legal)
  have target := CoastMotion.natural_target valid single on' legal (.inr one)
  dsimp only at target ⊢
  cases live : (gravity w s d).done with
  | true =>
    right;refine ⟨rfl,fun paid => ?_⟩
    rw [target.2 live] at paid
    exact outside (CoastWave.Layout.natural vertex paid).1
  | false =>
    left;refine ⟨rfl,fun hit => ?_⟩
    obtain ⟨_,idle|⟨course,down,_,_⟩⟩ := BoundaryFlight.Stride.carry_wait valid sdf on' legal live
      aligned (fun _ _ => one)
    · apply outside;simpa only [State.target,idle,Approach.gravity_held] using hit
    have positive : 0 < rows s.body (gravity w s d).body := Int.sub_pos_of_lt down
    obtain ⟨i,cast,space,motion⟩ := ray on' legal live positive target.1
    have next := layout.ray _ i vertex space
    rw [←motion] at next
    have high : signed root.body.low ≤ signed (gravity w s d).body.pose.y :=
      layout.high _ next (useful _ next hit)
    have kept := course.counters.resolve_left (fun fresh => by have := fresh.1;rw [old] at this;omega)
    obtain ⟨fits,fly⟩ := live_flight valid single on' legal one (pressure (by omega)) live kept.2.1
    have plain : s.soft = false := by
      cases soft : s.soft
      · rfl
      · have large := OrbitEntry.infinite_floor sdf soft aligned legal
        have small : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target vertex
        simp only [scale,Nat.reducePow] at fits large;omega
    rw [motion] at hit
    obtain ⟨odd,full,member⟩ := SwingEntry.odd_gate vertex outside label (.inl all)
      initial.1 up aligned legal plain fits space hit
    have closed := DeclinePrice.closed (s:=s) (by rw [same];exact initial) (by rw [same];exact cheap)
      aligned legal plain full fits fly
    have := ports _ _ member;omega

-- A candidate finish from a useful nonterminal source. The graph
-- labels here are the same local checks as in the stable ratio bound.
-- The one-row ports can always launch a two-row-clearance beat. Any
-- longer odd exit on a ray of at most three rows cannot be reached.
theorem no_gate {wanted : Spatial.Signature → Prop} {layout : CoastWave.Layout w root wanted}
    {scan : SwingEntry.Scan layout} (h : At b t s (cell s.body))
    (vertex : layout.vertex s.target) (outside : ¬layout.gate s.target)
    (label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val)
    (all : scan.trace.full) (ports : ∀ gap room, (gap,room) ∈ scan.trace.exits →
      gap = 1 ∨ room < 4)
    (time : here s = here root+t) (same : s.gravity = root.gravity)
    (within : t+(d.val+1) ≤ last) (aligned : s.now.val%5 = 0) (legal : legalCut s d)
    (plain : s.soft = false) (on' : s.done = false) (live : (gravity w s d).done = false)
    (valid : Reach.Valid w s.body) (single : OrbitEntry.Aligned w s.body)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (fly : Flight w s.body (gravity w s d).body (distance w s d))
    (port : (1,Timed.clearance w 41 s.body.pose) ∈ scan.trace.exits →
      layout.gate (TurnTravel.row s.target 1) → p.gate s.body.pose.row) :
    ¬layout.gate (gravity w s d).target := by
  intro hit
  have up : root.gravity ≤ s.gravity := by rw [same];exact Int.le_refl _
  have one : 1 ≤ minimum s.gravity s.body.turns.val := by
    have base := b.prices.whole
    rw [b.start,b.stable] at base
    exact Int.le_trans base (RowBudget.probe_mono p.active.1.1 up (by omega) (by omega))
  have positive : 0 ≤ s.gravity.units := by rw [same];exact p.active.1.1
  have speed : CoastLine.Speed s.gravity := by
    rw [same];exact ⟨p.active.1.1,Int.lt_trans p.active.1.2 (by decide)⟩
  let q := gravity w s d
  have down : 0 < rows s.body q.body := by
    have min := (CoastLine.physical speed one aligned legal plain fly).down
    have := cell_range s.body;have := cell_range q.body
    change (↑(d.val+1:Nat):Int)*1000000 ≤ CoastLine.displacement s.body q.body at min
    unfold CoastLine.displacement at min;omega
  have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
    (CoastMotion.natural_target valid single on' legal
      (.inr (Int.le_trans one (RowBudget.least aligned legal plain positive)))).1
  obtain ⟨i,cast,cap,target⟩ := ray on' legal live down room
  change (i:Int) = rows s.body q.body at cast
  rw [target] at hit
  obtain ⟨odd,full,member⟩ := SwingEntry.odd_gate vertex outside label (.inl all)
    p.active.1.1 up aligned legal plain fits cap hit
  have active : DeclinePrice.Enabled s.gravity := by rw [same];exact p.active
  have span := LeakageStep.span (w:=w) active aligned legal plain full
  have exit : rows s.body (gravity w s d).body = 1 := by
    rcases ports _ _ member with first|narrow
    · change rows s.body q.body = 1;omega
    · exact (LeakageStep.short_ray span fly narrow fits (by change rows s.body q.body%2 = 1;omega)).2
  have beat := LeakageStep.gate_duration span fly exit
  have actual : i = 1 := by change rows s.body q.body = 1 at exit;omega
  rw [actual] at member hit
  have isPort := port member hit
  have slot : 2*(d.val+1) ≤ Timed.clearance w 41 s.body.pose → p.slot (d.val+1) s.body.pose.row :=
    fun _ => by rw [beat];exact p.port _ isPort
  exact (h.full time same within aligned legal plain full on' valid fits kind fly slot).2 isPort exit

-- At the same time and phase, the lower mark can enter from one
-- absolute row but not another. Even the same launch can lose its
-- tie at a different binary endpoint subtraction.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let g := {OrbitEntry.opening with now:=0,gravity:=frac 3499955 1000000}
    let h := {g with gravity:=frac 3499885 1000000}
    let loss := LeakageStep.loss
    loss 7 4 1 (Leakage.step g 0 1) = 5 ∧ loss 8 4 1 (Leakage.step g 0 1) = 4 ∧
      loss 7 4 1 (Leakage.step g 3 1) = 4 ∧
      loss 7 11 1 (Leakage.step h 0 1) = 12 ∧ loss 8 11 1 (Leakage.step h 0 1) = 11 ∧
      loss 7 11 1 (Leakage.step h 3 1) = 11 := by
  dsimp only;decide

-- L at y=34, with a three-row ray. From cell one slot zero pays
-- exactly one and nudges, but slot two enters row one. The last two
-- launches keep the same high phase on opposite sides of a rise;
-- the three-row door must not be excluded beyond the stable window.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem one_cell :
    let w : World := ⟨[2^31],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let g := frac 3499985 1000000
    let s : State := ⟨⟨Pose.make .l 0 34,frac 3000001 1000000,coord 28,.plain,15,63,31,0⟩,
      360000,g,false,true,0,false,false⟩
    let q := {s with now:=360010}
    let h := {s with now:=360045,gravity:=frac 349999 100000,body:={s.body with y:=frac 3999999 1000000}}
    let z := {h with now:=360050,gravity:=(gravity w h 0).gravity}
    DeclinePrice.Enabled g ∧ DeclinePrice.lower g 1 = 1 ∧ DeclinePrice.upper g 1 = 2 ∧
      Timed.clearance w 41 s.body.pose = 3 ∧ s.body.pose.row = 4 ∧ cell s.body = 1 ∧
      LeakageStep.loss 4 1 1 (Leakage.step s 0 1) = 1 ∧ LeakageStep.loss 4 1 1 (Leakage.step s 2 1) = 2 ∧
      rows s.body (gravity w s 0).body = 2 ∧ cell (gravity w s 0).body = 1 ∧
      rows q.body (gravity w q 0).body = 1 ∧ cell (gravity w q 0).body = 999999 ∧
      DeclinePrice.upper h.gravity 1 = 1 ∧ rows h.body (gravity w h 0).body = 2 ∧
      rows z.body (gravity w z 0).body = 3 := by
  dsimp only [DeclinePrice.Enabled,DeclinePrice.Gravity];decide

end FirstLock.LeakagePath
