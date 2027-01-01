import CoastMotion
import RowBudget

/- A certificate for the no-hit prefix of Slice::coast_entry. Carry
   it across the original keys and legal clock cuts, not a replay in
   which every virtual row crossing has become a separate wait. -/
namespace FirstLock.CoastEntry
open Scalar Dominance Agenda Aperture CoastMotion CoastWave CoastLine
open OrbitEntry (minimum rows Aligned)
open BoundaryFlight.Stride (Grid cell cell_range lead first_cost)

variable {w : World} {root s q : State} {last t n : Nat} {k : Bool} {d : Fin 10}
  {wanted : Spatial.Signature → Prop} {layout : Layout w root wanted} {p : Wave layout last}

structure Start (w : World) (root : State) (last : Nat) : Prop where
  valid : Reach.Valid w root.body
  live : root.done = false
  held : root.held
  sdf : w.handling.sdf = 41
  safe : root.safe.val = 0
  cap : root.body.resets.val = 15
  immune : 30 < root.body.total.val
  charged : 30 < root.body.turns.val
  aligned : root.now.val%5 = 0
  initial : 0 ≤ root.gravity.units ∧ root.gravity < frac 7 2
  whole : 1 ≤ minimum root.gravity root.body.turns.val
  peak : ∀ t, t < last → CoastWave.rate root t < 4

-- Raw height is repriced at its eventual successful first probe. In
-- particular, taps can change the absolute row of a half-cell tie.
private def Tracked (p : Wave layout last) (s : State) (t : Nat) :=
  (t = 0 ∧ Raw root.body.y root.body.pose.row s.body.y s.body.pose.row ∧
    Outside p t s.target ⟨OrbitEntry.lower root.body,s.body.turns.val⟩) ∨
  (Grid s.body ∧ (band root t).tracks (cell s.body) ∧
    Outside p t s.target ⟨cell s.body,s.body.turns.val⟩)

private theorem Tracked.outside (h : Tracked p s t) : ¬layout.gate s.target :=
  h.elim (fun a => a.2.2.1) (fun a => a.2.2.1)

private theorem Tracked.price (h : Tracked p s t) (start : Start w root last)
    (single : lead s.body ≤ cell s.body) :
    (band root t).tracks (cell s.body) ∧ Outside p t s.target ⟨cell s.body,s.body.turns.val⟩ := by
  rcases h with ⟨rfl,raw,priced⟩|grid
  · obtain ⟨le,track⟩ := CoastLine.first start.valid raw single
    exact ⟨track,priced.weaken ⟨le,Nat.le_refl _⟩⟩
  · exact grid.2

private theorem Tracked.tap (h : Tracked p s t) (start : Start w root last)
    (v : Reach.Valid w s.body) (vertex : layout.vertex s.target) (useful : layout.productive q.target)
    (move : Move w s q 0 k) (turns : s.body.turns.val ≤ q.body.turns.val)
    (edge : s.target = q.target ∨ Tap w s.target q.target)
    (phase : Transfer root.body s.body q.body) : Tracked p q t := by
  have next (x : Int) (old : Outside p t s.target ⟨x,s.body.turns.val⟩) :
      Outside p t q.target ⟨x,q.body.turns.val⟩ := by
    refine (old.press vertex useful edge).weaken ⟨Int.le_refl _,?_⟩
    change (if q.body.pose.rot = s.body.pose.rot then s.body.turns.val
      else min 63 (s.body.turns.val+1)) ≤ q.body.turns.val
    split
    · exact turns
    · rename_i changed
      have spin := ((RowBudget.change start.sdf v move).resolve_left (fun e => changed e.1)).1
      exact Nat.le_of_eq spin.symm
  rcases h with ⟨rfl,raw,old⟩|⟨g,track,old⟩
  · rcases phase.1 raw with kept|⟨grid,same,align⟩
    · exact Or.inl ⟨rfl,kept,next _ old⟩
    · obtain ⟨le,track⟩ := CoastLine.first start.valid raw align
      right;rw [same];exact ⟨grid,track,(next _ old).weaken ⟨le,Nat.le_refl _⟩⟩
  · obtain ⟨grid,same⟩ := phase.2 g
    right;rw [same];exact ⟨grid,track,next _ old⟩

-- A successful lock has a productive predecessor, whether or not the
-- final fall retains its old low. Hard drop and gravity differ on Spin.
private theorem terminal (vertex : layout.vertex s.target) (valid : Reach.Valid w s.body)
    (held : s.held) (live : s.done = false) (probes : Probes w s.body)
    (launch : ∀ d, legalCut s d → TurnTravel.Active w s.body ∨ 1 ≤ distance w s d)
    (a : Action) (done : ((motion w).step s a).done)
    (paid : wanted ((motion w).step s a).target.key) :
    layout.gate s.target ∧ layout.productive s.target := by
  rcases CoastMotion.finish held live a done with drop|⟨d,rfl,cut⟩
  · rw [drop,hard_target valid probes.1] at paid
    exact layout.drop _ vertex paid
  change wanted (gravity w s d).target.key at paid
  rw [(natural_target valid probes.1 live cut (launch d cut)).2 done] at paid
  exact Layout.natural vertex paid

private theorem tap_edge (vertex : layout.vertex s.target)
    (edge : s.target = q.target ∨ Tap w s.target q.target) :
    layout.vertex q.target ∧ (layout.productive q.target → layout.productive s.target) := by
  rcases edge with same|moved
  · rw [←same];exact ⟨vertex,id⟩
  have step := layout.tap _ _ vertex moved
  exact ⟨step.1,step.2.2⟩

-- A new record can erase both counters and make a later fall shorter
-- than one row. The record-setting probe has already normalized the
-- height, so future actions still project into the same geometric
-- graph. This invariant makes no further phase or speed assumptions.
private structure Away (layout : Layout w root wanted) (s : State) : Prop where
  active : TurnTravel.Active w s.body
  live : s.done = false
  held : s.held
  vertex : layout.vertex s.target
  dead : ¬layout.productive s.target

private theorem Away.next (h : Away layout s) (a : Action)
    (live : ((motion w).step s a).done = false) : Away layout ((motion w).step s a) := by
  let q := (motion w).step s a
  have v := Reach.restored h.active.1 (Dominance.Window.cell h.active.good).2.1
  suffices layout.vertex q.target ∧ (layout.productive q.target → layout.productive s.target) from
    ⟨(TurnTravel.path w s [a] h.active).1,live,(Reach.step v a).held h.held,
      this.1,fun goal => h.dead (this.2 goal)⟩
  by_cases wait : ∃ d, a = .wait d
  · obtain ⟨d,rfl⟩ := wait
    cases legal : legalCut s d
    · have idle : q = s := by simp [q,motion,Motion.step,gravity,legal]
      rw [idle];exact ⟨h.vertex,id⟩
    · obtain ⟨i,space,pose,_⟩ := fall_ray h.active h.live legal live
      rw [show q.target = _ from pose]
      exact ⟨layout.ray _ i h.vertex space,fun goal => Layout.prefix h.vertex space goal (Nat.zero_le _)⟩
  obtain ⟨k,move⟩ := classify a h.held h.live live (fun d eq => False.elim (wait ⟨d,eq⟩))
  have tap : Move w s q 0 k := by
    cases a with
    | press | release => exact move
    | wait d => exact False.elim (wait ⟨d,rfl⟩)
  exact tap_edge (s:=s) (q:=q) h.vertex
    (CoastMotion.tap (root:=root.body) v (active_probes h.active) (TurnMask.Good.kick h.active.good) tap).1

-- This applies to arbitrary suffixes, including further records,
-- kicks and infinite soft drop, and not just to one-beat continuations.
theorem no_return (active : TurnTravel.Active w s.body) (live : s.done = false) (held : s.held)
    (vertex : layout.vertex s.target) (outside : ¬layout.productive s.target) (keys : List Action) :
    let q := play w s keys
    (q.done = false ∧ layout.vertex q.target ∧ ¬layout.productive q.target) ∨
      (q.done ∧ ¬wanted q.target.key) := by
  have h : Away layout s := ⟨active,live,held,vertex,outside⟩
  clear active live held vertex outside
  induction keys generalizing s with
  | nil => exact Or.inl ⟨h.live,h.vertex,h.dead⟩
  | cons a l ih =>
    let q := (motion w).step s a
    cases on' : q.done with
    | false => exact ih (h.next a on')
    | true =>
      have end' : play w s (a::l) = q := stopped w q l on'
      dsimp only;rw [end']
      have v := Reach.restored h.active.1 (Dominance.Window.cell h.active.good).2.1
      exact Or.inr ⟨on',fun paid => h.dead (terminal h.vertex v h.held h.live (active_probes h.active)
        (fun _ _ => Or.inl h.active) a on' paid).2⟩

private structure At (p : Wave layout last) (s : State) (t : Nat) : Prop where
  valid : Reach.Valid w s.body
  live : s.done = false
  held : s.held
  vertex : layout.vertex s.target
  low : s.body.low = root.body.low
  cap : s.body.resets.val = 15
  immune : 30 < s.body.total.val
  turns : root.body.turns.val ≤ s.body.turns.val
  aligned : s.now.val%5 = 0
  clock : here s = here root+t
  rate : s.gravity = CoastWave.rate root t
  up : root.gravity ≤ s.gravity
  phase : layout.productive s.target → Tracked p s t
  normalized : 0 < t → Grid s.body

private theorem source (start : Start w root last) : At p root 0 := by
  refine ⟨start.valid,start.live,start.held,layout.source.1,rfl,start.cap,start.immune,
    Nat.le_refl _,start.aligned,rfl,?_,Int.le_refl _,
    fun useful => Or.inl ⟨rfl,.start,layout.source.2,p.source useful⟩,fun early => False.elim (by omega)⟩
  unfold CoastWave.rate OrbitSchedule.rateAt
  rw [show (here root+0)/10-max (here root/10) 7200 = 0 by omega];rfl

private theorem At.pos (h : At p s t) (start : Start w root last) : 0 ≤ s.gravity.units :=
  Int.le_trans start.initial.1 h.up

private theorem At.minimum (h : At p s t) (start : Start w root last) :
    1 ≤ minimum s.gravity s.body.turns.val :=
  Int.le_trans start.whole (RowBudget.probe_mono start.initial.1 h.up h.turns (by omega))

private theorem At.one (h : At p s t) (start : Start w root last) (legal : legalCut s d) :
    1 ≤ distance w s d := by
  cases soft : s.soft with
  | false => exact Int.le_trans (h.minimum start) (RowBudget.least h.aligned legal soft (h.pos start))
  | true =>
    exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
      (OrbitEntry.infinite_floor start.sdf soft h.aligned legal)

private theorem At.sample (h : At p s t) (start : Start w root last) (legal : legalCut s d) :
    Aperture.Sample w s d := by
  intro plain small
  have bound := OrbitEntry.travel_error (w:=w) h.aligned legal plain
    ⟨h.pos start,Int.le_trans (Int.le_of_lt small) (by decide)⟩
  refine ⟨h.one start legal,?_⟩
  simp only [BoundaryFlight.Stride.Accurate,Int.ofNat_succ] at bound ⊢;omega

-- The pose is bounded before testing pressure. A new record would
-- have to occur at the endpoint of this monotone descent, never on
-- an earlier row followed by an unobserved lift.
private theorem At.advance (h : At p s t) (start : Start w root last)
    (live : q.done = false) (trace : Reach.Trace w s q)
    (report : Report w 2000000 s q n k) (aligned : q.now.val%5 = 0) (time : here q = here root+(t+n))
    (rate : q.gravity = CoastWave.rate root (t+n))
    (record : q.body.low ≠ s.body.low → layout.vertex q.target ∧ Grid q.body)
    (progress : s.body.turns.val ≤ q.body.turns.val → q.body.resets.val = 15 →
      layout.vertex q.target ∧ (layout.productive q.target → Tracked p q (t+n)) ∧
        (0 < t+n → Grid q.body)) : At p q (t+n) ∨ Away layout q := by
  have held := trace.held h.held
  rcases report.change with kept|⟨lower,low,_⟩
  case inr =>
    have different : q.body.low ≠ s.body.low := fun eq => by rw [eq] at lower;omega
    obtain ⟨vertex,grid⟩ := record different
    right;refine ⟨TurnTravel.regular_active trace.valid.free (interior_regular _ grid.inside),
      live,held,vertex,fun useful => ?_⟩
    have above : signed root.body.low ≤ signed q.body.pose.y := layout.high _ vertex useful
    rw [low,h.low] at lower;omega
  have cap : q.body.resets.val = 15 := by
    have fuel := trace.cost
    change min 40 (q.body.low.val-126)*16+(15-q.body.resets.val)+(if q.held then 0 else 41*16) ≤
      min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16) at fuel
    rw [held,h.held,kept.1,h.cap] at fuel;omega
  have high : root.gravity.units ≤ 400*(scale:Int) :=
    Int.le_trans (Int.le_of_lt start.initial.2) (by decide)
  have up : root.gravity ≤ q.gravity := by
    have old : root.gravity.units ≤ s.gravity.units := h.up
    have := report.base;change root.gravity.units ≤ q.gravity.units;omega
  obtain ⟨vertex,phase,normal⟩ := progress kept.2 cap
  exact Or.inl ⟨trace.valid,live,held,vertex,kept.1.trans h.low,cap,Nat.lt_of_lt_of_le h.immune report.total,
    Nat.le_trans h.turns kept.2,aligned,time,rate,up,phase,normal⟩

private theorem At.first (h : At p s t) (start : Start w root last) (begin : t = 0) :
    root.now = s.now ∧ root.gravity = s.gravity := by
  subst t
  have now := h.clock
  have a := h.aligned
  have b := start.aligned
  exact ⟨Fin.ext (by unfold here at now;omega),(source (p:=p) start).rate.trans h.rate.symm⟩

-- Before pricing an uncut fall, recover the launch's productive
-- predecessor and first normalized cell. No assumption about a later
-- phase or about the availability of intermediate input cuts is used.
private theorem At.flight (h : At p s t) (start : Start w root last)
    (single : Aligned w s.body) (legal : legalCut s d) (limit : t+(d.val+1) ≤ last)
    (turns : s.body.turns.val ≤ q.body.turns.val)
    (plain : s.soft = false) (fly : OrbitEntry.Flight w s.body q.body (distance w s d))
    (actual : q = gravity w s d)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : q.body.pose.piece = s.body.pose.piece)
    (room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int))
    (ray : 0 < rows s.body q.body →
      q.target = TurnTravel.row s.target (rows s.body q.body).toNat ∧ layout.vertex q.target) :
    layout.vertex q.target ∧ (layout.productive q.target → Tracked p q (t+(d.val+1))) ∧
      (0 < t+(d.val+1) → Grid q.body) := by
  have speed : Speed s.gravity := ⟨h.pos start,by rw [h.rate];exact start.peak _ (by omega)⟩
  have bound : Bounds s.gravity s.body.turns.val (d.val+1) (displacement s.body q.body) :=
    physical speed (h.minimum start) h.aligned legal plain fly
  have down : 0 < rows s.body q.body := by
    have paid := bound.down
    have := cell_range s.body;have := cell_range q.body
    unfold displacement at paid;omega
  obtain ⟨place,vertex⟩ := ray down
  refine ⟨vertex,fun useful => ?_,fun _ => fly.1⟩
  have dest : layout.productive (TurnTravel.row s.target (rows s.body q.body).toNat) := by
    rw [←place];exact useful
  have cast := Int.toNat_of_nonneg (Int.le_of_lt down)
  have prior : layout.productive s.target :=
    Layout.prefix h.vertex (by change _ ≤ Timed.clearance w 41 s.body.pose;omega) dest (Nat.zero_le _)
  have air : grounded w.board s.body.pose = false := by
    cases g : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos g] at room;omega
  obtain ⟨c,hit,fall⟩ := single air
  have paid := first_cost h.valid hit
  unfold rows at fall
  obtain ⟨track,quoted⟩ := (h.phase prior).price start (by omega)
  have frame : (here root+t)%10+(d.val+1) ≤ 10 := by
    rw [←h.clock]
    have le := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
    unfold endTick at le;unfold here;omega
  have opening : natural s.gravity+boost s.body.turns.val+
      CoastOpening.bonus root t s.target ⟨cell s.body,s.body.turns.val⟩ ≤
      point s.body q.body (d.val+1) 1-cell s.body := by
    subst q
    exact CoastOpening.opening_price h.valid single h.live h.aligned plain speed legal (h.one start legal)
      fits fly kind (h.first start) bound
  rw [h.rate] at bound opening speed
  obtain ⟨after,observed⟩ := quoted.uncut track (by omega) limit frame bound (by omega)
    opening speed room h.vertex dest
  rw [←place] at after
  exact Or.inr ⟨fly.1,observed,after.weaken ⟨Int.le_refl _,turns⟩⟩

private theorem At.wait (h : At p s t) (start : Start w root last)
    (single : Aligned w s.body) (legal : legalCut s d) (live : (gravity w s d).done = false)
    (limit : t+(d.val+1) ≤ last) : At p (gravity w s d) (t+(d.val+1)) ∨ Away layout (gravity w s d) := by
  let q := gravity w s d
  have step := Reach.step (s:=s) h.valid (.wait d)
  have base : Base s 2000000 := by have := h.pos start;simp only [Base,scale,Nat.reducePow];omega
  have data := report start.sdf h.valid (h.pos start) (.fall d h.live legal h.aligned live (h.sample start legal)) base
  have one := h.one start legal
  have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
    (natural_target h.valid single h.live legal (.inr one)).1
  have ray (down : 0 < rows s.body q.body) :
      q.target = TurnTravel.row s.target (rows s.body q.body).toNat ∧ layout.vertex q.target := by
    have exact := Int.toNat_of_nonneg (Int.le_of_lt down)
    have place := fall_location h.live legal live exact.symm (by omega)
    refine ⟨place,?_⟩
    rw [show q.target = _ from place]
    exact layout.ray _ _ h.vertex (by change _ ≤ Timed.clearance w 41 s.body.pose;omega)
  have time : here q = here root+(t+(d.val+1)) := by
    have now := h.clock
    simp only [q,here,gravity_clock _ _ _ h.live legal,endTick] at now ⊢;omega
  have rate : q.gravity = CoastWave.rate root (t+(d.val+1)) := by
    have now := h.clock
    have before : s.gravity = OrbitSchedule.rateAt root (here s) := by rw [now];exact h.rate
    have actual : q.gravity = OrbitSchedule.rateAt root (here q) :=
      OrbitSchedule.advance_rate h.live legal (by omega) before
    rw [actual,time];rfl
  have aligned : q.now.val%5 = 0 := by
    dsimp only [q];rw [gravity_clock _ _ _ h.live legal];unfold endTick;omega
  apply h.advance start live step data aligned time rate
  · intro fresh
    obtain ⟨_,idle|⟨_,down,grid,_⟩⟩ := BoundaryFlight.Stride.carry_wait h.valid start.sdf h.live legal
      live h.aligned (fun _ _ => one)
    · exact False.elim (fresh (by rw [idle]))
    · change signed q.body.pose.y < signed s.body.pose.y at down
      exact ⟨(ray (by unfold rows;omega)).2,grid⟩
  intro turns cap
  obtain ⟨fits,fly⟩ := (OrbitEntry.aligned_probe h.valid single h.live legal one live).resolve_right
    (fun over => by have := over.2.2;omega)
  have plain : s.soft = false := by
    cases soft : s.soft
    · rfl
    · have large := OrbitEntry.infinite_floor start.sdf soft h.aligned legal
      have small : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target h.vertex
      simp only [scale,Nat.reducePow] at fits large;omega
  have same := h.held.trans (step.held h.held).symm
  have kind := step.kind
  rw [if_pos same] at kind
  exact h.flight (q:=q) start single legal limit turns plain fly rfl fits kind room ray

private theorem tap_gravity (move : Move w s q 0 k) : q.gravity = s.gravity := by
  cases move with
  | flags _ _ eq _ => exact eq
  | side => unfold shift;dsimp only;split <;> rfl
  | twist => rfl

private theorem At.tap (h : At p s t) (start : Start w root last) (probes : Probes w s.body)
    (a : Action) (now : ∀ d, a ≠ .wait d) (live : ((motion w).step s a).done = false) :
    At p ((motion w).step s a) t ∨ Away layout ((motion w).step s a) := by
  let q := (motion w).step s a
  obtain ⟨k,move⟩ := classify a h.held h.live live (fun d eq => False.elim (now d eq))
  have stamp : q.now = s.now := by
    cases a with
    | press => exact press_clock ..
    | release key => cases key <;> simp [q,motion,Motion.step,h.live]
    | wait d => exact False.elim (now d rfl)
  have tap : Move w s q 0 k := by
    cases a with
    | press | release => exact move
    | wait d => exact False.elim (now d rfl)
  have same := tap_gravity tap
  have disabled : s.body.lowerKick = false := by simp [Body.lowerKick,show ¬s.body.total.val ≤ 30 by have := h.immune;omega]
  obtain ⟨edge,phase,fresh⟩ := CoastMotion.tap (root:=root.body) h.valid probes disabled tap
  have transfer := phase h.immune
  obtain ⟨vertex,back⟩ := tap_edge (s:=s) (q:=q) h.vertex edge
  have base : Base s 2000000 := by have := h.pos start;simp only [Base,scale,Nat.reducePow];omega
  have data := report start.sdf h.valid (h.pos start) tap base
  have align : q.now.val%5 = 0 := by rw [stamp];exact h.aligned
  have clock : here q = here root+t := by rw [here,stamp];exact h.clock
  exact h.advance (q:=q) start live (Reach.step h.valid a) data align clock (same.trans h.rate)
    (fun record => ⟨vertex,fresh record⟩) (fun turns _ => ⟨vertex,
      fun useful => (h.phase (back useful)).tap start h.valid h.vertex useful tap turns edge transfer,
      fun positive => (transfer.2 (h.normalized positive)).1⟩)

-- The only clock transitions here are the actual input cuts. Invalid
-- waits do not advance the engine. A finished tape has a fixed suffix.
private theorem run (h : At p s t) (start : Start w root last) (l : List Action)
    (checked : Checked w s l) (limit : here (play w s l) ≤ here root+last) :
    let q := play w s l
    (∃ u, At p q u) ∨
    (q.done = false ∧ layout.vertex q.target ∧ ¬layout.productive q.target) ∨
    (q.done ∧ ¬wanted q.target.key) := by
  induction l generalizing s t with
  | nil => exact Or.inl ⟨t,h⟩
  | cons a l ih =>
    let q := (motion w).step s a
    change here (play w q l) ≤ _ at limit
    obtain ⟨probes,tail⟩ := checked h.live
    cases live : q.done with
    | true =>
      have end' : play w s (a::l) = q := stopped w q l live
      dsimp only;rw [end']
      refine Or.inr (Or.inr ⟨live,fun paid => ?_⟩)
      obtain ⟨inside,useful⟩ := terminal (layout:=layout) h.vertex h.valid h.held h.live probes
        (fun _ legal => Or.inr (h.one start legal)) a live paid
      exact (h.phase useful).outside inside
    | false =>
      have dead (lost : Away layout q) :=
        no_return lost.active lost.live lost.held lost.vertex lost.dead l
      by_cases wait : ∃ d, a = .wait d
      · obtain ⟨d,rfl⟩ := wait
        cases legal : legalCut s d with
        | false =>
          have idle : q = s := by simp [q,motion,Motion.step,gravity,legal]
          have skip : ∀ e, Action.wait d = .wait e → ¬legalCut s e := by
            intro e eq;cases eq;rw [legal];decide
          exact ih (s:=q) (t:=t) (by rwa [idle]) (tail skip) limit
        | true =>
          have end' := Nat.le_trans (Agenda.lower w q l) limit
          have cost : t+(d.val+1) ≤ last := by
            change here (gravity w s d) ≤ _ at end'
            have clock := h.clock
            simp only [here,gravity_clock _ _ _ h.live legal,endTick] at clock end';omega
          rcases h.wait start probes.1 legal live cost with after|lost
          · have grid := after.normalized (by omega)
            have active := TurnTravel.regular_active after.valid.free (interior_regular _ grid.inside)
            exact ih after (CoastMotion.checked active l) limit
          · exact Or.inr (dead lost)
      · rcases h.tap start probes a (fun d eq => wait ⟨d,eq⟩) live with after|lost
        · exact ih after (tail (fun d eq => False.elim (wait ⟨d,eq⟩))) limit
        · exact Or.inr (dead lost)

-- Only productive arrivals have a price. A discarded side branch
-- cannot rejoin them, even through a sequence of taps at this stamp.
theorem reached (start : Start w root last) (wave : Wave layout last)
    (l : List Action) (checked : Checked w root l) (dest : play w root l = s)
    (live : s.done = false) (useful : layout.productive s.target)
    (elapsed : here s = here root+t) (time : 0 < t ∧ t < last) :
    (band root t).floor ≤ cell s.body ∧
    ∃ a, wave.marks t s.target a ∧ a.phase ≤ cell s.body ∧ a.turns ≤ s.body.turns.val := by
  have result := run (p:=wave) (source start) start l checked (by rw [dest];omega)
  rw [dest] at result
  obtain ⟨u,h⟩ := result.resolve_right (fun dead => by
    rcases dead with ⟨_,_,outside⟩|⟨done,_⟩
    · exact outside useful
    · rw [live] at done;cases done)
  have eq := h.clock
  have same : u = t := by omega
  subst u
  obtain ⟨_,track,covered⟩ := (h.phase useful).resolve_left (fun old => by have := old.1;omega)
  exact ⟨track.floor_le (by have := cell_range s.body;omega),covered.2 time.2⟩

-- No need to identify the gate set exactly to exclude all target
-- locks. An overestimate may contain dead ends that cannot pay off.
theorem no_goal (start : Start w root last) (wave : Wave layout last)
    (l : List Action) (checked : Checked w root l)
    (limit : here (play w root l) ≤ here root+last) :
    let q := play w root l
    (q.done = false ∧ layout.vertex q.target ∧ ¬(layout.gate q.target ∧ layout.productive q.target)) ∨
    (q.done ∧ ¬wanted q.target.key) := by
  rcases run (p:=wave) (source start) start l checked limit with ⟨_,h⟩|⟨live,v,dead⟩|locked
  · exact Or.inl ⟨h.live,h.vertex,fun x => (h.phase x.2).outside x.1⟩
  · exact Or.inl ⟨live,v,fun x => dead x.2⟩
  · exact Or.inr locked

-- The actual zero-wait reverse closure contains no such dead ends.
theorem no_hit (start : Start w root last) (wave : Wave layout last)
    (closed : ∀ z, layout.vertex z → layout.gate z → layout.productive z)
    (l : List Action) (checked : Checked w root l)
    (limit : here (play w root l) ≤ here root+last) :
    let q := play w root l
    (q.done = false ∧ ¬layout.gate q.target) ∨ (q.done ∧ ¬wanted q.target.key) := by
  rcases no_goal start wave l checked limit with ⟨live,v,miss⟩|locked
  · exact Or.inl ⟨live,fun gate => miss ⟨gate,closed _ v gate⟩⟩
  · exact Or.inr locked

theorem lower_bound (start : Start w root last) (wave : Wave layout last)
    (l : List Action) (checked : Checked w root l)
    (lock : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here root+last+1 ≤ here (play w root l) := by
  apply Nat.le_of_not_gt;intro early
  rcases no_goal start wave l checked (by omega) with ⟨live,_⟩|⟨_,miss⟩
  · simp [State.done,lock] at live
  · exact miss paid

-- A graph hit by itself is not an upper bound. play_flight replays
-- input events and settles a same-time suffix. Count that actual tape:
-- only its wait actions have any time budget.
def beats : List Action → Nat
  | [] => 0
  | .wait d::l => d.val+1+beats l
  | _::l => beats l

private theorem elapsed (w : World) (s : State) (l : List Action) :
    here (play w s l) ≤ here s+beats l := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    refine Nat.le_trans (ih ((motion w).step s a)) ?_
    cases a with
    | press key => simp only [here,motion,Motion.step,press_clock,beats];exact Nat.le_refl _
    | release key =>
      cases key <;> simp only [here,motion,Motion.step,beats] <;>
        first | exact Nat.le_refl _ | split <;> exact Nat.le_refl _
    | wait d =>
      change here (gravity w s d)+beats l ≤ here s+beats (.wait d::l)
      by_cases ok : s.done = false ∧ legalCut s d
      · simp only [here,gravity_clock _ _ _ ok.1 ok.2,endTick,beats];omega
      · have idle : gravity w s d = s := by
          cases on' : s.done <;> cases legal : legalCut s d <;>
            simp [gravity,on',legal] at ok ⊢
        rw [idle,beats];omega

-- Charge only the replayed witness, not a virtual hit. One local
-- probe map suffices for all competing tapes, including raw snapshots.
theorem verified (start : Start w root last) (probes : ProbeMap w root) (wave : Wave layout last)
    (l : List Action) (cost : beats l ≤ last+1)
    (lock : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here (play w root l) = here root+last+1 ∧
    ∀ other, (play w root other).locked → wanted (play w root other).target.key →
      here (play w root l) ≤ here (play w root other) := by
  have earliest := lower_bound start wave l (probes.checked l) lock paid
  have time := elapsed w root l
  exact ⟨by omega,fun other live key => by
    have := lower_bound start wave other (probes.checked other) live key
    omega⟩

-- 2.5G plus 25 charge steps is exactly 1.5 rows per beat.
-- Interpolating the two-beat wait reaches phase zero after two rows.
-- Actually cutting there would nudge the piece to cell one and leave
-- a different final phase. The lower graph must allow the zero.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let w : World := ⟨[1048576,0,0,0,0,0,0,0,0,0],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let s : State := ⟨⟨Pose.make .i 3 19,frac 35 2,coord (-1),.plain,15,55,31,0⟩,
      0,frac 5 2,false,true,0,false,false⟩
    let long := gravity w s 1
    let first := gravity w s 0
    let split := gravity w first 0
    let next := (Label.mk (OrbitEntry.lower s.body) 55).fall s.gravity (opening s.body) 2
    long.done = false ∧ split.done = false ∧ rows s.body long.body = 3 ∧
      point s.body long.body 2 1 = 2000000 ∧ next.phase = 0 ∧
      cell first.body = 1 ∧ cell long.body = 500000 ∧ cell split.body = 500001 := by
  dsimp only;decide

end FirstLock.CoastEntry
