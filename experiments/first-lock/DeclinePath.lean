import DeclineBound
import GateLedger

/- Price the first live entrance, not a return plan. The graph sees
   complete rays: every feasible destination may be an odd number of
   rows away. No one-row restriction or preferred entry pose is used. -/
namespace FirstLock.DeclinePath
open Scalar Dominance Aperture CoastMotion CoastWave
open DeclinePrice (Enabled)
open DeclineBound (Credit crossing)
open OrbitEntry (minimum rows Aligned)
open BoundaryFlight.Stride (cell lead Grid first_cost cell_range)
open TurnTravel (row)
open Agenda (here)

variable {w : World} {root s q : State} {a : Int} {d : Fin 10} {t n i : Nat} {k : Bool}
  {wanted : Spatial.Signature → Prop} {layout : Layout w root wanted} {scan : SwingEntry.Scan layout}

structure Start (scan : SwingEntry.Scan layout) (a : Int) : Prop where
  sdf : w.handling.sdf = 41
  active : Enabled root.gravity
  whole : 1 ≤ minimum root.gravity root.body.turns.val
  immune : 30 < root.body.total.val
  aligned : root.now.val%5 = 0
  positive : 1 ≤ a
  label : scan.minimumCharge root.target ≤ root.body.turns.val
  saturated : scan.trace.full
  stable : crossing root.gravity a ≤ (RowBudget.stable root:Int)

-- A local obligation at a possible raw launch. It covers the first
-- whole step of an instant lateral slam as well as a timed wait. A
-- singleton wide trial suffices; the refined opening_cells scan may
-- instead check the translated absolute launch rows individually.
def Unique (root : State) (a : Int) (b : Body) :=
  Raw root.body.y root.body.pose.row b.y b.pose.row → lead b ≤ cell b → cell b = a

theorem unique (valid : Reach.Valid w root.body) (one : OrbitEntry.lower root.body = a)
    (two : OrbitEntry.upper root.body = a) (b : Body) : Unique root a b := by
  intro path aligned
  have low := trial_le valid path
  have high := cell_le_trial valid path
  have := cell_range b
  unfold OrbitEntry.lower at one;unfold OrbitEntry.upper at two;omega

-- This is a route along productive vertices before the first entry.
-- The spare test excludes a live overrun into a terminal support. It
-- is needed even when the raw distance would not fit on that ray and
-- hence was never listed as a candidate in the odd-exit scan.
def Check (layout : Layout w root wanted) (a : Int) : Aperture.Check := fun s q n _ =>
  layout.vertex s.target ∧ layout.vertex q.target ∧ layout.productive q.target ∧
    Probes w s.body ∧ Unique root a s.body ∧ (n = 0 → q.now = s.now) ∧
    (s.body.resets.val < 15 → 0 < Timed.clearance w 41 s.target.pose → ¬layout.gate (bottom w s.target))

private def Phase (root : State) (a : Int) (s : State) (t : Nat) :=
  Raw root.body.y root.body.pose.row s.body.y s.body.pose.row ∨
    Grid s.body ∧ Credit root.gravity a t (cell s.body)

private theorem price (h : Phase root a s t) (start : Start scan a)
    (launch : Unique root a s.body) (align : lead s.body ≤ cell s.body) :
    Credit root.gravity a t (cell s.body) := by
  rcases h with raw|grid
  · rw [launch raw align]
    have h := (DeclineBound.start root.gravity a).idle start.active start.positive t
    rw [Nat.zero_add] at h;exact h
  · exact grid.2

private structure At (scan : SwingEntry.Scan layout) (a : Int) (s : State) (t : Nat) : Prop where
  low : s.body.low = root.body.low
  immune : 30 < s.body.total.val
  turns : root.body.turns.val ≤ s.body.turns.val
  label : scan.minimumCharge s.target ≤ s.body.turns.val
  outside : ¬layout.gate s.target
  clock : here s = here root+t
  rate : s.gravity = root.gravity
  phase : Phase root a s t

private theorem At.one (h : At scan a s t) (start : Start scan a) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) : 1 ≤ distance w s d := by
  have pos : 0 ≤ s.gravity.units := by rw [h.rate];exact start.active.1.1
  cases soft : s.soft with
  | false =>
    have up : root.gravity ≤ s.gravity := by rw [h.rate];exact Int.le_refl _
    have minimum := RowBudget.probe_mono start.active.1.1 up h.turns (by omega)
    exact Int.le_trans (Int.le_trans start.whole minimum) (RowBudget.least aligned legal soft pos)
  | true =>
    exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
      (OrbitEntry.infinite_floor start.sdf soft aligned legal)

private theorem At.tap (h : At scan a s t) (start : Start scan a) (v : Reach.Valid w s.body)
    (move : Move w s q 0 k) (edge : Check layout a s q 0 k)
    (kept : s.body.turns.val ≤ q.body.turns.val) :
    scan.minimumCharge q.target ≤ q.body.turns.val ∧ ¬layout.gate q.target ∧ Phase root a q t := by
  obtain ⟨vertex,_,useful,probes,launch,_,_⟩ := edge
  have off : s.body.lowerKick = false := by
    simp [Body.lowerKick,show ¬s.body.total.val ≤ 30 by have := h.immune;omega]
  obtain ⟨step,motion,_⟩ := CoastMotion.tap (root:=root.body) v probes off move
  have phase : Phase root a q t := by
    rcases h.phase with raw|⟨grid,credit⟩
    · rcases (motion h.immune).1 raw with shifted|⟨next,same,align⟩
      · exact Or.inl shifted
      · right;rw [same];exact ⟨next,price h.phase start launch align⟩
    · obtain ⟨next,same⟩ := (motion h.immune).2 grid
      exact Or.inr ⟨next,by rw [same];exact credit⟩
  rcases step with same|step
  · rw [←same];exact ⟨Nat.le_trans h.label kept,h.outside,phase⟩
  refine ⟨Nat.le_trans (scan.tap _ _ vertex useful step) ?_,
    fun hit => h.outside ((layout.tap _ _ vertex step).2.1 hit),phase⟩
  change (if q.body.pose.rot = s.body.pose.rot then scan.minimumCharge s.target
    else min 63 (scan.minimumCharge s.target+1)) ≤ _
  split
  · exact Nat.le_trans h.label kept
  · rename_i changed
    have spin := ((RowBudget.change start.sdf v move).resolve_left (fun eq => changed eq.1)).1
    have := h.label;omega

-- A live blocked cut which moved at all lands on the bottom of its
-- ray, even if almost the whole distance fit and the excess was tiny.
private theorem support (v : Reach.Valid w s.body) (sdf : w.handling.sdf = 41) (pos : 0 ≤ s.gravity.units)
    (on' : s.done = false) (legal : legalCut s d) (align : s.now.val%5 = 0)
    (live : (gravity w s d).done = false) (sample : Sample w s d)
    (down : 0 < i) (place : (gravity w s d).target = row s.target i)
    (whereAt : rows s.body (gravity w s d).body = (i:Int)) (fits : i ≤ Timed.clearance w 41 s.target.pose)
    (over : (Timed.clearance w 41 s.body.pose:Int)*scale < (distance w s d).units) :
    i = Timed.clearance w 41 s.target.pose := by
  apply Nat.le_antisymm fits;apply Nat.le_of_not_gt;intro more
  have room := OrbitFrame.remainder (w:=w) s.target i 0 41 (Nat.le_refl _) more
  rw [←place] at room
  change 0 < Timed.clearance w 41 (gravity w s d).body.pose at room
  change i < Timed.clearance w 41 s.body.pose at more
  have base : Base s 2000000 := by simp only [Base,scale,Nat.reducePow];omega
  have data := report sdf v pos (.fall d on' legal align live sample) base
  cases data.motion with
  | slide _ _ stopped =>
    rcases stopped with time|same|ground
    · omega
    · rw [rows,same] at whereAt;omega
    · rw [Timed.clearance,if_pos ground] at room;omega
  | twist _ _ _ _ _ _ time => omega
  | fall e eq _ _ _ _ _ _ fly _ =>
    have same : e = d := by omega
    subst e
    obtain ⟨_,_,bound,_,le,rem⟩ := fly
    have := cell_range s.body
    unfold rows at whereAt
    dsimp only at rem
    simp only [BoundaryFlight.Stride.quantize,scale,Nat.reducePow] at over bound;omega

private theorem At.wait (h : At scan a s t) (start : Start scan a) (v : Reach.Valid w s.body)
    (on' : s.done = false) (legal : legalCut s d) (aligned : s.now.val%5 = 0)
    (live : (gravity w s d).done = false) (sample : Sample w s d)
    (edge : Check layout a s (gravity w s d) (d.val+1) false)
    (saved : (gravity w s d).body.low = s.body.low) (kept : s.body.turns.val ≤ (gravity w s d).body.turns.val)
    (early : (↑(t+(d.val+1):Nat):Int) < crossing root.gravity a) :
    let q := gravity w s d
    scan.minimumCharge q.target ≤ q.body.turns.val ∧ ¬layout.gate q.target ∧
      Phase root a q (t+(d.val+1)) := by
  let q := gravity w s d
  obtain ⟨vertex,_,useful,probes,launch,_,spare⟩ := edge
  have one := h.one start aligned legal
  have update := BoundaryFlight.Stride.carry_wait v start.sdf on' legal live aligned (fun _ _ => one)
  rcases update.2 with idle|⟨course,down,grid,_⟩
  · have same : q.target = s.target := by simp only [q,State.target,idle,Approach.gravity_held]
    change scan.minimumCharge q.target ≤ _ ∧ ¬layout.gate q.target ∧ _
    rw [same];refine ⟨Nat.le_trans h.label kept,h.outside,?_⟩
    unfold Phase;rw [idle]
    rcases h.phase with raw|⟨norm,credit⟩
    · exact Or.inl raw
    · exact Or.inr ⟨norm.copy rfl rfl,credit.idle start.active start.positive _⟩
  let i := (rows s.body q.body).toNat
  change signed q.body.pose.y < signed s.body.pose.y at down
  have pos : 0 < rows s.body q.body := Int.sub_pos_of_lt down
  have cast : (i:Int) = rows s.body q.body := Int.toNat_of_nonneg (Int.le_of_lt pos)
  have motion : q.target = row s.target i := fall_location on' legal live cast.symm (by omega)
  have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
    (natural_target v probes.1 on' legal (.inr one)).1
  have fit : i ≤ Timed.clearance w 41 s.target.pose := by change _ ≤ Timed.clearance w 41 s.body.pose;omega
  have prior : layout.productive (row s.target i) := by rw [←motion];exact useful
  have mark : scan.minimumCharge q.target ≤ q.body.turns.val := by
    rw [motion];exact Nat.le_trans (scan.ray _ _ vertex fit prior) (Nat.le_trans h.label kept)
  have air : grounded w.board s.body.pose = false := by
    cases floor : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos floor] at room;omega
  obtain ⟨c,hit,single⟩ := probes.1 air
  have cost := first_cost v hit
  unfold rows at single
  have before := price h.phase start launch (by omega)
  have enabled : Enabled s.gravity := by rw [h.rate];exact start.active
  change scan.minimumCharge q.target ≤ _ ∧ ¬layout.gate q.target ∧ _
  refine ⟨mark,?_⟩
  rcases OrbitEntry.aligned_probe v probes.1 on' legal one live with ⟨fits,fly⟩|⟨over,same,left⟩
  · have plain : s.soft = false := by
      cases soft : s.soft
      · rfl
      · have large := OrbitEntry.infinite_floor start.sdf soft aligned legal
        have small : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target vertex
        simp only [scale,Nat.reducePow] at fits large;omega
    rw [←h.rate] at early before
    obtain ⟨after,even⟩ := before.flight enabled start.positive aligned legal plain fly
    rw [h.rate] at after
    refine ⟨fun gate => ?_,Or.inr ⟨grid,after⟩⟩
    rw [motion] at gate
    have label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val := by
      have := h.label;have := h.turns;omega
    have up : root.gravity ≤ s.gravity := by rw [h.rate];exact Int.le_refl _
    obtain ⟨odd,full,_⟩ := SwingEntry.odd_gate vertex h.outside label (.inl start.saturated)
      start.active.1.1 up aligned legal plain fits fit gate
    have crossed : rows s.body q.body = (d.val+1:Int)*2 := even early full
    omega
  · refine ⟨fun gate => ?_,Or.inr ⟨grid,by rw [same];exact before.idle start.active start.positive _⟩⟩
    have end' := support v start.sdf enabled.1.1 on' legal aligned live sample (by omega) motion cast.symm fit over
    have unspent : s.body.resets.val < 15 := by
      rcases course.counters with fresh|⟨_,_,_,resets⟩
      · have lower := fresh.1
        rw [←fresh.2.1,saved] at lower;omega
      · rw [←resets];exact left
    rw [motion,end'] at gate
    exact spare unspent (by omega) gate

-- The wait ending at the first gravity rise is still priced at the
-- old rate. All earlier *destinations* also see unchanged gravity.
theorem stable (start : Start scan a) (early : (t:Int) < crossing root.gravity a) :
    rate root t = root.gravity := by
  obtain ⟨duration,first⟩ := GateLedger.launch start.aligned
  have cap := start.stable
  have same := GateLedger.same_rate (root:=root) (t:=0) (n:=t+1)
    (by unfold GateLedger.remaining at duration;omega) (Nat.lt_succ_self t)
  rw [Nat.zero_add] at same;exact same.trans first

private theorem clock (h : At scan a s t) (start : Start scan a)
    (move : Move w s q n k) (stamp : n = 0 → q.now = s.now)
    (early : (↑(t+n:Nat):Int) < crossing root.gravity a) :
    here q = here root+(t+n) ∧ q.gravity = root.gravity := by
  by_cases zero : n = 0
  · have same : q.gravity = s.gravity := by
      subst n
      cases move with
      | flags _ _ eq _ => exact eq
      | side => unfold shift;dsimp only;split <;> rfl
      | twist => rfl
    rw [zero,Nat.add_zero];exact ⟨by rw [here,stamp zero];exact h.clock,same.trans h.rate⟩
  cases move with
  | fall d on' legal _ _ _ =>
    have time : here (gravity w s d) = here root+(t+(d.val+1)) := by
      have now := h.clock
      simp only [here,gravity_clock _ _ _ on' legal,endTick] at now ⊢;omega
    have old : s.gravity = OrbitSchedule.rateAt root (here s) := by
      rw [h.clock];exact h.rate.trans (stable start (t:=t) (by omega)).symm
    have next := OrbitSchedule.advance_rate (w:=w) on' legal (by have := h.clock;omega) old
    dsimp only at next
    rw [time] at next
    exact ⟨time,next.trans (stable start early)⟩
  | _ => exact False.elim (zero rfl)

private theorem history (start : Start scan a) (path : Route w (Check layout a) root s t)
    (early : (t:Int) < crossing root.gravity a) : At scan a s t := by
  induction path with
  | start => exact ⟨rfl,start.immune,Nat.le_refl _,start.label,layout.source.2,rfl,rfl,.inl .start⟩
  | @step s q t n k _ v pos move edge ih =>
    have before := ih (by omega)
    have stamp := edge.2.2.2.2.2.1
    obtain ⟨time,same⟩ := clock before start move stamp early
    have base : Base s 2000000 := by simp only [Base,scale,Nat.reducePow];omega
    have data := report start.sdf v pos move base
    have high : signed root.body.low ≤ signed q.body.pose.y := layout.high _ edge.2.1 edge.2.2.1
    have kept := data.change.resolve_right (fun fresh => by
      have lower := fresh.1;rw [fresh.2.1,before.low] at lower;omega)
    suffices scan.minimumCharge q.target ≤ q.body.turns.val ∧ ¬layout.gate q.target ∧ Phase root a q (t+n) from
      ⟨kept.1.trans before.low,Nat.lt_of_lt_of_le before.immune data.total,Nat.le_trans before.turns kept.2,
        this.1,this.2.1,time,same,this.2.2⟩
    by_cases tap : n = 0
    · subst n;exact before.tap start v move edge kept.2
    cases move with
    | fall d on' legal aligned live sample =>
      exact before.wait start v on' legal aligned live sample edge kept.1 kept.2 early
    | _ => exact False.elim (tap rfl)

-- Applies to every productive route to a live gate, not just one-row
-- witness ports. The price certificate does not require a bounce plan.
theorem lower_bound (start : Start scan a) (path : Route w (Check layout a) root s t)
    (hit : layout.gate s.target) : crossing root.gravity a ≤ (t:Int) :=
  Int.not_lt.mp (fun early => (history start path early).outside hit)

theorem excludes (start : Start scan a) (path : Route w (Check layout a) root s t)
    (deadline : Nat) (within : t ≤ deadline) (short : (deadline:Int) < crossing root.gravity a) :
    ¬layout.gate s.target := fun hit => Int.not_le.mpr short
      (Int.le_trans (lower_bound start path hit) (Int.ofNat_le.mpr within))

end FirstLock.DeclinePath
