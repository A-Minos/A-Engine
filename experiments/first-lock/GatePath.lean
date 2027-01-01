import GateRoom

/- Live, held input tapes. Rebuild the account at each chamber entry;
   the final one is the only one that survives to a terminal attempt. -/
namespace FirstLock.GatePath
open Scalar Dominance Aperture CoastMotion CoastWave GateStep
open GateRoom (At Geometry)
open TurnTravel (row Active)
open Agenda (here play)
open OrbitEntry (rows Aligned)
open BoundaryFlight.Stride (Grid)

variable {w : World} {root s q : State} {t n i : Nat} {kick : Bool} {d : Fin 10}
  {wanted : Spatial.Signature → Prop} {layout : Layout w root wanted}
  {win : GateRoom.Window w root} {g : Geometry layout win}

private def Account (g : Geometry layout win) (t : Nat) (q : State) :=
  layout.productive q.target → ¬layout.gate q.target ∧ g.mark q.target ≤ q.body.turns.val ∧
    (g.chamber q.target → Grid q.body ∧ (t ≤ win.stop → Credit root win.stop t g.floor q.body))

-- A new record always normalizes the cell. The reverse productive
-- closure then excludes a return, even via an arbitrary later kick.
private def Gone (layout : Layout w root wanted) (q : State) :=
  Active w q.body ∧ q.held ∧ layout.vertex q.target ∧ ¬layout.productive q.target

private theorem advance (h : At g s t) (live : q.done = false) (trace : Reach.Trace w s q)
    (move : Move w s q n kick) (align : q.now.val%5 = 0) (time : here q = here root+(t+n))
    (rate : q.gravity = CoastWave.rate root (t+n)) (vertex : layout.vertex q.target)
    (record : q.body.low ≠ s.body.low → Grid q.body)
    (next : s.body.turns.val ≤ q.body.turns.val → Account g (t+n) q) :
    At g q (t+n) ∨ Gone layout q := by
  have report := h.report move
  have held := trace.held h.held
  rcases report.change with kept|⟨lower,low,_⟩
  case inr =>
    have grid := record (fun same => by rw [same] at lower;omega)
    right;refine ⟨TurnTravel.regular_active trace.valid.free (interior_regular _ grid.inside),held,vertex,?_⟩
    intro paid
    have above : signed root.body.low ≤ signed q.body.pose.y := layout.high _ vertex paid
    rw [low,h.low] at lower;omega
  have up : root.gravity ≤ q.gravity := by
    have top : root.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt win.initial.2) (by decide)
    have old : root.gravity.units ≤ s.gravity.units := h.up
    have := report.base;change root.gravity.units ≤ q.gravity.units;omega
  exact Or.inl ⟨trace.valid,live,held,vertex,kept.1.trans h.low,Nat.lt_of_lt_of_le h.immune report.total,
    Nat.le_trans h.turns kept.2,align,time,rate,up,next kept.2⟩

private theorem tap_gravity (move : Move w s q 0 kick) : q.gravity = s.gravity := by
  cases move with
  | flags _ _ eq _ => exact eq
  | side => unfold shift;dsimp only;split <;> rfl
  | twist => rfl

private theorem press_step (h : At g s t) (probes : Probes w s.body)
    (a : Action) (now : ∀ d, a ≠ .wait d) (live : ((motion w).step s a).done = false) :
    At g ((motion w).step s a) t ∨ Gone layout ((motion w).step s a) := by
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
  have disabled : s.body.lowerKick = false := by
    simp [Body.lowerKick,show ¬s.body.total.val ≤ 30 by have := h.immune;omega]
  obtain ⟨edge,phase,fresh⟩ := CoastMotion.tap (root:=root.body) h.valid probes disabled tap
  have vertex : layout.vertex q.target := by
    rcases edge with same|step
    · rw [←same];exact h.vertex
    · exact (layout.tap _ _ h.vertex step).1
  have align : q.now.val%5 = 0 := by rw [stamp];exact h.aligned
  have time : here q = here root+t := by rw [here,stamp];exact h.clock
  refine advance h live (Reach.step h.valid a) tap align time ((tap_gravity tap).trans h.rate) vertex fresh ?_
  intro turns kept
  have prev : layout.productive s.target := by
    rcases edge with same|step
    · rw [same];exact kept
    · exact (layout.tap _ _ h.vertex step).2.2 kept
  obtain ⟨outside,mark,room⟩ := h.openPath prev
  have next : ¬layout.gate q.target ∧ g.mark q.target ≤ q.body.turns.val ∧
      (g.chamber q.target → g.chamber s.target) := by
    rcases edge with same|step
    · rw [←same];exact ⟨outside,Nat.le_trans mark turns,id⟩
    obtain ⟨back,label⟩ := g.side _ _ h.vertex outside step kept
    refine ⟨fun hit => outside ((layout.tap _ _ h.vertex step).2.1 hit),Nat.le_trans label ?_,back⟩
    change (if q.body.pose.rot = s.body.pose.rot then g.mark s.target else min 63 (g.mark s.target+1)) ≤ _
    split
    · exact Nat.le_trans mark turns
    · rename_i changed
      have spin := ((RowBudget.change win.sdf h.valid tap).resolve_left (fun eq => changed eq.1)).1
      omega
  refine ⟨next.1,next.2.1,fun inside => ?_⟩
  have before := next.2.2 inside
  obtain ⟨old,paid⟩ := room before
  obtain ⟨grid,same⟩ := (phase h.immune).2 old
  have space := GateHeight.tap win.sdf h.valid tap turns (g.lower _ h.vertex before) (g.lower _ vertex inside)
  exact ⟨grid,fun early => (paid early).slide (s:=s) (q:=q) same space 0⟩

private theorem door (on' : s.done = false) (legal : legalCut s d) (live : (gravity w s d).done = false)
    (drop : rows s.body (gravity w s d).body = 1) (space : 1 < Timed.clearance w 41 s.target.pose) :
    Door w s (gravity w s d) (d.val+1) := by
  refine ⟨⟨Nat.succ_pos _,drop,?_⟩,space⟩
  have next := OrbitFrame.remainder (w:=w) s.target 1 0 41 (Nat.le_refl _) space
  have place := fall_location (n:=1) on' legal live drop (by decide)
  rw [←place] at next
  change 0 < Timed.clearance w 41 (gravity w s d).body.pose at next
  cases floor : grounded w.board (gravity w s d).body.pose
  · rfl
  · rw [Timed.clearance,if_pos floor] at next;omega

-- Even a landing on support is a vertex on the ray. If a stalled
-- wait leaves the body unchanged, it changes no graph label.
private theorem wait_step (h : At g s t) (single : Aligned w s.body) (legal : legalCut s d)
    (live : (gravity w s d).done = false) (limit : t+(d.val+1) ≤ win.deadline) :
    At g (gravity w s d) (t+(d.val+1)) ∨ Gone layout (gravity w s d) := by
  let q := gravity w s d
  have step := Reach.step (s:=s) h.valid (.wait d)
  have move : Move w s q (d.val+1) false := .fall d h.live legal h.aligned live (h.sample legal)
  have time : here q = here root+(t+(d.val+1)) := by
    have now := h.clock
    simp only [q,here,gravity_clock _ _ _ h.live legal,endTick] at now ⊢;omega
  have rate : q.gravity = CoastWave.rate root (t+(d.val+1)) := by
    have now := h.clock
    have before : s.gravity = OrbitSchedule.rateAt root (here s) := by rw [now];exact h.rate
    have actual : q.gravity = OrbitSchedule.rateAt root (here q) :=
      OrbitSchedule.advance_rate h.live legal (by omega) before
    rw [actual,time];rfl
  have align : q.now.val%5 = 0 := by
    dsimp only [q];rw [gravity_clock _ _ _ h.live legal];unfold endTick;omega
  let i := (rows s.body q.body).toNat
  have one := h.one legal
  have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
    (natural_target h.valid single h.live legal (.inr one)).1
  have ray : q.target = row s.target i ∧ (i:Int) = rows s.body q.body ∧
      (q.body.low ≠ s.body.low → Grid q.body) := by
    obtain ⟨_,idle|⟨_,down,grid,_⟩⟩ := BoundaryFlight.Stride.carry_wait h.valid win.sdf h.live legal live
      h.aligned (fun _ _ => one)
    · have held : q.held = s.held := (step.held h.held).trans h.held.symm
      change q.body = _ at idle
      simp only [State.target,i,rows,idle,held,Int.sub_self,Int.toNat_zero,row,ne_eq,not_true_eq_false,
        false_implies,Int.ofNat_zero,and_self]
    · change signed q.body.pose.y < signed s.body.pose.y at down
      have pos : 0 < rows s.body q.body := Int.sub_pos_of_lt down
      have cast : (i:Int) = rows s.body q.body := Int.toNat_of_nonneg (Int.le_of_lt pos)
      exact ⟨fall_location h.live legal live cast.symm (by omega),cast,fun _ => grid⟩
  have enough : i ≤ Timed.clearance w 41 s.target.pose := by
    change i ≤ Timed.clearance w 41 s.body.pose;have := ray.2.1;omega
  have vertex : layout.vertex q.target := by rw [ray.1];exact layout.ray _ _ h.vertex enough
  refine advance (q:=q) h live step move align time rate vertex ray.2.2 ?_
  intro turns useful
  have kept : layout.productive (row s.target i) := by rw [←ray.1];exact useful
  have before : layout.productive s.target := Layout.prefix h.vertex enough kept (Nat.zero_le _)
  obtain ⟨outside,mark,roomAt⟩ := h.openPath before
  have gate (mouth : i = 1 ∧ 1 < Timed.clearance w 41 s.target.pose) : Door w s q (d.val+1) :=
    door h.live legal live (by change rows s.body q.body = 1;have := ray.2.1;omega) mouth.2
  have label : g.mark q.target ≤ q.body.turns.val := by
    rw [ray.1];exact Nat.le_trans (g.down _ _ h.vertex enough kept) (Nat.le_trans mark turns)
  refine ⟨fun hit => ?_,label,fun inside => ?_⟩
  · rw [ray.1] at hit
    obtain ⟨a,b,src,hot⟩ := g.exit _ _ h.vertex outside enough hit
    exact h.finish single move (gate ⟨a,b⟩) before src hot limit
  · have above := g.lower _ vertex inside
    by_cases stayed : g.chamber s.target
    · obtain ⟨grid,paid⟩ := roomAt stayed
      exact h.inside single legal live grid paid turns above
    · rw [ray.1] at inside
      obtain ⟨a,b,paid,ok⟩ := g.into _ _ h.vertex outside stayed enough inside
      exact h.enter single move (gate ⟨a,b⟩) before above paid ok turns

-- An unspent reset may allow waiting on a support without moving.
-- The raw probe table can ignore the changing timer and clock. This
-- local property avoids assuming that the restored height is regular.
def Stalls (probes : ProbeMap w root) :=
  ∀ s d, probes.seen s → s.done = false → legalCut s d →
    (gravity w s d).done = false →
    (gravity w s d).body = {s.body with locking:=s.body.locking+duration s d} →
    probes.seen (gravity w s d)

private def CheckedAt (probes : ProbeMap w root) (s : State) := probes.seen s ∨ Active w s.body

private theorem probes_at {probes : ProbeMap w root} (h : CheckedAt probes s) (on' : s.done = false) :
    Probes w s.body := h.elim (fun seen => probes.probes _ seen on') active_probes

private theorem wait_checked {probes : ProbeMap w root} (stalls : Stalls probes) (h : At g s t)
    (check : CheckedAt probes s) (legal : legalCut s d) (live : (gravity w s d).done = false) :
    CheckedAt probes (gravity w s d) := by
  rcases check with seen|active
  · obtain ⟨_,idle|⟨_,_,grid,_⟩⟩ := BoundaryFlight.Stride.carry_wait h.valid win.sdf h.live legal live
      h.aligned (fun _ _ => h.one legal)
    · exact Or.inl (stalls _ _ seen h.live legal live idle)
    · exact Or.inr (TurnTravel.regular_active (Reach.step h.valid (.wait d)).valid.free
        (interior_regular _ grid.inside))
  · exact Or.inr (TurnTravel.path w s [.wait d] active).1

private theorem run {probes : ProbeMap w root} (stalls : Stalls probes) (h : At g s t)
    (check : CheckedAt probes s) (l : List Action)
    (limit : here (play w s l) ≤ here root+win.deadline) : SwingEntry.Miss layout (play w s l) := by
  induction l generalizing s t with
  | nil => exact Or.inl ⟨h.live,h.vertex,fun key => (h.openPath key.2).1 key.1⟩
  | cons a l ih =>
    let q := (motion w).step s a
    have tests := probes_at check h.live
    change here (play w q l) ≤ _ at limit
    cases live : q.done with
    | true =>
      have stop : play w s (a::l) = q := stopped w q l live
      rw [stop];refine Or.inr ⟨live,fun paid => ?_⟩
      have exit : layout.gate s.target ∧ layout.productive s.target := by
        rcases CoastMotion.finish h.held h.live a live with drop|⟨d,rfl,cut⟩
        · change wanted ((motion w).step s a).target.key at paid
          rw [drop,hard_target h.valid tests.1] at paid;exact layout.drop _ h.vertex paid
        · change wanted (gravity w s d).target.key at paid
          rw [(natural_target h.valid tests.1 h.live cut (.inr (h.one cut))).2 live] at paid
          exact Layout.natural h.vertex paid
      exact (h.openPath exit.2).1 exit.1
    | false =>
      have lost (out : Gone layout q) : SwingEntry.Miss layout (play w q l) := by
        obtain ⟨active,held,vertex,dead⟩ := out
        rcases CoastEntry.no_return active live held vertex dead l with ⟨on',v,no⟩|done
        · exact Or.inl ⟨on',v,fun key => no key.2⟩
        · exact Or.inr done
      by_cases wait : ∃ d, a = .wait d
      · obtain ⟨d,rfl⟩ := wait
        cases legal : legalCut s d with
        | false =>
          have idle : q = s := by simp [q,motion,Motion.step,gravity,legal]
          exact ih (s:=q) (t:=t) (by rw [idle];exact h) (by rw [idle];exact check) limit
        | true =>
          have end' := Nat.le_trans (Agenda.lower w q l) limit
          have cost : t+(d.val+1) ≤ win.deadline := by
            change here (gravity w s d) ≤ _ at end'
            have clock := h.clock
            simp only [here,gravity_clock _ _ _ h.live legal,endTick] at clock end';omega
          rcases wait_step h tests.1 legal live cost with after|out
          · exact ih after (wait_checked stalls h check legal live) limit
          · exact lost out
      · have tap : ∀ d, a ≠ .wait d := fun d eq => wait ⟨d,eq⟩
        rcases press_step h tests a tap live with after|out
        · apply ih after _ limit
          rcases check with seen|active
          · exact (probes.tap s a seen h.live tap).resolve_left (Bool.eq_false_iff.mp live)
          · exact Or.inr (TurnTravel.path w s [a] active).1
        · exact lost out

-- This statement applies to the original tape, including releases,
-- invalid cuts, arbitrary room exits and later re-entries. Every tap
-- predecessor of the chamber is already inside it; arrivals by a slam
-- therefore cannot silently replace a fresh one-row entrance.
theorem no_goal (g : Geometry layout win) (probes : ProbeMap w root) (stalls : Stalls probes)
    (valid : Reach.Valid w root.body) (on' : root.done = false) (held : root.held)
    (immune : 30 < root.body.total.val) (aligned : root.now.val%5 = 0)
    (l : List Action) (limit : here (play w root l) ≤ here root+win.deadline) :
    SwingEntry.Miss layout (play w root l) := by
  have same := (GateLedger.launch aligned).2.symm
  have initial : At g root 0 :=
    ⟨valid,on',held,layout.source.1,rfl,immune,Nat.le_refl _,aligned,rfl,same,Int.le_refl _,
      fun _ => ⟨layout.source.2,g.source,fun inside => False.elim (g.outside inside)⟩⟩
  exact run stalls initial (.inl probes.source) l limit

theorem lower_bound (g : Geometry layout win) (probes : ProbeMap w root) (stalls : Stalls probes)
    (valid : Reach.Valid w root.body) (on' : root.done = false) (held : root.held)
    (immune : 30 < root.body.total.val) (aligned : root.now.val%5 = 0)
    (l : List Action) (locked : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here root+win.deadline+1 ≤ here (play w root l) := by
  apply Nat.le_of_not_gt;intro early
  rcases no_goal g probes stalls valid on' held immune aligned l (by omega) with ⟨live,_⟩|⟨_,miss⟩
  · simp [State.done,locked] at live
  · exact miss paid

theorem regular (g : Geometry layout win) (active : Active w root.body) (on' : root.done = false)
    (held : root.held) (immune : 30 < root.body.total.val) (aligned : root.now.val%5 = 0)
    (l : List Action) (locked : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here root+win.deadline+1 ≤ here (play w root l) := by
  have valid := Reach.restored active.1 (Window.cell active.good).2.1
  have stalls : Stalls (ProbeMap.regular active) :=
    fun s d seen _ _ _ _ => (TurnTravel.path w s [.wait d] seen).1
  exact lower_bound g (ProbeMap.regular active) stalls valid on' held immune aligned l locked paid

-- A 21-beat deadline, starting in slot nine. The second rise closes
-- the full-charge gate at beat eleven. The chamber can then afford
-- nineteen discounted rows at charge 62, not twenty.
private def sample : State :=
  let s := CoastWave.seam 34
  {s with body:={s.body with turns:=62}}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let s := sample
    let a := GateLedger.block 0 (rate s 0) 1
    let b := GateLedger.block a (rate s 1) 10
    GateLedger.Ledger s 11 b ∧ OrbitEntry.minimum (rate s 10) 63 < GateLoss.skip ∧
      GateLoss.skip ≤ OrbitEntry.minimum (rate s 11) 63 ∧
      GateLoss.skip ≤ OrbitEntry.minimum (rate s 20) 63 ∧
      57 < b ∧ b < 58 ∧ GateHeight.test b 0 19 62 ∧ ¬GateHeight.test b 0 20 62 := by
  dsimp only
  have first : GateLedger.Ledger sample 1 (GateLedger.block 0 (rate sample 0) 1) :=
    (GateLedger.Ledger.frame (root:=sample) (deadline:=21) (n:=1) .start
      (by decide) (by decide) (by decide) rfl (by decide)).1
  refine ⟨(GateLedger.Ledger.frame (deadline:=21) (n:=10) first
    (by decide) (by decide) (by decide) rfl (by decide)).1,?_⟩
  unfold GateHeight.test;decide

end FirstLock.GatePath
