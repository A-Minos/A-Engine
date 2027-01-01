import CoastWave

/- Raw launch heights and the terminal boundary for coast_entry. A
   successful first probe need only agree with the ray; it need not
   come from the stronger regular interval. In particular, a shift
   can normalize the height before the first timed flight. -/
namespace FirstLock.CoastMotion
open Scalar Dominance CoastWave Aperture
open TurnTravel (Active row clear_step)
open OrbitEntry (rows Aligned aligned)
open BoundaryFlight.Stride (cell lead Grid first_cost turn_grid slam_course)

variable {w : World} {s q : State} {root b c : Body} {x : Scalar} {d : Fin 10}

def lateral (b : Body) (dx : Int) := {b.moved with pose:=b.pose.move dx 0,spin:=Spin.plain}

-- Both the original pose and the pre-slam horizontal pose are real
-- probes in the raw tap table. A blocked shift needs no such check.
def Probes (w : World) (b : Body) :=
  Aligned w b ∧ ∀ dx, dx = -1 ∨ dx = 1 → blocked w.board (b.pose.move dx 0) = false →
    Aligned w (lateral b dx)

theorem active_probes (active : Active w b) : Probes w b := by
  refine ⟨aligned active,fun dx _ free => aligned ⟨free,?_⟩⟩
  simp only [lateral,Body.moved,row_side];exact active.2

private theorem first (v : Reach.Valid w b) (test : Aligned w b)
    (air : grounded w.board b.pose = false) :
    ∃ c, fallStep w b 1 = some c ∧ c.pose = b.pose.move 0 (-1) ∧ c.spin = b.spin ∧
      c.pose.y ≠ b.pose.y ∧ Active w c ∧
      Timed.clearance w 41 b.pose = Timed.clearance w 41 c.pose+1 ∧ lead b ≤ cell b := by
  obtain ⟨c,hit,diff⟩ := test air
  obtain ⟨active,_,_,room⟩ := BoundaryFlight.full v hit
  obtain ⟨_,height,inside,_,kind⟩ := Reach.normalized v.band (by decide) (by decide) hit
  have step := first_cost v hit
  unfold rows at diff
  have eq : (advanceY b.y 1).ceil = b.pose.row+1 := by
    rw [←height,inside.cell.2.1];simp only [Pose.row,kind];omega
  let y := advanceY b.y 1
  let check := if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1
  have form : b.recordFall (b.pose.project y) y = c := by
    by_cases stop : blocked w.board (b.pose.project y) || blocked w.board (b.pose.project check)
    · have no : fallMotion w b.pose b.y 1 = none := if_pos stop
      rw [fallStep,no] at hit;cases hit
    · have ok : fallMotion w b.pose b.y 1 = some (b.pose.project y,y) := if_neg stop
      rw [fallStep,ok] at hit;exact Option.some.inj hit
  have place : c.pose = b.pose.move 0 (-1) ∧ c.spin = b.spin := by
    rw [←form,BoundaryFlight.one (p:=b.pose) eq];unfold Body.recordFall;split <;> exact ⟨rfl,rfl⟩
  exact ⟨c,hit,place.1,place.2,fun same => by rw [same] at diff;omega,active,by omega,by omega⟩

-- Hard drop preserves the incoming Spin, even from a restored
-- airborne target. The same lemma prices a shift with instant SDF.
private theorem slam_target (held : Bool) (fuel : Nat) (v : Reach.Valid w b)
    (test : Aligned w b) (room : Timed.clearance w 41 b.pose ≤ fuel) :
    let c := slam w fuel b
    Target.mk c.pose c.spin held = hard w ⟨b.pose,b.spin,held⟩ := by
  induction fuel generalizing b with
  | zero =>
    have empty : Timed.clearance w 41 b.pose = 0 := by omega
    simp only [slam,hard,bottom,empty,row]
  | succ n ih =>
    rw [slam]
    cases floor : grounded w.board b.pose with
    | true =>
      have empty : Timed.clearance w 41 b.pose = 0 := by rw [Timed.clearance,if_pos floor]
      simp only [Impact.supported_edge v.band floor,hard,bottom,empty,row]
    | false =>
      obtain ⟨c,hit,whereAt,spin,_,active,span,_⟩ := first v test floor
      have next := Reach.restored active.1 (Window.cell active.good).2.1
      rw [hit];dsimp only
      rw [ih next (aligned active) (by omega)]
      simp only [hard,bottom,span,spin,row]
      cases Timed.clearance w 41 c.pose <;> simp only [row,TurnTravel.below,whereAt]

theorem hard_target (v : Reach.Valid w s.body) (test : Aligned w s.body) :
    (lock w s).target = hard w s.target :=
  slam_target s.held 41 v test (Nat.le_of_lt (TurnTravel.room _ v.free))

-- On the raw prefix a whole step is mandatory. After a record the
-- speed can fall below one again, but the height is then regular.
-- A free fractional step exhausts the remaining distance.
private def Landing (w : World) (s q : State) :=
  rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) ∧
    (q.done → q.target = bottom w s.target)

private theorem descend_ray (v : Reach.Valid w s.body) (test : Aligned w s.body)
    (on' : s.done = false) (dt : Scalar) (force : Bool) (fuel : Nat)
    (start : Active w s.body ∨ 1 ≤ x) :
    Landing w s (descend w dt force fuel x s) := by
  induction fuel generalizing s x with
  | zero => simp [Landing,descend,rows,on'];omega
  | succ n ih =>
    by_cases stop : x ≤ 0
    · simp [Landing,descend,stop,rows,on'];omega
    rw [descend,if_neg stop];dsimp only
    cases floor : grounded w.board s.body.pose with
    | true =>
      have miss : fallStep w s.body (if x < 1 then x else 1) = none := by
        split
        · rename_i short
          exact supported w s.body (start.resolve_right (Int.not_le.mpr short)).good floor _
        · exact Impact.supported_edge v.band floor
      let b := {s.body with locking:=s.body.locking+dt}
      have stuck : slam w 41 b = b := by
        have h : fallStep w b 1 = none := Impact.supported_edge v.band floor
        rw [slam,h]
      have empty : Timed.clearance w 41 s.body.pose = 0 := by rw [Timed.clearance,if_pos floor]
      rw [miss];dsimp only;split
      · change Landing w s (lock w {s with body:=b})
        simp [Landing,lock,State.target,stuck,bottom,empty,row,b,rows]
      · simp [Landing,State.target,bottom,empty,row,rows]
    | false =>
      by_cases short : x < 1
      · have active := start.resolve_right (Int.not_le.mpr short)
        obtain ⟨c,hit,_,_,place⟩ := clear_step active floor x (Int.lt_of_not_ge stop) (Int.le_of_lt short)
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units;rw [Int.sub_self];decide
        let t := {s with body:=Timed.erased s.body c}
        have finish : descend w dt force n (x-x) t = t := by
          cases n <;> simp only [descend,if_pos empty]
        rw [if_pos short,hit]
        change Landing w s (descend w dt force n (x-x) t)
        rw [finish]
        have loc : t.body.pose = c.pose := by dsimp only [t,Timed.erased];split <;> rfl
        refine ⟨?_,fun h => False.elim (by change s.done = true at h;rw [on'] at h;cases h)⟩
        rw [rows,loc,Timed.clearance,if_neg (by simp [floor])]
        rcases place with ⟨_,same⟩|⟨down,_⟩
        · rw [same];omega
        · have row := (row_below _ (clear_y _ _ v.free).1).1
          rw [down];simp only [Pose.row,Pose.move,Pose.make] at row ⊢;omega
      obtain ⟨c,hit,whereAt,_,diff,active,span,_⟩ := first v test floor
      let t := {s with body:=Timed.erased s.body c}
      have after : Active w t.body := by dsimp only [t,Timed.erased];split <;> exact active
      have next := Reach.restored after.1 (Window.cell after.good).2.1
      have moved : t.target = TurnTravel.below s.target := by
        rw [whereAt] at diff
        simp only [t,Timed.erased,State.target,TurnTravel.below,(beq_eq_false_iff_ne ..).mpr diff,
          Bool.false_eq_true,if_false,whereAt]
      have loc : t.body.pose = c.pose := by dsimp only [t,Timed.erased];split <;> rfl
      rw [if_neg short,hit]
      have tail := ih (s:=t) (x:=x-1) next (aligned after) on' (.inl after)
      change Landing w s (descend w dt force n (x-1) t)
      refine ⟨?_,fun done => ?_⟩
      · have fit := tail.1
        have down := (row_below _ (clear_y _ _ v.free).1).1
        rw [rows,loc] at fit
        rw [rows,span]
        have moved : signed c.pose.y = signed s.body.pose.y-1 := by
          rw [whereAt];simp only [Pose.row,Pose.move,Pose.make] at down ⊢;omega
        omega
      · rw [tail.2 done,bottom,bottom,show s.target.pose = s.body.pose by rfl,span,row]
        change row t.target (Timed.clearance w 41 t.body.pose) = _
        rw [loc,moved]

theorem natural_target (v : Reach.Valid w s.body) (test : Aligned w s.body)
    (on' : s.done = false) (legal : legalCut s d)
    (first : Active w s.body ∨ 1 ≤ distance w s d) :
    let q := gravity w s d
    rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) ∧
      (q.done → q.target = bottom w s.target) := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let force := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  have probe : Active w s.body ∨ 1 ≤ fallDistance w s (duration s d) force := by
    cases force
    · exact first
    · exact .inr (OrbitEntry.forced_one w s d)
  have step := descend_ray (s:=t) v test on' (duration s d) force 41 probe
  simp only [gravity,on',legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split <;> exact step

-- Before a successful probe, merely changing absolute row may flip
-- the side of a tie. Keep the original raw history in that case.
def Transfer (root b c : Body) :=
  (Raw root.y root.pose.row b.y b.pose.row →
    Raw root.y root.pose.row c.y c.pose.row ∨ Grid c ∧ cell c = cell b ∧ lead b ≤ cell b) ∧
  (Grid b → Grid c ∧ cell c = cell b)

private theorem copied (same : c.pose.row = b.pose.row) (height : c.y = b.y) :
    Transfer root b c := by
  refine ⟨fun h => Or.inl (by rwa [height,same]),fun g => ⟨g.copy same height,?_⟩⟩
  unfold cell;rw [height]

private theorem slide (v : Reach.Valid w s.body) (probes : Probes w s.body)
    {dx : Int} (key : dx = -1 ∨ dx = 1) :
    let q := shift w s dx
    (s.target = q.target ∨ Tap w s.target q.target) ∧ Transfer root s.body q.body ∧
    (q.body.low ≠ s.body.low → Grid q.body) := by
  unfold shift;dsimp only;split
  · exact ⟨Or.inl rfl,copied rfl rfl,fun h => False.elim (h rfl)⟩
  rename_i clear
  have free := Bool.eq_false_iff.mpr clear
  let b := lateral s.body dx
  have rowEq : b.pose.row = s.body.pose.row := row_side ..
  have valid : Reach.Valid w b := by
    refine ⟨free,?_,?_⟩ <;> simp only [Reach.Band,rowEq] <;> first | exact v.band | exact v.fresh
  have single : Aligned w b := probes.2 dx key free
  have unchanged : b.resetDelay.low = s.body.low := by unfold Body.resetDelay;split <;> rfl
  split
  · let c := slam w 41 b
    have dest := slam_target s.held 41 valid single (Nat.le_of_lt (TurnTravel.room _ valid.free))
    have tap : Tap w s.target ({s with body:=c.resetDelay} : State).target := by
      simp only [State.target,(after_delay _).1,(after_delay _).2.1]
      change Tap w s.target ⟨(slam w 41 b).pose,(slam w 41 b).spin,s.held⟩
      dsimp only at dest;rw [dest];exact .slam dx key free
    refine ⟨Or.inr tap,?_⟩
    change Transfer root s.body c.resetDelay ∧ (c.resetDelay.low ≠ s.body.low → Grid c.resetDelay)
    cases floor : grounded w.board b.pose with
    | true =>
      have same : c = b := by dsimp only [c];rw [slam,Impact.supported_edge valid.band floor]
      rw [same]
      exact ⟨copied (by rw [(after_delay _).1];exact rowEq) (after_delay _).2.2,
        fun h => False.elim (h unchanged)⟩
    | false =>
      obtain ⟨u,hit,_,_,_,active,_,cost⟩ := first valid single floor
      have phase := (slam_course valid 41).1
      obtain ⟨inside,eq,_⟩ := BoundaryFlight.Stride.whole valid hit
      have grid : Grid c := by
        have next := Reach.restored active.1 (Window.cell active.good).2.1
        dsimp only [c];rw [slam,hit]
        exact (slam_course next 40).2.grid (by unfold Grid;rw [eq];exact inside)
      have normalized : Grid c.resetDelay := grid.copy (by rw [(after_delay _).1]) (after_delay _).2.2
      have same : cell c.resetDelay = cell s.body := by
        unfold cell;rw [(after_delay _).2.2];exact phase
      have pay : lead s.body ≤ cell s.body := by unfold lead at cost;rw [rowEq] at cost;exact cost
      exact ⟨⟨fun _ => Or.inr ⟨normalized,same,pay⟩,fun _ => ⟨normalized,same⟩⟩,fun _ => normalized⟩
  · refine ⟨Or.inr ?_,?_,fun h => False.elim (h unchanged)⟩
    · change Tap w s.target ({s with body:=b.resetDelay} : State).target
      simp only [State.target,(after_delay _).1,(after_delay _).2.1];exact .shift dx key free
    · exact copied (by rw [(after_delay _).1];exact rowEq) (after_delay _).2.2

theorem tap {k : Bool} (v : Reach.Valid w s.body) (probes : Probes w s.body)
    (disabled : s.body.lowerKick = false) (move : Move w s q 0 k) :
    (s.target = q.target ∨ Tap w s.target q.target) ∧
    (30 < s.body.total.val → Transfer root s.body q.body) ∧
    (q.body.low ≠ s.body.low → Grid q.body) := by
  cases move with
  | flags q body _ held =>
    rw [body];exact ⟨Or.inl (by simp [State.target,body,held]),fun _ => copied rfl rfl,
      fun h => False.elim (h rfl)⟩
  | side dx key =>
    obtain ⟨edge,phase,record⟩ := slide (root:=root) v probes key
    exact ⟨edge,fun _ => phase,record⟩
  | twist r p i key ok =>
    have place : ({s with body:=s.body.turn w p i} : State).target = ⟨p,verdict w.board p i,s.held⟩ := by
      simp only [State.target,Body.turn,(after_delay _).1,(after_delay _).2.1]
    have kept : (s.body.turn w p i).low = s.body.low := by
      unfold Body.turn Body.resetDelay;dsimp only;split <;> rfl
    refine ⟨Or.inr (by rw [place];exact .turn r p i key (by rwa [←disabled])),?_,
      fun h => False.elim (h kept)⟩
    intro immune
    have still : ¬(i > 1 ∧ s.body.total.val ≤ 30) := by omega
    refine ⟨fun raw => Or.inl (shifted v ok still raw),fun grid => ?_⟩
    have after := turn_grid v ok (.inl grid)
    rw [if_neg still] at after;exact after

-- Only taps before the first real wait can still require a raw probe
-- table. A live unblocked wait leaves a grid cell, while a blocked
-- wait under unchanged capped pressure ends the tape.
def Checked (w : World) (s : State) : List Action → Prop
  | [] => True
  | a::tail => s.done = false → Probes w s.body ∧
      ((∀ d, a = .wait d → ¬legalCut s d) → Checked w ((motion w).step s a) tail)

theorem checked (active : Active w s.body) (keys : List Action) : Checked w s keys := by
  induction keys generalizing s with
  | nil => trivial
  | cons a _ ih => exact fun _ => ⟨active_probes active,fun _ => ih (TurnTravel.path w s [a] active).1⟩

-- This closure may be supplied by boundary_landings. There is no
-- condition on subsequent gravity cuts or on a reachable phase.
structure ProbeMap (w : World) (root : State) where
  seen : State → Prop
  source : seen root
  probes : ∀ s, seen s → s.done = false → Probes w s.body
  tap : ∀ s a, seen s → s.done = false → (∀ d, a ≠ .wait d) →
    let q := (motion w).step s a
    q.done ∨ seen q ∨ Active w q.body

def ProbeMap.regular (active : Active w s.body) : ProbeMap w s :=
  ⟨fun q => Active w q.body,active,fun _ a _ => active_probes a,
    fun q k v _ _ => Or.inr (Or.inl (TurnTravel.path w q [k] v).1)⟩

theorem ProbeMap.checked {r : State} (probes : ProbeMap w r) (keys : List Action) :
    Checked w r keys := by
  suffices ∀ s, probes.seen s → Checked w s keys from this r probes.source
  induction keys with
  | nil => exact fun _ _ => trivial
  | cons a l ih =>
    intro s seen on'
    refine ⟨probes.probes s seen on',fun skip => ?_⟩
    by_cases wait : ∃ d, a = .wait d
    · obtain ⟨d,rfl⟩ := wait
      have idle : (motion w).step s (.wait d) = s := by
        simp [motion,Motion.step,gravity,skip d rfl]
      rw [idle];exact ih s seen
    rcases probes.tap s a seen on' (fun d eq => wait ⟨d,eq⟩) with done|raw|active
    · cases l with
      | nil => trivial
      | cons => intro on';rw [done] at on';cases on'
    · exact ih _ raw
    · exact CoastMotion.checked active l

theorem finish (held : s.held) (on' : s.done = false) (a : Action)
    (done : ((motion w).step s a).done) :
    ((motion w).step s a = lock w s) ∨ ∃ d, a = .wait d ∧ legalCut s d := by
  cases a with
  | wait d =>
    right;refine ⟨d,rfl,?_⟩
    cases cut : legalCut s d
    · simp [motion,Motion.step,gravity,on',cut] at done
    · rfl
  | release k =>
    cases k <;> simp only [motion,Motion.step,on',Bool.false_eq_true,if_false] at done <;>
      change s.done = true at done <;> rw [on'] at done <;> cases done
  | press k =>
    have slide (dx : Int) : (shift w s dx).done = false := by unfold shift;dsimp only;split <;> exact on'
    have turn (r : Rotation) : (rotate w s r).done = false := by unfold rotate;split <;> exact on'
    left;cases k <;>
      simp only [motion,Motion.step,press,on',Bool.false_eq_true,if_false,slide,turn] at done ⊢
    · change s.done = true at done;rw [on'] at done;cases done
    · simp [swap,held,on'] at done
    · split at done
      · rw [on'] at done;cases done
      · rw [if_neg ‹_›]

end FirstLock.CoastMotion
