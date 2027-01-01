import Natural

/- A cleared row is a geometric certificate, not just the absence of
   support at the current pose. A mandatory slam can omit the bare
   horizontal destination, but if it were grounded the slam endpoint
   would itself be that same destination. -/
namespace FirstLock.FreeRow
open Scalar Dominance TurnTravel

structure Rows (w : World) where
  indexed : Target → Bool
  mask : Bool → Coord → Bool
  mandatory : Bool
  clear : ∀ z, indexed z → mask z.held z.pose.y → grounded w.board z.pose = false
  turns : ∀ z, indexed z → mask z.held z.pose.y → ∀ r q t, turn w.board z.pose r = some (q,t) →
    q.y = z.pose.y ∧ indexed ⟨q,verdict w.board q t,z.held⟩
  sides : ∀ z, indexed z → mask z.held z.pose.y → ∀ dx, dx = -1 ∨ dx = 1 →
    blocked w.board (z.pose.move dx 0) = false →
    (mandatory = false ∨ grounded w.board (z.pose.move dx 0)) →
    indexed ⟨z.pose.move dx 0,.plain,z.held⟩

def empty (w : World) : Rows w :=
  ⟨fun _ => false,fun _ _ => false,false,by simp,by simp,by simp⟩

def Rows.free {w : World} (r : Rows w) (z : Target) := r.indexed z && r.mask z.held z.pose.y

private theorem Rows.side {w : World} (r : Rows w) {z : Target} (ok : r.free z)
    (dx : Int) (unit : dx = -1 ∨ dx = 1) (clear : blocked w.board (z.pose.move dx 0) = false) :
    grounded w.board (z.pose.move dx 0) = false ∧
      (r.mandatory = false → r.free ⟨z.pose.move dx 0,.plain,z.held⟩) := by
  obtain ⟨idx,air⟩ := (Bool.and_eq_true ..).mp ok
  have moved := r.sides _ idx air dx unit clear
  have same : r.mask z.held (z.pose.move dx 0).y := by
    simp only [Pose.move,Pose.make,Int.add_zero,restore_coord];exact air
  constructor
  · apply Bool.eq_false_iff.mpr;intro floor
    have no := r.clear _ (moved (.inr floor)) same
    exact Bool.noConfusion (no.symm.trans floor)
  · exact fun optional => (Bool.and_eq_true ..).mpr ⟨moved (.inl optional),same⟩

private theorem Rows.rotate {w : World} (r : Rows w) {z : Target} (ok : r.free z)
    (rot : Rotation) (q : Pose) (t : Nat) (hit : turn w.board z.pose rot = some (q,t)) :
    q.y = z.pose.y ∧ r.free ⟨q,verdict w.board q t,z.held⟩ := by
  obtain ⟨idx,air⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨same,next⟩ := r.turns _ idx air rot q t hit
  exact ⟨same,(Bool.and_eq_true ..).mpr ⟨next,by dsimp only;rw [same];exact air⟩⟩

private theorem Rows.air {w : World} (r : Rows w) {z : Target} (ok : r.free z) :
    grounded w.board z.pose = false :=
  r.clear z ((Bool.and_eq_true ..).mp ok).1 ((Bool.and_eq_true ..).mp ok).2

-- Numeric equality of the timer is intentional. A reset may replace
-- negative zero by positive zero, but no physical comparison observes it.
private structure Loose (w : World) (b : Body) : Prop where
  active : Active w b
  air : grounded w.board b.pose = false
  low : b.low = b.pose.y
  zero : b.locking.units = 0

private structure Pair (w : World) (a b : Body) : Prop where
  pose : a.pose = b.pose
  y : a.y = b.y
  spin : a.spin = b.spin
  low : a.low = b.low
  turns : a.turns = b.turns
  total : a.total = b.total
  timer : a.locking.units = b.locking.units
  loose : a.resets ≠ b.resets → Loose w b

variable {w : World} {a b : Body}

private theorem Pair.refl (w : World) (b : Body) : Pair w b b :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun ne => False.elim (ne rfl)⟩

-- On a crossing, signed y strictly decreases from low. The engine
-- consequently erases the differing counts before the next probe.
-- Otherwise the probe is partial and leaves the same geometry.
private theorem Pair.probe (h : Pair w a b) (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    match fallStep w a d, fallStep w b d with
    | none,none => a.resets = b.resets
    | some x,some y => Pair w x y ∧
        (x.resets ≠ y.resets → a.resets ≠ b.resets ∧ y.pose = b.pose ∧ y.spin = b.spin ∧ d ≠ 1)
    | _,_ => False := by
  have openAir (ne : a.resets ≠ b.resets) :=
    clear_step (h.loose ne).active (h.loose ne).air d pos small
  simp only [fallStep,h.y,h.pose]
  cases e : fallMotion w b.pose b.y d with
  | none =>
    change a.resets = b.resets
    apply Classical.byContradiction;intro ne
    obtain ⟨_,hit,_⟩ := openAir ne
    simp [fallStep,e] at hit
  | some result =>
    obtain ⟨p,y⟩ := result
    let x := a.recordFall p y
    let z := b.recordFall p y
    change Pair w x z ∧ (x.resets ≠ z.resets → a.resets ≠ b.resets ∧ z.pose = b.pose ∧ z.spin = b.spin ∧ d ≠ 1)
    have same (ne : x.resets ≠ z.resets) :
        Loose w z ∧ a.resets ≠ b.resets ∧ z.pose = b.pose ∧ z.spin = b.spin ∧ d ≠ 1 := by
      have old : a.resets ≠ b.resets := by
        intro eq;apply ne;simp only [x,z,Body.recordFall,h.low,eq];split <;> rfl
      have free := h.loose old
      have hit : fallStep w b d = some z := by rw [fallStep,e];rfl
      obtain ⟨c,land,active,spin,whereTo⟩ := openAir old
      have eq : c = z := Option.some.inj (land.symm.trans hit)
      rw [eq] at active whereTo spin
      have kept : z.resets = b.resets ∧ z.low = b.low ∧ z.locking = b.locking := by
        simp only [x,z,Body.recordFall,h.low] at ne ⊢;split at ne
        · exact False.elim (ne rfl)
        · rename_i test;rw [if_neg test];exact ⟨rfl,rfl,rfl⟩
      rcases whereTo with ⟨part,place⟩|⟨move,_⟩
      · exact ⟨⟨active,by rw [place];exact free.air,by rw [kept.2.1,free.low,place],
          by rw [kept.2.2,free.zero]⟩,old,place,spin,part⟩
      · have below : signed z.pose.y < signed b.low := by
          have row := (row_below b.pose (clear_y _ _ free.active.1).1).1
          rw [move,free.low];simp only [Pose.row,Pose.move,Pose.make] at row ⊢;omega
        rcases (Natural.Power.record active hit).2 with ⟨_,new,_⟩|⟨low,_⟩
        · rw [← new,kept.2.1] at below;omega
        · exact False.elim (Int.not_lt.mpr low below)
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,fun ne => (same ne).1⟩,fun ne => (same ne).2⟩ <;>
      simp only [x,z,Body.recordFall,h.low] <;> split <;>
      first | rfl | exact h.spin | exact h.turns | exact h.total | exact h.timer

private theorem Pair.slam (h : Pair w a b) (n : Nat) :
    Pair w (FirstLock.slam w n a) (FirstLock.slam w n b) ∧
    (0 < n → (FirstLock.slam w n a).resets = (FirstLock.slam w n b).resets) := by
  induction n generalizing a b with
  | zero => exact ⟨h,by omega⟩
  | succ n ih =>
    have check := h.probe 1 (by decide) (by decide)
    rw [FirstLock.slam,FirstLock.slam]
    cases e : fallStep w a 1 <;> cases f : fallStep w b 1 <;> simp only [e,f] at check ⊢
    · exact ⟨h,fun _ => check⟩
    · have next := ih check.1
      refine ⟨next.1,fun _ => ?_⟩
      cases n with
      | zero => exact Classical.byContradiction (fun ne => (check.2 ne).2.2.2 rfl)
      | succ _ => exact next.2 (by omega)

private theorem Pair.reset (h : Pair w a b) : Pair w a.resetDelay b.resetDelay := by
  unfold Body.resetDelay;split <;> split <;> rename_i x y
  · exact ⟨h.pose,h.y,h.spin,h.low,h.turns,h.total,rfl,fun ne =>
      let f := h.loose ne
      ⟨f.active,f.air,f.low,unit_zero⟩⟩
  · have ne : a.resets ≠ b.resets := by intro eq;rw [eq] at x;contradiction
    exact ⟨h.pose,h.y,h.spin,h.low,h.turns,h.total,unit_zero.trans (h.loose ne).zero.symm,h.loose⟩
  · have ne : a.resets ≠ b.resets := by intro eq;rw [eq] at x;contradiction
    have f := h.loose ne
    exact ⟨h.pose,h.y,h.spin,h.low,h.turns,h.total,h.timer.trans (f.zero.trans unit_zero.symm),
      fun _ => ⟨f.active,f.air,f.low,unit_zero⟩⟩
  · exact h

private theorem Pair.unreset (_ : Pair w a b) :
    a.resetDelay.resets ≠ b.resetDelay.resets → a.resets ≠ b.resets := by
  unfold Body.resetDelay;split <;> split <;> exact id

private theorem Pair.moved (_ : Pair w a b) : a.moved.resets ≠ b.moved.resets → a.resets ≠ b.resets :=
  fun ne eq => ne (congrArg (fun x : Fin 16 => cap 15 (x.val+1)) eq)

-- Until the first new low the two nodes have the same legal probes.
-- The lookup entry for this row and Hold branch remains valid.
private structure Sim (r : Rows w) (x y : State) : Prop where
  body : Pair w x.body y.body
  now : x.now = y.now
  speed : x.gravity = y.gravity
  soft : x.soft = y.soft
  held : x.held = y.held
  safe : x.safe = y.safe
  locked : x.locked = y.locked
  dead : x.dead = y.dead
  graph : x.body.resets ≠ y.body.resets → r.free y.target
  instant : r.mandatory → 20 ≤ y.gravity

namespace Sim
variable {r : Rows w} {x y : State}

private theorem done (h : Sim r x y) : x.done = y.done := by simp only [State.done,h.locked,h.dead]
private theorem sameInstant (h : Sim r x y) : w.instant x = w.instant y := by
  simp only [World.instant,h.speed,h.soft]

private theorem changeBody (h : Sim r x y) (p : Pair w a b)
    (tag : a.resets ≠ b.resets → r.free ⟨b.pose,b.spin,y.held⟩) :
    Sim r {x with body:=a} {y with body:=b} :=
  ⟨p,h.now,h.speed,h.soft,h.held,h.safe,h.locked,h.dead,tag,h.instant⟩

private theorem lock (h : Sim r x y) : Sim r (FirstLock.lock w x) (FirstLock.lock w y) :=
  ⟨(h.body.slam 41).1,h.now,h.speed,h.soft,h.held,h.safe,rfl,h.dead,
    fun ne => False.elim (ne ((h.body.slam 41).2 (by decide))),h.instant⟩

private theorem side (h : Sim r x y) (dx : Int) (unit : dx = -1 ∨ dx = 1) :
    Sim r (shift w x dx) (shift w y dx) := by
  simp only [shift,h.body.pose,h.sameInstant];split
  · exact h
  · rename_i free
    let dest := y.body.pose.move dx 0
    let moved (b : Body) := {b.moved with pose:=dest,spin:=Spin.plain}
    have place : dest.y = y.body.pose.y := by simp only [dest,Pose.move,Pose.make,Int.add_zero,restore_coord]
    have clear : blocked w.board dest = false := (Bool.not_eq_true ..).mp free
    have old : (moved x.body).resets ≠ (moved y.body).resets → x.body.resets ≠ y.body.resets := h.body.moved
    have next : Pair w (moved x.body) (moved y.body) := by
      refine ⟨rfl,h.body.y,rfl,h.body.low,h.body.turns,h.body.total,h.body.timer,fun ne => ?_⟩
      have start := h.body.loose (old ne)
      have active : Active w (moved y.body) := by
        refine ⟨clear,?_⟩
        simp only [moved,Body.moved,dest,row_side];exact start.active.2
      exact ⟨active,(r.side (h.graph (old ne)) dx unit clear).1,start.low.trans place.symm,start.zero⟩
    split
    · have hit := next.slam 41
      exact h.changeBody hit.1.reset (fun ne => False.elim (hit.1.unreset ne (hit.2 (by decide))))
    · rename_i normal
      have optional : r.mandatory = false := by
        apply Bool.eq_false_iff.mpr;intro yes
        exact normal ((Bool.or_eq_true ..).mpr (.inl (decide_eq_true (h.instant yes))))
      apply h.changeBody next.reset
      intro ne
      rw [(after_delay _).1,(after_delay _).2.1]
      exact (r.side (h.graph (old (next.unreset ne))) dx unit clear).2 optional

private theorem rotated (h : Sim r x y) (rot : Rotation) :
    Sim r (rotate w x rot) (rotate w y rot) := by
  have samePhase : x.body.lowerKick = y.body.lowerKick := by
    simp only [Body.lowerKick,h.body.y,h.body.total]
  simp only [rotate,h.body.pose,samePhase];split
  · exact h
  · rename_i p test hit
    have regular (old : x.body.resets ≠ y.body.resets) :
        turn w.board y.body.pose rot = some (p,test) := by
      rwa [(h.body.loose old).active.good.kick] at hit
    let turnBody (b : Body) :=
      let reset := decide (test > 1) && decide (b.total.val ≤ 30)
      let dy := signed b.pose.y-signed p.y
      {b.moved with
        pose:=p
        spin:=verdict w.board p test
        y:=(if reset then int b.y.floor+frac 1 10 else b.y)+int (if reset && b.y.isInt then dy-1 else dy)
        turns:=cap 63 (b.turns.val+1)
        total:=cap 31 (b.total.val+1)}
    have next : Pair w (turnBody x.body) (turnBody y.body) := by
      refine ⟨rfl,by simp only [turnBody,h.body.y,h.body.total,h.body.pose],rfl,h.body.low,
        by simp only [turnBody,h.body.turns],by simp only [turnBody,h.body.total],h.body.timer,?_⟩
      intro ne
      have old := h.body.moved ne
      have start := h.body.loose old
      obtain ⟨same,mem⟩ := r.rotate (h.graph old) _ _ _ (regular old)
      have active : Active w (turnBody y.body) := by
        have valid := TurnTravel.turned start.active rot p test (regular old)
        change Active w (turnBody y.body).resetDelay at valid
        simp only [Active,(after_delay _).1,(after_delay _).2.2] at valid;exact valid
      have air := r.air mem
      exact ⟨active,air,start.low.trans same.symm,start.zero⟩
    apply h.changeBody next.reset
    intro ne
    rw [(after_delay _).1,(after_delay _).2.1]
    have old := h.body.moved (next.unreset ne)
    exact (r.rotate (h.graph old) _ _ _ (regular old)).2

private theorem pressed (h : Sim r x y) (k : Key) : Sim r (press w x k) (press w y k) := by
  simp only [press,h.done];split
  · exact h
  · cases k with
    | left => exact h.side (-1) (.inl rfl)
    | right => exact h.side 1 (.inr rfl)
    | cw | ccw | half => exact h.rotated _
    | soft => exact ⟨h.body,h.now,h.speed,rfl,h.held,h.safe,h.locked,h.dead,h.graph,h.instant⟩
    | hold =>
      simp only [swap,h.held,h.sameInstant];split
      · exact h
      · split
        · exact ⟨h.body,h.now,h.speed,h.soft,rfl,h.safe,h.locked,rfl,h.graph,h.instant⟩
        · exact ⟨Pair.refl ..,h.now,h.speed,h.soft,rfl,h.safe,h.locked,h.dead,
            fun ne => False.elim (ne rfl),h.instant⟩
    | drop =>
      change Sim r (if x.safe.val > 0 then x else FirstLock.lock w x)
        (if y.safe.val > 0 then y else FirstLock.lock w y)
      rw [h.safe];split
      · exact h
      · exact h.lock

private theorem contact (h : Sim r x y) (equal : x.body.resets = y.body.resets) (dt : Scalar)
    (force : Bool) :
    let hit := fun s : State =>
      let t := s.body.locking+dt
      let q := {s with body:={s.body with locking:=t}}
      if t > 30 || force || s.body.resets.val ≥ 15 then FirstLock.lock w q else q
    Sim r (hit x) (hit y) := by
  have timer : x.body.locking+dt = y.body.locking+dt := by
    change round (x.body.locking.units+_) 1 = round (y.body.locking.units+_) 1
    rw [h.body.timer]
  have after := h.changeBody (a:={x.body with locking:=x.body.locking+dt})
    (b:={y.body with locking:=y.body.locking+dt})
    ⟨h.body.pose,h.body.y,h.body.spin,h.body.low,h.body.turns,h.body.total,
      congrArg Scalar.units timer,fun ne => False.elim (ne equal)⟩ (fun ne => False.elim (ne equal))
  dsimp only
  rw [show (x.body.locking+dt > 30 || force || x.body.resets.val ≥ 15) =
    (y.body.locking+dt > 30 || force || y.body.resets.val ≥ 15) by rw [timer,equal]]
  split
  · exact after.lock
  · exact after

private theorem descended (h : Sim r x y) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Sim r (descend w dt force n d x) (descend w dt force n d y) := by
  induction n generalizing x y d with
  | zero => exact h
  | succ n ih =>
    by_cases stop : d ≤ 0
    · rw [descend,if_pos stop,descend,if_pos stop];exact h
    let step := if d < 1 then d else (1:Scalar)
    have size : 0 < step ∧ step ≤ 1 := by
      dsimp only [step];split
      · rename_i small;exact ⟨Int.lt_of_not_ge stop,Int.le_of_lt small⟩
      · decide
    have next := h.body.probe step size.1 size.2
    rw [descend,if_neg stop,descend,if_neg stop];dsimp only
    cases a : fallStep w x.body step <;> cases b : fallStep w y.body step <;>
      simp only [a,b] at next
    · exact h.contact next dt force
    · rename_i p q
      obtain ⟨pair,old⟩ := next
      have follow : Sim r {x with body:=Timed.erased x.body p} {y with body:=Timed.erased y.body q} := by
        simp only [Timed.erased,pair.pose,h.body.pose];split
        · apply h.changeBody pair
          intro ne;rw [(old ne).2.1,(old ne).2.2.1];exact h.graph (old ne).1
        · rename_i diff
          have equal : p.resets = q.resets := by
            apply Classical.byContradiction;intro ne
            exact diff (by rw [(old ne).2.1];simp)
          exact h.changeBody ⟨rfl,pair.y,rfl,pair.low,pair.turns,pair.total,pair.timer,
            fun ne => False.elim (ne equal)⟩ (fun ne => False.elim (ne equal))
      exact ih follow (d-step)

private theorem waited (h : Sim r x y) (d : Fin 10) :
    Sim r (gravity w x d) (gravity w y d) := by
  let forced := fun s : State => s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  have eq : forced x = forced y := by
    by_cases same : x.body.resets = y.body.resets
    · simp only [forced,same,h.body.pose]
    · simp [forced,h.body.pose,(h.body.loose same).air]
  have stamp : endTick x d = endTick y d := by simp only [endTick,h.now]
  have legal : legalCut x d = legalCut y d := by simp only [legalCut,stamp,h.now]
  have clock : duration x d = duration y d := by simp only [duration,stamp,h.now]
  let dt := duration y d
  have dist : fallDistance w x dt (forced y) = fallDistance w y dt (forced y) := by
    simp only [fallDistance,h.speed,h.soft,h.body.turns]
  have force : (decide (x.body.resets.val ≥ 15) && grounded w.board x.body.pose) = forced y := eq
  simp only [gravity,h.done,legal,stamp,clock,force,dist]
  split
  · exact h
  · let update := fun s : State =>
      {s with now:=Fin.ofNat' (endTick y d) (by decide),safe:=cap 7 (s.safe.val-1)}
    have moved : Sim r (update x) (update y) :=
      ⟨h.body,rfl,h.speed,h.soft,h.held,by dsimp only [update];rw [h.safe],h.locked,h.dead,h.graph,h.instant⟩
    have result := moved.descended dt (forced y) 41 (fallDistance w y dt (forced y))
    split
    · have rose (m : r.mandatory) : 20 ≤ y.gravity+increment := by
        have high : (20:Scalar).units ≤ y.gravity.units := h.instant m
        have plus : 0 ≤ increment.units := by decide
        exact Int.le_trans (by decide) (round_le (by decide : 0 ≤ (20:Scalar).units)
          (Int.le_trans high (Int.le_add_of_nonneg_right plus)) (by decide : 0 < 1))
      exact ⟨result.body,result.now,congrArg (·+increment) h.speed,result.soft,result.held,
        result.safe,result.locked,result.dead,result.graph,rose⟩
    · exact result

private theorem step (h : Sim r x y) (a : Action) :
    Sim r ((motion w).step x a) ((motion w).step y a) := by
  cases a with
  | press k => exact h.pressed k
  | wait d => exact h.waited d
  | release k =>
    cases k <;> try exact h
    simp only [motion,Motion.step,h.done];split
    · exact h
    · exact ⟨h.body,h.now,h.speed,rfl,h.held,h.safe,h.locked,h.dead,h.graph,h.instant⟩

end Sim

-- No ordering or bound on either reset counter is needed. The graph
-- assumptions concern only this component and its same-row neighbors.
theorem replay (r : Rows w) (x y : State) (same : {x with body:={x.body with resets:=y.body.resets}} = y)
    (active : Active w y.body) (low : y.body.low = y.body.pose.y) (timer : y.body.locking.units = 0)
    (free : r.free y.target) (fast : r.mandatory → 20 ≤ y.gravity) (l : List Action) :
    let p := l.foldl (motion w).step x
    let q := l.foldl (motion w).step y
    p.now = q.now ∧ p.locked = q.locked ∧ p.target = q.target := by
  have air := r.air free
  have start : Pair w x.body y.body :=
    ⟨congrArg (fun s => s.body.pose) same,congrArg (fun s => s.body.y) same,
      congrArg (fun s => s.body.spin) same,congrArg (fun s => s.body.low) same,
      congrArg (fun s => s.body.turns) same,congrArg (fun s => s.body.total) same,
      congrArg (fun s => s.body.locking.units) same,fun _ => ⟨active,air,low,timer⟩⟩
  have pair : Sim r x y :=
    ⟨start,congrArg (fun s => s.now) same,congrArg (fun s => s.gravity) same,
      congrArg (fun s => s.soft) same,congrArg (fun s => s.held) same,congrArg (fun s => s.safe) same,
      congrArg (fun s => s.locked) same,congrArg (fun s => s.dead) same,fun _ => free,fast⟩
  have run (a b : State) (rel : Sim r a b) : Sim r (l.foldl (motion w).step a) (l.foldl (motion w).step b) := by
    induction l generalizing a b with
    | nil => exact rel
    | cons k _ ih => exact ih _ _ (rel.step k)
  have finish := run x y pair
  exact ⟨finish.now,finish.locked,by dsimp only [State.target];rw [finish.body.pose,finish.body.spin,finish.held]⟩

end FirstLock.FreeRow
