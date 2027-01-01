import BoundaryFlight
import Suffix

/- An open starting row can survive arbitrarily many waits with zero
   fall distance. The first successful probe normalizes the raw height. -/
namespace FirstLock.AirStart
open Scalar Agenda TurnTravel

-- The instant-shift test is needed only at a possible departure. When
-- hard drop remains closed the final clock can be a landing, not a tap.
def Departure (u : Window) (s : State) :=
  here s < u.last ∨ (here s = u.last ∧ s.safe.val = 0)

structure Guard (u : Window) (xs : Rows Target) (ys : List Spatial.Signature) : Prop where
  closed : Spatial.Closed u.world xs ys
  start : xs.has u.root.1.target
  live : u.root.1.done = false
  valid : Reach.Valid u.world u.root.1.body
  ordinary : u.root.1.body.lowerKick = false
  mask : u.freeRows.mask u.root.1.held u.root.1.body.pose.y
  indexed : ∀ z, xs.has z → u.freeRows.indexed z
  room : ∀ z, xs.has z → z.held = u.root.1.held → z.pose.y = u.root.1.body.pose.y →
    2 ≤ Timed.clearance u.world 41 z.pose
  still : ∀ s, u.reached s → s.done = false → Departure u s → u.world.instant s = false

structure Opening (u : Window) (xs : Rows Target) (s : State) : Prop where
  live : s.done = false
  valid : Reach.Valid u.world s.body
  ordinary : s.body.lowerKick = false
  member : xs.has s.target
  branch : s.held = u.root.1.held
  row : s.body.pose.y = u.root.1.body.pose.y

variable {u : Window} {xs : Rows Target} {ys : List Spatial.Signature} {s : State}
  {w : World} {b : Body} {p : Pose}

-- Graph::slice tests the faster soft setting through the deadline only
-- if hard drop can open. A longer wait still consumes just one safe step.
theorem still_of_soft
    (off : ∀ q, u.reached q → q.done = false →
      here q ≤ (if u.root.1.safe.val ≤ u.last-here u.root.1 then u.last else u.last-1) →
      u.world.instant {q with soft:=true} = false)
    (reach : u.reached s) (live : s.done = false) (use : Departure u s) :
    u.world.instant s = false := by
  have bound : here u.root.1 + u.root.1.safe.val ≤ here s + s.safe.val := by
    obtain ⟨l,rfl⟩ := reach;exact Suffix.safety u.world u.root.1 l
  have soft := off s reach live (by unfold Departure at use;split <;> omega)
  cases h : s.soft <;> simp [World.instant,h] at soft ⊢
  · exact soft.1
  · exact soft

private def next (p : Pose) := p.move 0 (-1)

private theorem pair (h : 2 ≤ Timed.clearance w 41 p) :
    grounded w.board p = false ∧ grounded w.board (next p) = false := by
  cases floor : grounded w.board p
  · rw [Timed.clearance,if_neg (by simp [floor]),Timed.clearance] at h
    split at h
    · omega
    · exact ⟨rfl,Bool.eq_false_iff.mpr ‹_›⟩
  · rw [Timed.clearance,if_pos floor] at h;omega

-- The auxiliary probe subtracts two millionths only on integer edges.
-- From a closed raw band it tests the current row or its neighbour.
private def check (b : Body) := if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1

private theorem check_row (h : Reach.Band b) :
    b.pose.row ≤ (check b).ceil ∧ (check b).ceil ≤ b.pose.row+1 := by
  let r := b.pose.row
  let x := b.y+1
  have size : -199 ≤ r ∧ r < 200 := row_range _
  have band : r*scale ≤ x.units ∧ x.units ≤ (r+1)*scale := by
    have e := round_interval (b.y.units+(1:Scalar).units) 1 (r*1048576) ((r+1)*1048576) (by decide)
    change _ ≤ (round (b.y.units+(1:Scalar).units) 1).units ∧ (round (b.y.units+(1:Scalar).units) 1).units ≤ _
    rw [unit_one] at e ⊢
    change (r-1)*scale ≤ b.y.units ∧ b.y.units ≤ r*scale at h
    simp only [scale,quantum,Nat.reducePow] at e h ⊢;omega
  have range : (r-1)*scale < (check b).units ∧ (check b).units ≤ (r+1)*scale := by
    unfold check;split
    · have small : 0 ≤ (frac 2 1000000).units ∧ (frac 2 1000000).units ≤ (scale:Int)-quantum := by decide
      have e := round_interval (x.units-(frac 2 1000000).units) 1 ((r-1)*1048576+1)
        ((r+1)*1048576) (by decide)
      change _ < (round (x.units-(frac 2 1000000).units) 1).units ∧
        (round (x.units-(frac 2 1000000).units) 1).units ≤ _
      simp only [scale,quantum,Nat.reducePow] at e small band ⊢;omega
    · change _ < x.units ∧ x.units ≤ _
      simp only [scale,Nat.reducePow] at band ⊢;omega
  change r ≤ -((-(check b).units)/(scale:Int)) ∧ -((-(check b).units)/(scale:Int)) ≤ r+1
  simp only [scale,Nat.reducePow] at range ⊢;omega

private theorem same {y : Scalar} (eq : y.ceil = p.row) : p.project y = p := by
  simp only [Pose.project,eq,Pose.row,Int.sub_sub_self,restore_coord]

-- No assumption about the phase, the kick count or preceding waits.
theorem first (v : Reach.Valid w b) (space : 2 ≤ Timed.clearance w 41 b.pose)
    (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    ∃ c, fallStep w b d = some c ∧ Interior c ∧ Active w c ∧ c.spin = b.spin ∧
      ((d ≠ 1 ∧ c.pose = b.pose) ∨ c.pose = b.pose.move 0 (-1) ∨
        c.pose = (b.pose.move 0 (-1)).move 0 (-1)) := by
  obtain ⟨air,free⟩ := pair space
  have probe : blocked w.board (b.pose.project (check b)) = false := by
    have h := check_row v.band
    by_cases eq : (check b).ceil = b.pose.row
    · rw [same eq];exact v.free
    · rw [BoundaryFlight.one (by omega)];exact air
  let y := advanceY b.y d
  let p := b.pose.project y
  have dest : (d ≠ 1 ∧ p = b.pose) ∨ p = next b.pose ∨ p = next (next b.pose) := by
    obtain ⟨_,lo,hi,whole⟩ := BoundaryFlight.projection v d pos small
    by_cases eq : y.ceil = b.pose.row
    · exact .inl ⟨fun h => (Int.ne_of_lt (whole h)) eq.symm,same eq⟩
    by_cases one : y.ceil = b.pose.row+1
    · exact .inr (.inl (BoundaryFlight.one one))
    have row : (next b.pose).row = b.pose.row+1 := (row_below _ (Dominance.clear_y _ _ v.free).1).1
    have two : y.ceil = (next b.pose).row+1 := by change y.ceil ≤ _ at hi;change _ ≤ y.ceil at lo;omega
    right;right;unfold next at two ⊢
    rw [←BoundaryFlight.one two];simp only [p,Pose.project,Pose.move,Pose.make,Int.add_zero,restore_coord]
  have open' : blocked w.board p = false := by
    rcases dest with ⟨_,eq⟩|eq|eq <;> rw [eq]
    · exact v.free
    · exact air
    · exact free
  let c := b.recordFall p y
  have fall : fallStep w b d = some c := by
    have no : ¬(blocked w.board p || blocked w.board (b.pose.project (check b))) := by simp [open',probe]
    have e : fallMotion w b.pose b.y d = some (p,y) := if_neg no
    rw [fallStep,e];rfl
  have record : c.pose = p ∧ c.spin = b.spin := by
    dsimp only [c,Body.recordFall];split <;> exact ⟨rfl,rfl⟩
  exact ⟨c,fall,(Reach.normalized v.band pos small fall).2.2.1,(Reach.enter v pos small fall).1,
    record.2,by rw [record.1];exact dest⟩

structure Landed (w : World) (xs : Rows Target) (s : State) : Prop where
  stable : Interior s.body
  active : Active w s.body
  member : xs.has s.target
  contact : s.locked → grounded w.board s.body.pose

private theorem Landed.covered (closed : Spatial.Closed w xs ys) (ok : Landed w xs s) :
    Spatial.Covered xs ys s := by
  unfold Spatial.Covered;split
  · rename_i locked
    have key := (closed _ ok.member).2.2
    have same : Spatial.bottom w s.target = s.target := by
      rw [Spatial.bottom,Spatial.ray,if_pos (show grounded w.board s.target.pose from ok.contact locked)]
    rwa [same] at key
  · exact .inr ⟨ok.stable,ok.member⟩

private theorem tail (closed : Spatial.Closed w xs ys) (v : Active w s.body)
    (mem : Spatial.Live xs s.body s.held) (on : s.locked = false) (dt : Scalar) (n : Nat) (x : Scalar) :
    Landed w xs (descend w dt false n x s) := by
  induction n generalizing s x with
  | zero => rw [descend];exact ⟨mem.1,v,mem.2,by simp [on]⟩
  | succ n ih =>
    rw [descend];split
    · exact ⟨mem.1,v,mem.2,by simp [on]⟩
    · rename_i pos;dsimp only
      cases floor : grounded w.board s.body.pose with
      | true =>
        let b := {s.body with locking:=s.body.locking+dt}
        have stop : slam w 41 b = b := by rw [slam,Dominance.supported w b v.good floor]
        rw [Dominance.supported w _ v.good floor];dsimp only;split
        · simp only [lock,stop];exact ⟨mem.1,v,mem.2,fun _ => floor⟩
        · exact ⟨mem.1,v,mem.2,fun _ => floor⟩
      | false =>
        let d := if x < 1 then x else (1:Scalar)
        have range : 0 < d ∧ d ≤ 1 := by
          dsimp only [d];split
          · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
          · decide
        obtain ⟨c,e,ok,_⟩ := clear_step v floor d range.1 range.2
        rw [e];dsimp only
        exact ih (s:={s with body:=Timed.erased s.body c})
          (by unfold Timed.erased;split <;> exact ok) (Spatial.fell closed _ _ _ mem x pos e) on _

-- A full or partial first probe visits zero, one or two row edges.
-- Only the same-row case can keep its original Spin.
private theorem enter (g : Guard u xs ys) (h : Opening u xs s) (dt x : Scalar) (pos : ¬ x ≤ 0) :
    Landed u.world xs (descend u.world dt false 41 x s) := by
  let d := if x < 1 then x else (1:Scalar)
  have range : 0 < d ∧ d ≤ 1 := by
    dsimp only [d];split
    · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
    · decide
  have space := g.room _ h.member h.branch h.row
  simp only [State.target] at space
  obtain ⟨air,free⟩ := pair space
  obtain ⟨c,step,inside,active,spin,loc⟩ := first h.valid space d range.1 range.2
  have mem : Spatial.Live xs (Timed.erased s.body c) s.held := by
    have firstRow := (g.closed _ h.member).2.1 .soft
    simp only [Spatial.edge,State.target,air,Bool.false_eq_true,if_false] at firstRow
    have secondRow := (g.closed _ firstRow).2.1 .soft
    have low : grounded u.world.board (s.body.pose.move 0 (-1)) = false := free
    simp only [Spatial.edge,low,Bool.false_eq_true,if_false] at secondRow
    have moved : c.pose = next s.body.pose ∨ c.pose = next (next s.body.pose) →
        c.pose.y ≠ s.body.pose.y := by
      have one := row_below s.body.pose (Dominance.clear_y _ _ h.valid.free).1
      have two := row_below (next s.body.pose) (Dominance.clear_y u.world.board _ air).1
      rintro (eq|eq)
      · rw [eq];exact one.2
      · rw [eq];intro same
        have a : (next s.body.pose).row = s.body.pose.row+1 := one.1
        have b : (next (next s.body.pose)).row = (next s.body.pose).row+1 := two.1
        rw [Pose.row,same] at b
        change s.body.pose.row = _ at b;omega
    rcases loc with ⟨_,eq⟩|lower
    · rw [Timed.erased,if_pos (by simp [eq])]
      exact ⟨inside,by rw [eq,spin];exact h.member⟩
    · rw [Timed.erased,if_neg (by simpa using moved lower)]
      refine ⟨inside,?_⟩
      dsimp only
      rcases lower with eq|eq <;> rw [eq]
      · exact firstRow
      · exact secondRow
  have live : s.locked = false := by have := h.live;simp [State.done] at this;exact this.1
  rw [descend,if_neg pos];dsimp only;rw [step]
  exact tail (s:={s with body:=Timed.erased s.body c}) g.closed
    (by unfold Timed.erased;split <;> exact active) mem live dt 40 (x-d)

-- Use the actual duration, departure gravity, soft mode and turn charge.
-- A zero-distance wait still spends safety and can increment gravity.
theorem wait (g : Guard u xs ys) (h : Opening u xs s) (a : Fin 10) (legal : legalCut s a) :
    let q := gravity u.world s a
    if fallDistance u.world s (duration s a) false ≤ 0 then
      q.body = s.body ∧ Opening u xs q
    else Landed u.world xs q := by
  let dt := duration s a
  let x := fallDistance u.world s dt false
  let t := {s with now:=Fin.ofNat' (endTick s a) (by decide),safe:=cap 7 (s.safe.val-1)}
  have opening : Opening u xs t :=
    ⟨h.live,h.valid,h.ordinary,h.member,h.branch,h.row⟩
  have air : grounded u.world.board s.body.pose = false :=
    (pair (g.room _ h.member h.branch h.row)).1
  simp only [gravity,h.live,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,air,Bool.and_false]
  by_cases stop : x ≤ 0
  · rw [if_pos stop,descend,if_pos stop]
    split <;> exact ⟨rfl,h.live,h.valid,h.ordinary,h.member,h.branch,h.row⟩
  · have hit := enter g opening dt x stop
    rw [if_neg stop];split <;> exact ⟨hit.stable,hit.active,hit.member,hit.contact⟩

private theorem extra (w : World) (n : Nat) (p : Pose) (stop : Timed.clearance w n p < n) :
    Spatial.ray w.board (n+1) p = Spatial.ray w.board n p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [Timed.clearance] at stop
    rw [Spatial.ray,Spatial.ray.eq_2 w.board p n]
    split at stop <;> rename_i cond
    · rw [if_pos cond,if_pos cond]
    · rw [if_neg cond,if_neg cond,ih _ (by omega)]

-- A hard drop preserves even a restored airborne Spin, unlike gravity.
theorem hard (g : Guard u xs ys) (h : Opening u xs s) :
    (lock u.world s).target = Spatial.bottom u.world s.target := by
  have space := g.room _ h.member h.branch h.row
  simp only [State.target] at space
  obtain ⟨air,free⟩ := pair space
  obtain ⟨c,fall,_,active,spin,loc⟩ := first h.valid space 1 (by decide) (by decide)
  obtain ⟨pose,tag⟩ := Agenda.ray _ c active 40
  have finish : Spatial.ray u.world.board 40 c.pose = Spatial.ray u.world.board 41 s.body.pose := by
    rw [Spatial.ray.eq_2 u.world.board s.body.pose 40,if_neg (Bool.eq_false_iff.mp air)]
    rcases loc with ⟨bad,_⟩|eq|eq
    · exact False.elim (bad rfl)
    · rw [eq]
    · have floor : grounded u.world.board (s.body.pose.move 0 (-1)) = false := free
      have stop := room _ h.valid.free
      rw [Timed.clearance,if_neg (Bool.eq_false_iff.mp air),Timed.clearance,
        if_neg (Bool.eq_false_iff.mp floor)] at stop
      rw [Spatial.ray.eq_2 _ (s.body.pose.move 0 (-1)) 39,if_neg (Bool.eq_false_iff.mp floor),eq]
      exact extra u.world 39 _ (by omega)
  simp only [lock,State.target,Spatial.bottom,slam.eq_2 _ _ 40,fall,pose,tag,spin,finish]

private def Pass (u : Window) (xs : Rows Target) (ys : List Spatial.Signature) (s : State) :=
  Opening u xs s ∨ Spatial.Covered xs ys s

-- A successful tap either normalizes the phase or retains the ordinary
-- kick row. In particular adding binary64 zero preserves the units, not
-- necessarily the sign bit of a zero height.
private theorem angular (g : Guard u xs ys) (h : Opening u xs s) (r : Rotation)
    (test : xs.has (Spatial.twist u.world s.target r)) :
    Pass u xs ys (rotate u.world s r) := by
  have mask : u.freeRows.mask s.target.held s.target.pose.y := by
    simp only [State.target,h.branch,h.row];exact g.mask
  have valid : s.locked = false := by have := h.live;simp [State.done] at this;exact this.1
  rw [rotate,h.ordinary]
  cases ok : turn u.world.board s.body.pose r with
  | none => exact Or.inl h
  | some pair =>
    obtain ⟨p,n⟩ := pair
    have sameRow := (u.freeRows.turns _ (g.indexed _ h.member) mask r p n ok).1
    change p.y = s.body.pose.y at sameRow
    have mem : xs.has ⟨p,verdict u.world.board p n,s.held⟩ := by
      simpa only [Spatial.twist,State.target,ok] using test
    let b := s.body.turn u.world p n
    have pose : b.pose = p := by simp only [b,Body.turn,(after_delay _).1]
    have spin : b.spin = verdict u.world.board p n := by simp only [b,Body.turn,(after_delay _).2.1]
    have hit : turn u.world.board s.body.pose r s.body.lowerKick = some (p,n) := by rwa [h.ordinary]
    have member : xs.has ({s with body:=b} : State).target := by
      simp only [State.target,pose,spin];exact mem
    by_cases reset : (decide (n>1) && decide (s.body.total.val ≤ 30)) = true
    · right;rw [Spatial.Covered,if_neg (by simp [valid])]
      exact .inr ⟨(Reach.reset_height h.valid hit reset).1,member⟩
    · have still : b.y.units = s.body.y.units := by
        have band := h.valid.band
        have range := row_range s.body.pose
        simp only [b,Body.turn,(after_delay _).2.2,reset,Bool.false_and,Bool.false_eq_true,
          if_false,sameRow,Int.sub_self]
        exact zero_translation _ (by simp only [Reach.Band,scale,Nat.reducePow] at band;omega)
      have count : s.body.total.val ≤ b.total.val := by
        have eq : b.total = cap 31 (s.body.total.val+1) := by
          dsimp only [b,Body.turn,Body.resetDelay];split <;> rfl
        rw [eq];simp only [cap];omega
      have ordinary : b.lowerKick = false := by
        have kick := h.ordinary
        have integral : b.y.isInt = s.body.y.isInt := by rw [Scalar.isInt,still];rfl
        cases e : s.body.y.isInt <;> simp [Body.lowerKick,integral,e] at kick ⊢
        omega
      have free := (Reach.tests h.valid.free hit).1
      have row : b.pose.row = s.body.pose.row := by
        simp only [pose,Pose.row,kind_turn _ _ _ _ _ ok,sameRow]
      have good : Reach.Valid u.world b := by
        refine ⟨by rwa [pose],?_,?_⟩
        · rw [Reach.Band,row,still];exact h.valid.band
        · rw [row,still];intro low;exact h.valid.fresh (by omega)
      exact Or.inl ⟨h.live,good,ordinary,member,h.branch,by change b.pose.y = _;rw [pose,sameRow,h.row]⟩

private theorem side (h : Opening u xs s) (still : u.world.instant s = false)
    (dx : Int) (mem : xs.has (Spatial.side u.world s.target dx)) :
    Opening u xs (shift u.world s dx) := by
  simp only [shift,still,Bool.false_eq_true,if_false];split
  · exact h
  · rename_i free
    let b := ({s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain} : Body)
    have valid : Reach.Valid u.world b := by
      refine ⟨Bool.eq_false_iff.mpr free,?_,?_⟩ <;>
        simp only [Reach.Band,b,Body.moved,row_side] <;> first | exact h.valid.band | exact h.valid.fresh
    have row : b.pose.y = s.body.pose.y := by
      simp only [b,Pose.move,Pose.make,Int.add_zero,restore_coord]
    have kick : b.lowerKick = false := h.ordinary
    simp only [Spatial.side,State.target,free,if_false] at mem
    have member : xs.has ⟨b.pose,b.spin,s.held⟩ := mem
    change Opening u xs {s with body:=b.resetDelay}
    unfold Body.resetDelay;split <;>
      exact ⟨h.live,⟨valid.free,valid.band,valid.fresh⟩,kick,member,h.branch,row.trans h.row⟩

private theorem tap (g : Guard u xs ys) (h : Opening u xs s) (still : u.world.instant s = false)
    (k : Key) : Pass u xs ys (press u.world s k) := by
  have step := (g.closed _ h.member).2.1
  have live : s.locked = false := by have := h.live;simp [State.done] at this;exact this.1
  rw [press,if_neg (by simp [h.live])]
  cases k with
  | cw => exact angular g h 1 (step .cw)
  | half => exact angular g h 2 (step .half)
  | ccw => exact angular g h 3 (step .ccw)
  | left => exact Or.inl (side h still (-1) (step .left))
  | right => exact Or.inl (side h still 1 (step .right))
  | soft => exact Or.inl ⟨h.live,h.valid,h.ordinary,h.member,h.branch,h.row⟩
  | drop =>
    dsimp only;split
    · exact Or.inl h
    · right;rw [Spatial.Covered,if_pos (show (lock u.world s).locked from rfl),hard g h]
      exact (g.closed _ h.member).2.2
  | hold =>
    have swapEdge := step .hold
    simp only [swap,still,Bool.false_eq_true,if_false];split
    · exact Or.inl h
    · rename_i fresh
      right
      simp only [Spatial.edge,State.target,fresh,if_false] at swapEdge
      split
      · rw [Spatial.Covered,if_neg (by simp [live])];exact .inl rfl
      · rename_i p ok
        rw [ok] at swapEdge
        rw [Spatial.Covered,if_neg (by simp [live])]
        exact .inr ⟨interior_spawn p,swapEdge⟩

private theorem step (g : Guard u xs ys) (h : Opening u xs s) (still : u.world.instant s = false)
    (a : Action) : Pass u xs ys ((motion u.world).step s a) := by
  cases a with
  | press k => exact tap g h still k
  | release k =>
    cases k <;> try exact Or.inl h
    simp only [motion,Motion.step,h.live,Bool.false_eq_true,if_false]
    exact Or.inl ⟨h.live,h.valid,h.ordinary,h.member,h.branch,h.row⟩
  | wait a =>
    change Pass u xs ys (gravity u.world s a)
    cases legal : legalCut s a
    · rw [show gravity u.world s a = s by simp [gravity,legal]];exact Or.inl h
    · have wait := wait g h a legal
      dsimp only at wait;split at wait
      · exact Or.inl wait.2
      · exact Or.inr (wait.covered g.closed)

-- Permit a terminal natural lock even if gravity first reaches 20G
-- exactly at the deadline. No departure at that clock is required.
private theorem follow (g : Guard u xs ys) (reach : u.reached s) (h : Pass u xs ys s)
    (l : List Action) (bound : here (play u.world s l) ≤ u.last)
    (last : here (play u.world s l) = u.last →
      (play u.world s l).safe.val = 0 ∨ u.paid (play u.world s l)) :
    Pass u xs ys (play u.world s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    rcases h with opening|regular
    · have before := Agenda.lower u.world s (a::l)
      have use : Departure u s := by
        by_cases early : here s < u.last
        · exact Or.inl early
        have now : here s = u.last := by omega
        have same : here (play u.world s (a::l)) = here s := by omega
        refine Or.inr ⟨now,?_⟩
        rcases last (same.trans now) with zero|paid
        · have decay := Suffix.safety u.world s (a::l)
          dsimp only at decay;omega
        · have hit := (Bool.and_eq_true ..).mp paid
          have win : u.Win s (a::l) (here s) := ⟨hit.1,hit.2,same⟩
          exact win.same_time_safe opening.live
      exact ih (reach.extend [a]) (step g opening (g.still s reach opening.live use) a) bound last
    · exact Or.inr (Spatial.stable g.closed s regular (a::l))

private theorem start (g : Guard u xs ys) : Pass u xs ys u.root.1 :=
  Or.inl ⟨g.live,g.valid,g.ordinary,g.start,rfl,rfl⟩

-- Every usable live vertex lies in the ordinary graph, including after
-- Hold, after a kick reset and after the first positive fall.
theorem reachable (g : Guard u xs ys) (reach : u.reached s) (live : s.done = false)
    (use : Departure u s) :
    xs.has s.target ∧ (Opening u xs s ∨ (Interior s.body ∧ Active u.world s.body)) := by
  obtain ⟨l,rfl⟩ := reach
  unfold Departure at use
  have pass := follow g (s:=u.root.1) ⟨[],rfl⟩ (start g) l (by omega) (fun _ => .inl (by omega))
  rcases pass with open'|good
  · exact ⟨open'.member,.inl open'⟩
  · simp only [State.done,Bool.or_eq_false_iff] at live
    simp only [Spatial.Covered,live.1,live.2,Bool.false_eq_true,if_false,false_or] at good
    have free := (Reach.trace (s:=u.root.1) g.valid l).valid.free
    exact ⟨good.2,.inr ⟨good.1,regular_active free (Dominance.interior_regular _ good.1)⟩⟩

-- The opening branch and row are consequences of reachability, not
-- hypotheses on the raw states in the search table.
theorem nonregular (g : Guard u xs ys) (reach : u.reached s) (live : s.done = false)
    (use : Departure u s) (raw : ¬Dominance.Regular s.body) : Opening u xs s :=
  (reachable g reach live use).2.resolve_right fun h => raw (Dominance.interior_regular _ h.1)

theorem covered (g : Guard u xs ys) (l : List Action) (t : Nat)
    (win : u.Win u.root.1 l t) (bound : t ≤ u.last) : (play u.world u.root.1 l).target.key ∈ ys := by
  have hit : u.paid (play u.world u.root.1 l) := (Bool.and_eq_true ..).mpr ⟨win.1,win.2.1⟩
  have pass := follow g (s:=u.root.1) ⟨[],rfl⟩ (start g) l (Nat.le_trans (Nat.le_of_eq win.2.2) bound)
    (fun _ => .inr hit)
  rcases pass with open'|stable
  · have live := open'.live;simp [State.done,win.1] at live
  · rwa [Spatial.Covered,if_pos win.1] at stable

end FirstLock.AirStart
