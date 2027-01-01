import Suffix

/- During the hard-drop embargo a goal below the record low is not
   reachable on the first gravity segment to enter its band: recording
   the new low removes the reset pressure before the collision. -/
namespace FirstLock.Approach
open Scalar Dominance TurnTravel Agenda

-- One beat costs 0.1 frames. Reserve 3e-8 frames per beat, below
-- the guard's 1e-6 even across all six possible waits.
def Cool (timer : Scalar) (k : Nat) :=
  0 ≤ timer.units ∧ 100000000*timer.units+10000003*k*(scale:Int) ≤ 3000000000*(scale:Int)

def Idle (one : Bool) (b : Body) := one ∧ b.turns.val ≤ 30 ∧ b.resets.val+1 < 15

def Ready (one : Bool) (b : Body) (k : Nat) := Cool b.locking k ∨ Idle one b

def early (one : Bool) (b : Body) (k : Nat) :=
  b.locking + int k / 10 + frac 1 1000000 < 30 ∨ Idle one b

instance (one : Bool) (b : Body) (k : Nat) : Decidable (early one b k) := by unfold early Idle;infer_instance

variable {k n : Nat} {s : State} {b c : Body} {w : World} {dt : Scalar} {top : Int}

variable {one : Bool}

theorem ready (h : early one b k) (pos : 0 ≤ b.locking.units) (small : k ≤ 6) : Ready one b k := by
  rcases h with cold|quiet
  · left
    let span := int k / 10
    have size : 0 ≤ span.units ∧ 10*span.units ≤ (k:Int)*scale+Micro.fine ∧
        (k:Int)*scale ≤ 10*span.units+Micro.fine := by
      have all : ∀ i : Fin 7, let d := int i.val / 10
        0 ≤ d.units ∧ 10*d.units ≤ (i.val:Int)*scale+Micro.fine ∧
        (i.val:Int)*scale ≤ 10*d.units+Micro.fine := by decide
      exact all ⟨k,by omega⟩
    let t := b.locking+span
    let eps := frac 1 1000000
    have tiny : 99*(scale:Int) ≤ 100000000*eps.units ∧ 0 ≤ eps.units ∧ eps.units ≤ (scale:Int) := by
      dsimp only [eps];decide
    change (t+eps).units < (30:Scalar).units at cold
    have lt : t.units+eps.units < 30*(scale:Int) := by
      apply Int.not_le.mp;intro high
      have := round_le (by decide) high (by decide : 0 < 1)
      exact Int.not_lt.mpr this cold
    have bound : b.locking.units+span.units < 30*(scale:Int) := by
      apply Int.not_le.mp;intro high
      have lo : 30*(scale:Int) ≤ t.units := Int.le_trans (by decide)
        (round_le (by decide) high (by decide : 0 < 1))
      omega
    have fit := accurate (b.locking.units+span.units) 1 (by decide)
      (by simp only [scale,Nat.reducePow] at bound;omega)
    change _ ≤ t.units*1 ∧ t.units*1 ≤ _ at fit
    simp only [Cool,scale,Micro.fine,Nat.reducePow] at fit size tiny lt ⊢;omega
  · exact .inr quiet

theorem cold (k : Nat) (small : k ≤ 6) : Cool 0 k := by
  simp only [Cool,unit_zero,scale,Nat.reducePow];omega

private theorem cost (s : State) (d : Fin 10) (align : s.now.val%5 = 0) :
    100000000*(duration s d).units ≤ 10000001*((d.val:Int)+1)*scale := by
  have all : ∀ i j : Fin 10,
      100000000*(frac (i.val*5+(j.val+1)*5) 50-frac (i.val*5) 50).units ≤
        10000001*((j.val:Int)+1)*scale := by decide
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [endTick,i];omega
  rw [duration];dsimp only;rw [diff,stamp];exact all i d

private theorem Cool.later (h : Cool dt k) (le : n ≤ k) : Cool dt n := by
  simp only [Cool,scale,Nat.reducePow] at h ⊢;omega

private theorem Cool.spend (h : Cool b.locking k) (d : Fin 10) (room : d.val+1 ≤ k)
    (align : s.now.val%5 = 0) : Cool (b.locking+duration s d) (k-(d.val+1)) := by
  have clock := cost s d align
  have pos := elapsed s d
  have fit := accurate (b.locking.units+(duration s d).units) 1 (by decide)
    (by simp only [Cool,scale,Nat.reducePow] at h clock ⊢;omega)
  change _ ≤ (b.locking+duration s d).units*1 ∧ (b.locking+duration s d).units*1 ≤ _ at fit
  have low : 0 ≤ (b.locking+duration s d).units := by
    have plus := Int.add_nonneg h.1 pos
    change 0 ≤ (round (b.locking.units+(duration s d).units) 1).units
    rw [round_value,if_neg (by omega)];omega
  simp only [Cool,Micro.fine,scale,Nat.reducePow] at h clock fit ⊢;omega

private theorem moved (b : Body) (ok : Cool b.locking k ∨ b.resets.val+1 < 15) (small : k ≤ 6) :
    Cool b.moved.resetDelay.locking k := by
  unfold Body.resetDelay;split
  · exact cold k small
  · rename_i cap
    rcases ok with yes|quiet
    · exact yes
    · simp only [Body.moved,FirstLock.cap] at cap;omega

-- If the timer might already be hot, no reset-consuming tap has
-- succeeded. One unaccelerated airborne segment can then reach but not
-- overshoot the first available support.
private def Segment (w : World) (one : Bool) (top : Int) (dt : Scalar) (force : Bool) (k : Nat)
    (b : Body) (d : Scalar) :=
  ((top < signed b.pose.y ∧ top < signed b.low) ∨
    (signed b.pose.y ≤ top ∧ b.resets = 0 ∧ force = false)) ∧
  ((Cool b.locking k ∧ Cool (b.locking+dt) k) ∨
    (Idle one b ∧ top < signed b.pose.y ∧ (grounded w.board b.pose ∨ d ≤ 1)))

private def After (one : Bool) (top : Int) (k : Nat) (s : State) :=
  (signed s.body.pose.y ≤ top ∧ s.locked = false) ∨
  (top < signed s.body.pose.y ∧ top < signed s.body.low ∧ (s.locked = false → Ready one s.body k))

private theorem stationary {d : Scalar} {force : Bool} (h : Segment w one top dt force k s.body d)
    (live : s.locked = false) : After one top k s := by
  rcases h with ⟨⟨high,low⟩|⟨low,_⟩,cold|idle⟩
  · exact .inr ⟨high,low,fun _ => .inl cold.1⟩
  · exact .inr ⟨high,low,fun _ => .inr idle.1⟩
  · exact .inl ⟨low,live⟩
  · exact .inl ⟨low,live⟩

private theorem contact {d : Scalar} {force : Bool} (h : Segment w one top dt force k s.body d)
    (v : Active w s.body) (ground : grounded w.board s.body.pose) (live : s.locked = false)
    (positive : ¬d ≤ 0) (n : Nat) : After one top k (descend w dt force (n+1) d s) := by
  let b := {s.body with locking:=s.body.locking+dt}
  have stop : slam w 41 b = b := by rw [slam,supported w b v.good ground 1]
  rw [descend,if_neg positive];dsimp only;rw [supported w s.body v.good ground];dsimp only
  rcases h with ⟨⟨high,low⟩|⟨under,reset,off⟩,pressure⟩
  · split
    · right;simp [lock,stop,high,low]
    · right;refine ⟨high,low,fun _ => ?_⟩
      rcases pressure with cold|idle
      · exact .inl cold.2
      · exact .inr idle.1
  · have below : ¬s.body.locking+dt > 30 := by
      rcases pressure with ⟨_,safe⟩|idle
      · change ¬ (30:Scalar).units < (s.body.locking+dt).units
        rw [show (30:Scalar).units = 30*(scale:Int) by decide]
        simp only [Cool,scale,Nat.reducePow] at safe ⊢;omega
      · have := idle.2.1;omega
    simp only [decide_eq_false below,off,reset,Bool.false_or,show (0:Fin 16).val = 0 from rfl,
      decide_eq_false (by decide : ¬(0:Nat) ≥ 15),Bool.false_eq_true,if_false]
    left;exact ⟨under,live⟩

private theorem fall {d : Scalar} (vb : Active w b) (vc : Active w c)
    (hit : fallStep w b d = some c)
    (whereTo : (d ≠ 1 ∧ c.pose = b.pose) ∨ (c.pose = b.pose.move 0 (-1) ∧ c.pose.y ≠ b.pose.y))
    (old : (top < signed b.pose.y ∧ top < signed b.low) ∨
      (signed b.pose.y ≤ top ∧ b.resets = 0)) :
    (top < signed c.pose.y ∧ top < signed c.low) ∨ (signed c.pose.y ≤ top ∧ c.resets = 0) := by
  have down : signed c.pose.y ≤ signed b.pose.y := by
    rcases whereTo with ⟨_,same⟩|⟨pos,_⟩
    · rw [same];omega
    · have below := (row_below b.pose (clear_y _ _ vb.1).1).1
      rw [pos]
      simp only [Pose.row,Pose.move,Pose.make] at below ⊢;omega
  obtain ⟨_,⟨_,low,_,reset⟩|⟨ge,low,_,reset⟩⟩ := Natural.Power.record vc hit
  · rw [low,reset];omega
  · rw [low,reset];rcases old with high|⟨_,zero⟩
    · exact .inl ⟨by omega,by omega⟩
    · exact .inr ⟨by omega,zero⟩

private theorem segment {d : Scalar} {force : Bool} (v : Active w s.body) (live : s.locked = false)
    (h : Segment w one top dt force k s.body d) (forceAt : force → grounded w.board s.body.pose)
    (n : Nat) : After one top k (descend w dt force n d s) := by
  induction n generalizing d s with
  | zero => exact stationary h live
  | succ n ih =>
    by_cases stopped : d ≤ 0
    · rw [descend,if_pos stopped];exact stationary h live
    cases ground : grounded w.board s.body.pose with
    | true => exact contact h v ground live stopped n
    | false =>
      have un : force = false := (Bool.eq_false_iff ..).mpr (by intro pos;rw [forceAt pos] at ground;cases ground)
      let step := if d < 1 then d else (1:Scalar)
      have dist : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · rename_i small;exact ⟨Int.lt_of_not_ge stopped,Int.le_of_lt small⟩
        · decide
      obtain ⟨c,hit,valid,_,loc⟩ := clear_step v ground step dist.1 dist.2
      have old := h.1.imp_right (fun r => And.intro r.1 r.2.1)
      have zone := fall v valid hit loc old
      let q := {s with body:=Timed.erased s.body c}
      have post : Active w q.body := by dsimp only [q,Timed.erased];split <;> exact valid
      have position : (top < signed q.body.pose.y ∧ top < signed q.body.low) ∨
          (signed q.body.pose.y ≤ top ∧ q.body.resets = 0 ∧ force = false) := by
        dsimp only [q,Timed.erased];split <;> exact zone.imp_right (fun p => ⟨p.1,p.2,un⟩)
      rw [descend,if_neg stopped];dsimp only;rw [hit]
      change After one top k (descend w dt force n (d-step) q)
      rcases h.2 with cool|⟨idle,_,slow⟩
      · have timer : q.body.locking = s.body.locking := by
          dsimp only [q,Timed.erased];split <;> exact (Natural.Power.record valid hit).1
        exact ih post live ⟨position,.inl (by rw [timer];exact cool)⟩ (by simp [un])
      · have short : d ≤ 1 := slow.resolve_left (by simp [ground])
        have equal : step.units = d.units := by
          change d.units ≤ (1:Scalar).units at short
          dsimp only [step];split
          · rfl
          · rename_i high;exact Int.le_antisymm (Int.not_lt.mp high) short
        have stop : d-step ≤ 0 := by
          change (round (d.units-step.units) 1).units ≤ (0:Scalar).units
          rw [equal,Int.sub_self];decide
        have result : descend w dt force n (d-step) q = q := by
          cases n with
          | zero => rfl
          | succ n => rw [descend,if_pos stop]
        rw [result]
        rcases position with ⟨high,low⟩|under
        · right;refine ⟨high,low,fun _ => Or.inr ?_⟩
          have off : Idle one c := by
            rcases (Natural.Power.record valid hit).2 with ⟨_,_,t,r⟩|⟨_,_,t,r⟩ <;>
              rw [Idle,t,r] <;> first | exact idle | exact ⟨idle.1,by decide⟩
          dsimp only [q,Timed.erased];split <;> exact off
        · left;exact ⟨under.1,live⟩

private theorem waited (valid : Active w s.body) (active : s.done = false)
    (high : top < signed s.body.pose.y) (low : top < signed s.body.low)
    (align : s.now.val%5 = 0) (ok : Ready one s.body k)
    (d : Fin 10) (legal : legalCut s d) (room : d.val+1 ≤ k)
    (slow : one → s.body.turns.val ≤ 30 → fallDistance w s (duration s d) false ≤ 1) :
    After one top (k-(d.val+1)) (gravity w s d) := by
  let force := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  have guard : Segment w one top (duration s d) force (k-(d.val+1)) s.body
      (fallDistance w s (duration s d) force) := by
    refine ⟨.inl ⟨high,low⟩,?_⟩
    rcases ok with cold|quiet
    · exact .inl ⟨cold.later (by omega),cold.spend d room align⟩
    · right;refine ⟨quiet,high,?_⟩
      cases h : force
      · exact .inr (slow quiet.1 quiet.2.1)
      · exact .inl ((Bool.and_eq_true ..).mp h).2
  have on : next.locked = false := by simp [State.done] at active;exact active.1
  have hit := segment (s:=next) valid on guard (fun yes => ((Bool.and_eq_true ..).mp yes).2) 41
  simp only [gravity,active,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split <;> exact hit

private theorem descend_held (w : World) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) (s : State) :
    (descend w dt force n d s).held = s.held := by
  induction n generalizing s d with
  | zero => rfl
  | succ n ih =>
    rw [descend];split
    · rfl
    · dsimp only
      cases fallStep w s.body (if d < 1 then d else 1) with
      | none => dsimp only;split <;> rfl
      | some c => dsimp only;rw [ih]

theorem gravity_held (w : World) (s : State) (d : Fin 10) :
    (gravity w s d).held = s.held := by
  simp only [gravity];split
  · rfl
  · split <;> simp only [descend_held]

theorem held_forever (w : World) (s : State) (l : List Action) (held : s.held) :
    (play w s l).held := by
  induction l generalizing s with
  | nil => exact held
  | cons a _ ih =>
    apply ih ((motion w).step s a)
    cases a with
    | wait d => exact (gravity_held w s d).trans held
    | release k =>
      cases k <;> try exact held
      simp only [motion,Motion.step];split <;> exact held
    | press k =>
      simp only [motion,Motion.step,press];split
      · exact held
      · cases k <;> simp only [shift,rotate,swap,lock,held,if_true] <;> repeat' first | exact held | rfl | split

-- A local inequality between the two vertex labels. Only downward
-- gravity rows cost anything; a kick, in either direction, is free.
def fee (s q : State) : Action → Int
  | .wait _ => signed s.body.pose.y - signed q.body.pose.y
  | _ => 0

structure Arc (g : Suffix.Stage) (s q : State) (a : Action) : Prop where
  high : g.high q.target ≤ g.high s.target
  steps : (g.steps s.target:Int) ≤ g.steps q.target + fee s q a

-- This is a local check: no invocation quantifies over a suffix.
-- For one=false the unaccelerated distance is not constrained at all.
structure Corridor (u : Agenda.Window) (inside : State → Bool) (one : Bool) (g : Suffix.Stage) : Prop where
  still : ∀ s, inside s → u.world.instant s = false
  start : ∀ s, inside s → 0 < g.steps s.target → g.high s.target < signed s.body.pose.y
  arc : ∀ s, inside s → Active u.world s.body → 0 < g.steps s.target → s.done = false →
    0 < s.safe.val → ∀ a, let q := (motion u.world).step s a
    q.held = s.held → Arc g s q a
  slow : one → ∀ s, inside s → s.body.turns.val ≤ 30 →
    ∀ d, legalCut s d → fallDistance u.world s (duration s d) false ≤ 1
  direct : ∀ s, inside s → Active u.world s.body → 0 < g.steps s.target → s.done = false →
    ∀ d, legalCut s d → let q := gravity u.world s d
    q.locked → u.goals q.target.key → signed q.body.pose.y ≤ g.high q.target ∧ g.steps q.target = 0

-- Stop at the first zero-cost vertex. A full-budget witness may
-- arrive already locked. On the early branch it must arrive live.
inductive Road (w : World) (inside : State → Bool) (g : Suffix.Stage) :
    State → List Action → Prop
  | hit {s : State} (v : Active w s.body) (near : g.steps s.target = 0) : Road w inside g s []
  | more {s : State} {a : Action} {l : List Action} (mem : inside s) (v : Active w s.body)
      (high : 0 < g.steps s.target) (live : s.done = false)
      (safe : 0 < s.safe.val) (same : ((motion w).step s a).held = s.held)
      (tail : Road w inside g ((motion w).step s a) l) : Road w inside g s (a::l)

-- A hot timer may be harmless until the first successful movement.
-- Failed inputs, Soft and releases keep this extra certificate intact.
private theorem tap {pending : Body → Nat → Prop}
    (spare : ∀ b k, pending b k → b.resets.val+1 < 15)
    (key : Key) (live : s.done = false) (safe : 0 < s.safe.val)
    (still : w.instant s = false) (same : (press w s key).held = s.held)
    (low : top < signed s.body.low) (ok : Ready one s.body k ∨ pending s.body k) (small : k ≤ 6) :
    top < signed (press w s key).body.low ∧
      (Ready one (press w s key).body k ∨ pending (press w s key).body k) := by
  let safeAt (b : Body) := top < signed b.low ∧ (Ready one b k ∨ pending b k)
  have rest : safeAt s.body := ⟨low,ok⟩
  have move (x : Body) (a : x.low = s.body.low) (b : x.resets = s.body.moved.resets)
      (c : x.locking = s.body.moved.locking) :
      safeAt x.resetDelay := by
    have t := moved s.body (k:=k) (by
      rcases ok with (cool|idle)|room
      · exact .inl cool
      · exact .inr idle.2.2
      · exact .inr (spare _ _ room)) small
    unfold Body.resetDelay at t ⊢;rw [b];split <;> rename_i e
    · rw [if_pos e] at t;exact ⟨by dsimp only;rw [a];exact low,.inl (.inl t)⟩
    · rw [if_neg e] at t;exact ⟨by rw [a];exact low,.inl (.inl (by rw [c];exact t))⟩
  have side (dx : Int) : safeAt (shift w s dx).body := by
    simp only [shift,still,Bool.false_eq_true,if_false];split
    · exact rest
    · exact move _ rfl rfl rfl
  have turn (r : Rotation) : safeAt (rotate w s r).body := by
    simp only [rotate];split
    · exact rest
    · simp only [Body.turn];exact move _ rfl rfl rfl
  simp only [press,live,Bool.false_eq_true,if_false] at same ⊢
  cases key with
  | left | right => exact side _
  | cw | ccw | half => exact turn _
  | soft => exact rest
  | drop => simpa only [if_pos safe] using rest
  | hold =>
    change (swap w s).held = s.held at same
    change safeAt (swap w s).body
    simp only [swap] at same ⊢;split
    · exact rest
    · rename_i unused;split
      · exact rest
      · rename_i p e;simp [unused,e] at same

variable {u : Agenda.Window} {inside : State → Bool} {t cut : Nat} {l : List Action} {g : Suffix.Stage}

-- A covered trajectory that ends on the same Hold branch has not
-- swapped, since a successful Hold is irreversible. The dynamic high
-- of the successor, never higher than that of the source, can be used
-- throughout each individual descent.
theorem before_with (ctx : Corridor u inside one g) (pending : Body → Nat → Prop)
    (spare : ∀ b k, pending b k → b.resets.val+1 < 15)
    (flight : ∀ s, inside s → Active u.world s.body → s.done = false →
      ∀ k, pending s.body k → ∀ d, legalCut s d → d.val+1 ≤ k →
        let q := gravity u.world s d
        q.locked = false ∧ pending q.body (k-(d.val+1)) ∧
          min (signed s.body.low) (signed q.body.pose.y) ≤ signed q.body.low)
    (cover : ∀ x, u.reached x → x.done = false → here x ≤ cut → inside x)
    (aligned : u.root.1.now.val%5 = 0) (reach : u.reached s) (live : s.done = false)
    (valid : Active u.world s.body) (goal : (play u.world s l).held = s.held)
    (win : u.Win s l t) (endOK : t ≤ cut) (safe : cut-here s < s.safe.val)
    (early : Bool) (above : early → 0 < g.steps s.target →
      g.high s.target < signed s.body.low ∧ (Ready one s.body (cut-here s) ∨ pending s.body (cut-here s))) :
    ∃ pre tail, l = pre++tail ∧ Road u.world inside g s pre ∧
      here (play u.world s pre) ≤ t ∧ (early → here (play u.world s pre) < t) := by
  induction l generalizing s with
  | nil =>
    have locked : s.locked = true := win.1
    simp [State.done,locked] at live
  | cons a l ih =>
    have start := win.after
    have strict : here s < t := by
      apply Nat.lt_of_le_of_ne start;intro eq
      have zero := (show u.Win s (a::l) (here s) by rwa [eq]).same_time_safe live
      omega
    by_cases high : 0 < g.steps s.target
    · let q := (motion u.world).step s a
      have child : u.Win q l t := win
      have time : here q ≤ t := child.after
      have mem := cover _ reach live (by omega)
      have still := ctx.still s mem
      have next : Active u.world q.body := (path u.world s [a] valid).1
      have guard : cut-here q < q.safe.val := by
        have decay : here s + s.safe.val ≤ here q + q.safe.val := Suffix.safety u.world s [a]
        omega
      have kept : q.held = s.held := by
        cases eq : s.held with
        | false =>
          apply Bool.eq_false_iff.mpr;intro h
          have yes : (play u.world q l).held := held_forever u.world q l h
          change (play u.world q l).held = s.held at goal
          rw [goal,eq] at yes;cases yes
        | true => exact held_forever u.world s [a] eq
      have pos : 0 < s.safe.val := by omega
      have arc : Arc g s q a := ctx.arc s mem valid high live pos a kept
      have pressure := fun yes => above yes high
      have paid : q.done → q.locked ∧ u.goals q.target.key := by
        intro done;unfold Agenda.Window.Win play at child;rw [Dominance.stopped _ _ _ done] at child
        exact ⟨child.1,child.2.1⟩
      have rule : (q.done → g.steps q.target = 0 ∧ ¬early) ∧
          (early → 0 < g.steps q.target → g.high q.target < signed q.body.low ∧
            (Ready one q.body (cut-here q) ∨ pending q.body (cut-here q))) := by
        have noop (e : q = s) : (q.done → g.steps q.target = 0 ∧ ¬early) ∧
            (early → 0 < g.steps q.target → g.high q.target < signed q.body.low ∧
              (Ready one q.body (cut-here q) ∨ pending q.body (cut-here q))) := by
          rw [e];exact ⟨fun yes => False.elim (by rw [live] at yes;cases yes),fun yes _ => pressure yes⟩
        cases a with
        | press key =>
          refine ⟨fun done => False.elim ?_,fun yes _ => ?_⟩
          · have := (Timed.press_safety u.world s live key).2 (paid done).1;omega
          · obtain ⟨low,ok⟩ := pressure yes
            have stamp : here q = here s := by simp only [q,motion,Motion.step,here,press_clock]
            rw [stamp]
            exact tap spare key live pos still kept (Int.lt_of_le_of_lt arc.high low) ok (by omega)
        | release key =>
          cases key <;> try exact noop rfl
          dsimp only [q,motion,Motion.step];rw [if_neg (by simp [live])]
          exact ⟨fun h => False.elim (by change s.done = true at h;rw [live] at h;cases h),
            fun h _ => pressure h⟩
        | wait d =>
          cases legal : legalCut s d with
          | false => exact noop (by simp [q,motion,Motion.step,gravity,legal])
          | true =>
            have stamp : here q = here s+d.val+1 := by
              simp only [q,motion,Motion.step,here,gravity_clock _ _ _ live legal,endTick];omega
            have cross (yes : early) : After one (g.high q.target) (cut-here q) q ∨
                (q.locked = false ∧ g.high q.target < signed q.body.low ∧ pending q.body (cut-here q)) := by
              obtain ⟨low,ok⟩ := pressure yes
              rw [show cut-here q = cut-here s-(d.val+1) by omega]
              rcases ok with ok|air
              · exact .inl (waited valid live (Int.lt_of_le_of_lt arc.high (ctx.start _ mem high))
                  (Int.lt_of_le_of_lt arc.high low) (Agenda.aligned aligned reach) ok d legal (by omega)
                  (fun flag few => ctx.slow flag s mem few d legal))
              · obtain ⟨on,next,bound⟩ := flight s mem valid live _ air d legal (by omega)
                change min (signed s.body.low) (signed q.body.pose.y) ≤ signed q.body.low at bound
                by_cases under : signed q.body.pose.y ≤ g.high q.target
                · exact .inl (.inl ⟨under,on⟩)
                · have := arc.high;exact .inr ⟨on,by omega,next⟩
            have direct (done : q.done) : signed q.body.pose.y ≤ g.high q.target ∧ g.steps q.target = 0 :=
              ctx.direct _ mem valid high live d legal (paid done).1 (paid done).2
            constructor
            · intro done
              refine ⟨(direct done).2,fun yes => ?_⟩
              rcases cross yes with (⟨_,no⟩|⟨over,_⟩)|⟨no,_⟩
              · exact Bool.noConfusion (no.symm.trans (paid done).1)
              · exact Int.not_lt.mpr (direct done).1 over
              · exact Bool.noConfusion (no.symm.trans (paid done).1)
            · intro yes more
              have on : q.done = false := by
                apply Bool.eq_false_iff.mpr;intro done;have := (direct done).2;omega
              have locked : q.locked = false := by simp [State.done] at on;exact on.1
              rcases cross yes with (⟨under,_⟩|⟨_,low,after⟩)|⟨_,low,air⟩
              · exact False.elim (Int.not_lt.mpr under (ctx.start _ (cover q (reach.extend [.wait d]) on
                  (by omega)) more))
              · exact ⟨low,.inl (after locked)⟩
              · exact ⟨low,.inr air⟩
      cases on : q.done with
      | true =>
        obtain ⟨zero,no⟩ := rule.1 on
        exact ⟨[a],l,rfl,.more mem valid high live pos kept (.hit next zero),time,
          fun yes => False.elim (no yes)⟩
      | false =>
        by_cases more : 0 < g.steps q.target
        · obtain ⟨xs,rest,eq,road,limit,earlier⟩ := ih (s:=q) (reach.extend [a]) on next
            (goal.trans kept.symm) child guard rule.2
          exact ⟨a::xs,rest,by rw [eq];rfl,.more mem valid high live pos kept road,limit,earlier⟩
        · have beforeEnd : here q < t := by
            apply Nat.lt_of_le_of_ne time;intro eq
            have zero := (show u.Win q l (here q) by rwa [eq]).same_time_safe on
            omega
          have zero : g.steps q.target = 0 := by omega
          exact ⟨[a],l,rfl,.more mem valid high live pos kept (.hit next zero),time,fun _ => beforeEnd⟩
    · exact ⟨[],a::l,rfl,.hit valid (by omega),start,fun _ => strict⟩

theorem before (ctx : Corridor u inside one g)
    (cover : ∀ x, u.reached x → x.done = false → here x ≤ cut → inside x)
    (aligned : u.root.1.now.val%5 = 0) (reach : u.reached s) (live : s.done = false)
    (valid : Active u.world s.body) (goal : (play u.world s l).held = s.held)
    (win : u.Win s l t) (endOK : t ≤ cut) (safe : cut-here s < s.safe.val)
    (early : Bool) (above : early → 0 < g.steps s.target →
      g.high s.target < signed s.body.low ∧ Ready one s.body (cut-here s)) :
    ∃ pre tail, l = pre++tail ∧ Road u.world inside g s pre ∧
      here (play u.world s pre) ≤ t ∧ (early → here (play u.world s pre) < t) :=
  before_with ctx (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim)
    cover aligned reach live valid goal win endOK safe early (fun h pos => (above h pos).imp_right Or.inl)

-- A branch with no possible expiry can only lock at saturation. This
-- includes a replacement even when the incoming piece has a hot timer.
namespace Embargo

private def Paid (w : World) (s : State) :=
  grounded w.board s.body.pose ∧ s.body.resets.val = 15

private def Budget (w : World) (s : State) (k : Nat) :=
  if s.locked then Paid w s else Cool s.body.locking k

private theorem slam_time (w : World) (b : Body) (n : Nat) :
    (slam w n b).locking = b.locking := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [slam]
    cases hit : fallStep w b 1 with
    | none => rfl
    | some c =>
      rw [ih]
      unfold fallStep at hit
      cases e : fallMotion w b.pose b.y 1 with
      | none => rw [e] at hit;cases hit
      | some z =>
        rw [e] at hit
        obtain ⟨p,y⟩ := z
        have eq : b.recordFall p y = c := Option.some.inj hit
        rw [← eq];unfold Body.recordFall;split <;> rfl

private theorem button (key : Key) (on : s.done = false) (safe : 0 < s.safe.val)
    {branch : Bool} (start : s.held = branch → Cool s.body.locking k)
    (short : k ≤ 6) (same : (press w s key).held = branch) :
    Cool (press w s key).body.locking k := by
  have move (b : Body) (time : b.locking = s.body.locking) (eq : s.held = branch) :
      Cool b.resetDelay.locking k := by
    unfold Body.resetDelay;split
    · exact cold k short
    · rw [time];exact start eq
  have side (dx : Int) (eq : (shift w s dx).held = branch) :
      Cool (shift w s dx).body.locking k := by
    simp only [shift] at eq ⊢
    split at eq <;> rename_i side
    · rw [if_pos side];exact start eq
    · rw [if_neg side]
      apply move _ _ eq;split
      · exact slam_time ..
      · rfl
  have turn (d : Rotation) (eq : (rotate w s d).held = branch) :
      Cool (rotate w s d).body.locking k := by
    simp only [rotate] at eq ⊢
    cases e : FirstLock.turn w.board s.body.pose d s.body.lowerKick <;> rw [e] at eq
    · exact start eq
    · simp only [Body.turn];exact move _ rfl eq
  simp only [press,on,Bool.false_eq_true,if_false] at same ⊢
  cases key with
  | left | right => exact side _ same
  | cw | half | ccw => exact turn _ same
  | soft => exact start same
  | drop => rw [if_pos safe] at same ⊢;exact start same
  | hold =>
    simp only [swap] at same ⊢
    split at same <;> rename_i used
    · rw [if_pos used];exact start same
    · rw [if_neg used]
      cases e : w.replacement.bind (fun x => spawn w.board x w.lastClear) with
      | none => rw [e] at same;exact start same
      | some p =>
        dsimp only
        split
        · rw [slam_time];exact cold k short
        · exact cold k short

private theorem descent (valid : Active w s.body) (on : s.locked = false)
    (before : Cool s.body.locking k) (after : Cool (s.body.locking+dt) k)
    (forced : Bool) (force : forced → Paid w s) (n : Nat) (d : Scalar) :
    Budget w (descend w dt forced n d s) k := by
  have unchanged : Budget w s k := by rwa [Budget,on,if_neg (by decide : ¬false = true)]
  induction n generalizing s d with
  | zero => exact unchanged
  | succ n ih =>
    rw [descend];split
    · exact unchanged
    · rename_i pos;dsimp only
      cases floor : grounded w.board s.body.pose with
      | true =>
        let b := {s.body with locking:=s.body.locking+dt}
        have stop : slam w 41 b = b := by rw [slam,supported w b valid.good floor]
        have no : ¬s.body.locking+dt > 30 := by
          change ¬ (30:Scalar).units < (s.body.locking+dt).units
          rw [show (30:Scalar).units = 30*(scale:Int) by decide]
          simp only [Cool,scale,Nat.reducePow] at after ⊢;omega
        rw [supported w s.body valid.good floor];dsimp only;split
        · rename_i hit
          simp only [decide_eq_false no,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at hit
          have cap : s.body.resets.val = 15 :=
            hit.elim (fun yes => (force yes).2) (fun h => by omega)
          simp only [Budget,lock,if_true,Paid,stop]
          exact ⟨floor,cap⟩
        · simp only [Budget,on,Bool.false_eq_true,if_false];exact after
      | false =>
        let step := if d < 1 then d else (1:Scalar)
        have dist : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · rename_i lt;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt lt⟩
          · decide
        obtain ⟨c,hit,active,_⟩ := clear_step valid floor step dist.1 dist.2
        let q := {s with body:=Timed.erased s.body c}
        have good : Active w q.body := by dsimp only [q,Timed.erased];split <;> exact active
        have same : q.body.locking = s.body.locking := by
          dsimp only [q,Timed.erased];split <;> exact (Natural.Power.record active hit).1
        rw [hit]
        apply ih (s:=q) good on (by rwa [same]) (by rwa [same])
        · exact fun h => False.elim (by have g := (force h).1;rw [floor] at g;cases g)
        · simp [Budget,q,on,show (Timed.erased s.body c).locking = s.body.locking from same,before]

private theorem waited_cold (valid : Active w s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (start : Cool s.body.locking k)
    (d : Fin 10) (ok : legalCut s d) (time : d.val+1 ≤ k) :
    Budget w (gravity w s d) (k-(d.val+1)) := by
  let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let force := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  have paid (h : force) : Paid w next := by
    obtain ⟨high,support⟩ := (Bool.and_eq_true ..).mp h
    have := of_decide_eq_true high
    exact ⟨support,show s.body.resets.val = 15 by omega⟩
  have live : s.locked = false := by simp [State.done] at on;exact on.1
  have step := descent (s:=next) valid live (start.later (by omega))
    (start.spend d time aligned) force paid 41 (fallDistance w s (duration s d) force)
  simp only [gravity,on,ok,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split <;> exact step

private theorem budget (valid : Active w s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (endOK : here (play w s l) ≤ cut)
    (safe : cut-here s < s.safe.val)
    (start : s.held = (play w s l).held → Cool s.body.locking (cut-here s)) :
    Budget w (play w s l) (cut-here (play w s l)) := by
  induction l generalizing s with
  | nil =>
    have off : s.locked = false := by simp [State.done] at on;exact on.1
    change Budget w s (cut-here s)
    rw [Budget,if_neg (by simp [off])]
    exact start rfl
  | cons a l ih =>
    let q := (motion w).step s a
    let branch := (play w q l).held
    have time : here q ≤ cut := Nat.le_trans (Agenda.lower w q l) endOK
    have guard : cut-here q < q.safe.val := by
      have decay : here s + s.safe.val ≤ here q + q.safe.val := Suffix.safety w s [a]
      omega
    have live : s.locked = false := by simp [State.done] at on;exact on.1
    have step : q.now.val%5 = 0 ∧ (q.held = branch → Budget w q (cut-here q)) := by
      have rest (h : q = s) : q.now.val%5 = 0 ∧ (q.held = branch → Budget w q (cut-here q)) := by
        rw [h];simp only [Budget,live,Bool.false_eq_true,if_false];exact ⟨aligned,start⟩
      cases a with
      | press key =>
        have stamp : q.now = s.now := press_clock ..
        have unlocked : q.locked = false :=
          Bool.eq_false_iff.mpr (fun h => by have := (Timed.press_safety w s on key).2 h;omega)
        rw [stamp]
        refine ⟨aligned,fun eq => ?_⟩
        rw [Budget,if_neg (by simp [unlocked]),show here q = here s by simp [here,stamp]]
        exact button key on (by omega) start (by omega) eq
      | release key =>
        cases key <;> try exact rest rfl
        simp only [q,motion,Motion.step,on,live,Budget,Bool.false_eq_true,if_false]
        exact ⟨aligned,start⟩
      | wait d =>
        cases ok : legalCut s d with
        | false => exact rest (by simp [q,motion,Motion.step,gravity,ok])
        | true =>
          have clock : q.now.val = endTick s d := gravity_clock _ _ _ on ok
          have stamp : here q = here s + (d.val+1) := by simp only [here,clock,endTick];omega
          refine ⟨by rw [clock,endTick];omega,fun eq => ?_⟩
          rw [show cut-here q = cut-here s-(d.val+1) by omega]
          exact waited_cold valid on aligned (start ((gravity_held w s d).symm.trans eq)) d ok (by omega)
    change Budget w (play w q l) (cut-here (play w q l))
    cases done : q.done with
    | true =>
      have stop : play w q l = q := Dominance.stopped w q l done
      rw [stop];exact step.2 (congrArg State.held stop.symm)
    | false =>
      have off : q.locked = false := by simp [State.done] at done;exact done.1
      apply ih (s:=q) (path w s [a] valid).1 done step.1 endOK guard
      intro same
      have next := step.2 same
      rwa [Budget,if_neg (by simp [off])] at next

theorem pressure (valid : Active w s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (endOK : here (play w s l) ≤ cut)
    (safe : cut-here s < s.safe.val) (locked : (play w s l).locked)
    (start : s.held = (play w s l).held → Cool s.body.locking (cut-here s)) :
    grounded w.board (play w s l).body.pose ∧ (play w s l).body.resets.val = 15 := by
  have paid := budget valid on aligned endOK safe start
  rwa [Budget,if_pos locked] at paid

-- A boosted crossing must fit on one side of the frame boundary. If
-- it spends no delay, take its duration out of the timer budget, even
-- when a prefix of taps and waits preceded it. A cold remainder then
-- needs a saturated lock, not a coast on the incoming timer.
theorem crossing (pre tail : List Action) (d : Fin 10) (valid : Active u.world s.body)
    (on : s.done = false) (aligned : s.now.val%5 = 0) (safe : cut-here s < s.safe.val)
    (pos : 0 ≤ s.body.locking.units) (endOK : t ≤ cut) :
    let x := play u.world s pre
    let q := gravity u.world x d
    let left := cut-here s
    let first := min left (10-here s%10)
    x.done = false → legalCut x d → u.Win q tail t →
    d.val+1 ≤ max first (left-first) ∧
    (q.done = false → q.body.locking = x.body.locking →
      d.val+1 < left ∧
      (s.body.locking + int ((left-(d.val+1)):Nat) / 10 + frac 1 1000000 < 30 →
        grounded u.world.board (play u.world q tail).body.pose ∧
        (play u.world q tail).body.resets.val = 15)) := by
  intro x q left first live legal win
  have lower : here s ≤ here x := Agenda.lower u.world s pre
  have clock : q.now.val = endTick x d := gravity_clock _ _ _ live legal
  have stamp : here q = here x + (d.val+1) := by simp only [here,clock,endTick];omega
  have limit := win.after
  have span := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  have before : here x + (d.val+1) ≤ (here x/10+1)*10 := by
    simp only [here,endTick] at span ⊢;omega
  have decay : here s + s.safe.val ≤ here x + x.safe.val := Suffix.safety u.world s pre
  have next : here x + x.safe.val ≤ here q + q.safe.val := Suffix.safety u.world x [.wait d]
  constructor
  · dsimp only [first,left];omega
  intro active unchanged
  have later : here q < t := by
    apply Nat.lt_of_le_of_ne limit
    intro eq
    have drop := (show u.Win q tail (here q) by rwa [eq]).same_time_safe active
    omega
  refine ⟨by dsimp only [left];omega,?_⟩
  intro cold
  have ready' : Ready false s.body (left-(d.val+1)) :=
    ready (one:=false) (b:=s.body) (k:=left-(d.val+1)) (.inl cold) pos
      (by dsimp only [left];omega)
  have cool := ready'.resolve_right (by simp [Idle])
  have timer := budget (w:=u.world) (s:=s) (l:=pre) (cut:=cut-(d.val+1))
    valid on aligned (by change here x ≤ _;omega) (by omega) (fun _ => by
      rw [show cut-(d.val+1)-here s = left-(d.val+1) by dsimp only [left];omega];exact cool)
  have off : x.locked = false := by simp [State.done] at live;exact live.1
  change Budget u.world x (cut-(d.val+1)-here x) at timer
  rw [Budget,if_neg (by simp [off])] at timer
  have good : Active u.world q.body :=
    (path u.world x [.wait d] (path u.world s pre valid).1).1
  exact pressure good active (by rw [clock,endTick];omega)
    (Nat.le_trans (Nat.le_of_eq win.2.2) endOK) (by omega) win.1 (fun _ => by
      rw [unchanged,show cut-here q = cut-(d.val+1)-here x by omega];exact timer)

end Embargo

end FirstLock.Approach
