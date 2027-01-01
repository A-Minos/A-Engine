import Inherited
import Approach
import Overrun

/- A fall can erase the local counters without cooling the timer. Until
   the next positive wait, retaining that timer leaves only the soft flag
   free. A lock on the last embargoed beat must pay for one of two cases. -/
namespace FirstLock.Coast
open Agenda Dominance TurnTravel

variable {w : World} {s : State} {l : List Action}

def cooled (s : State) := {s with body:={s.body with locking:=0}}

-- A shift slams before resetDelay. Clearing the clock commutes even
-- with a slam that crosses a new low, and with a newly spawned Hold.
private theorem slam_zero (w : World) (n : Nat) (b : Body) :
    slam w n {b with locking:=0} = {slam w n b with locking:=0} := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have step : fallStep w {b with locking:=0} 1 =
        (fallStep w b 1).map (fun c => {c with locking:=0}) := by
      simp only [fallStep]
      cases fallMotion w b.pose b.y 1 with
      | none => rfl
      | some pair => simp only [Option.map,Body.recordFall];split <;> rfl
    rw [slam,step,slam]
    cases fallStep w b 1 with
    | none => rfl
    | some c => exact ih c

private theorem press_zero (w : World) (s : State) (k : Key) :
    press w (cooled s) k = cooled (press w s k) := by
  have side (dx : Int) : shift w (cooled s) dx = cooled (shift w s dx) := by
    let b := {s.body.moved with spin:=Spin.plain,pose:=s.body.pose.move dx 0}
    simp only [shift,cooled,World.instant];split
    · rfl
    · change {s with body:=(if w.instant s then slam w 41 {b with locking:=0}
          else {b with locking:=0}).resetDelay} =
        cooled {s with body:=(if w.instant s then slam w 41 b else b).resetDelay}
      rw [slam_zero];split <;> unfold Body.resetDelay <;> split <;> rfl
  have turn (r : Rotation) : rotate w (cooled s) r = cooled (rotate w s r) := by
    simp only [rotate,cooled,Body.lowerKick]
    cases FirstLock.turn w.board s.body.pose r (s.body.y.isInt && decide (s.body.total.val ≤ 30)) with
    | none => rfl
    | some pair => simp only [Body.turn,Body.moved,Body.resetDelay];split <;> rfl
  simp only [press,show (cooled s).done = s.done from rfl];split
  · rfl
  · cases k with
    | left | right => exact side _
    | cw | half | ccw => exact turn _
    | soft => rfl
    | drop => simp only [lock,cooled,slam_zero];split <;> rfl
    | hold =>
      simp only [swap,show (cooled s).held = s.held from rfl,
        show w.instant (cooled s) = w.instant s from rfl];split
      · rfl
      · split
        · rfl
        · rename_i p _
          let b : Body := ⟨p,Scalar.int p.row-Scalar.frac 4 100,p.y,.plain,0,0,0,0⟩
          split
          · exact congrArg (fun x => {s with held:=true,body:=x}) (slam_zero w 41 b)
          · rfl

-- No restrictions on the initial height, handling or total kick count.
-- A wait rejected by legalCut is another zero-time action.
private theorem instant (a : Action) (same : here ((motion w).step s a) = here s)
    (live : ((motion w).step s a).done = false) :
    let q := (motion w).step s a
    q.now = s.now ∧ (motion w).step (cooled s) a = cooled q ∧
    (q.body.locking ≠ 0 → q.body.locking = s.body.locking ∧
      (s.body.resets.val+1 < 15 → q = {s with soft:=q.soft})) := by
  cases a with
  | press key => exact ⟨press_clock ..,press_zero ..,Inherited.button key live⟩
  | release key =>
    cases key <;> try exact ⟨rfl,rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩
    simp only [motion,Motion.step,show (cooled s).done = s.done from rfl]
    split <;> exact ⟨rfl,rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩
  | wait d =>
    have skip : (s.done || !legalCut s d) = true := by
      cases on : s.done
      · cases ok : legalCut s d
        · rfl
        · change here (gravity w s d) = here s at same
          simp only [here,gravity_clock w s d on ok,endTick] at same;omega
      · rfl
    have skip' : ((cooled s).done || !legalCut (cooled s) d) = true := skip
    simp [motion,Motion.step,gravity,skip,skip']

theorem same_tick (same : here (play w s l) = here s) (live : (play w s l).done = false) :
    let q := play w s l
    q.now = s.now ∧ play w (cooled s) l = cooled q ∧
    (q.body.locking ≠ 0 → q.body.locking = s.body.locking ∧
      (s.body.resets.val+1 < 15 → q = {s with soft:=q.soft})) := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ => ⟨rfl,fun _ => rfl⟩⟩
  | cons a l ih =>
    let q := (motion w).step s a
    change here (play w q l) = here s at same
    change (play w q l).done = false at live
    have on : q.done = false := by
      cases h : q.done
      · rfl
      · rw [play,stopped _ _ _ h,h] at live;cases live
    have start : here s ≤ here q := lower w s [a]
    have after := lower w q l
    obtain ⟨stamp,cool,step⟩ := instant (w:=w) (s:=s) a (show here q = here s by omega) on
    obtain ⟨clock,next,tail⟩ := ih (s:=q) (by omega) live
    refine ⟨clock.trans stamp,?_,fun nz => ?_⟩
    · change play w ((motion w).step (cooled s) a) l = _
      rw [cool];exact next
    obtain ⟨timer,kept⟩ := tail nz
    obtain ⟨first,still⟩ := step (fun zero => nz (timer.trans zero))
    refine ⟨timer.trans first,fun spare => ?_⟩
    have body : q.body = s.body := by rw [show q = {s with soft:=q.soft} from still spare]
    exact (kept (by rw [body];exact spare)).trans
      (congrArg (fun x : State => {x with soft:=(play w q l).soft}) (still spare))

-- Find the actual locking step, allowing trailing input after absorption.
private theorem final_wait {cut : Nat} (on : s.done = false)
    (endOK : here (play w s l) ≤ cut) (safe : cut-here s < s.safe.val)
    (locked : (play w s l).locked) :
    ∃ pre d tail, let x := play w s pre
      l = pre ++ .wait d :: tail ∧ x.done = false ∧ legalCut x d ∧ play w s l = gravity w x d := by
  induction l generalizing s with
  | nil =>
    have : s.locked := locked
    simp [State.done,this] at on
  | cons a l ih =>
    let q := (motion w).step s a
    change (play w q l).locked = true at locked
    change here (play w q l) ≤ cut at endOK
    cases active : q.done with
    | false =>
      have decay : here s+s.safe.val ≤ here q+q.safe.val := Suffix.safety w s [a]
      have time := lower w q l
      obtain ⟨pre,d,tail,eq,step⟩ := ih active endOK (by omega) locked
      exact ⟨a::pre,d,tail,by rw [eq];rfl,step⟩
    | true =>
      have finish : play w q l = q := stopped _ _ _ active
      rw [finish] at locked
      have pos : 0 < s.safe.val := by omega
      have off : s.locked = false := by simp [State.done] at on;exact on.1
      cases a with
      | press key => have := (Timed.press_safety w s on key).2 locked;omega
      | release key =>
        cases key <;> simp [q,motion,Motion.step,on,off] at locked
      | wait d =>
        cases ok : legalCut s d
        · simp [q,motion,Motion.step,gravity,ok,off] at locked
        · exact ⟨[],d,l,rfl,on,ok,finish⟩

-- A new low leaves resets at zero throughout this descent. With no
-- reset pressure the *rounded* sum at the blocked probe must expire.
private theorem expired (dt : Scalar) (n : Nat) (dist : Scalar) (off : s.locked = false)
    (fresh : s.body.resets = 0) (locked : (descend w dt false n dist s).locked) :
    30 < s.body.locking+dt := by
  induction n generalizing s dist with
  | zero => rw [descend,off] at locked;cases locked
  | succ n ih =>
    rw [descend] at locked;split at locked
    · rw [off] at locked;cases locked
    · dsimp only at locked
      cases hit : fallStep w s.body (if dist < 1 then dist else 1) with
      | none =>
        rw [hit] at locked;dsimp only at locked;split at locked
        · rename_i yes
          simpa [fresh] using yes
        · rw [off] at locked;cases locked
      | some b =>
        rw [hit] at locked
        let q := {s with body:=Timed.erased s.body b}
        have next : q.body.locking = s.body.locking ∧ q.body.resets = 0 := Inherited.unspent hit fresh
        rw [← next.1];exact ih (s:=q) _ off next.2 locked

-- The first branch is the cold (fresh) search obligation. Otherwise
-- the input prefix collapses to choosing soft on the original vertex.
theorem last_beat (valid : Active w s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (safe : 1 < s.safe.val) (fresh : TurnMask.Fresh s.body)
    (endOK : here (play w s l) ≤ here s+1) (locked : (play w s l).locked) :
    let z := play w s l
    (play w (cooled s) l = z ∧ grounded w.board z.body.pose ∧ z.body.resets.val = 15) ∨
    (30 < s.body.locking+duration s 0 ∧ ∃ soft, let x := {s with soft}
      legalCut x 0 ∧ z = gravity w x 0 ∧ boost x = 0) := by
  obtain ⟨pre,d,tail,split,live,ok,eq⟩ := final_wait on endOK (by omega) locked
  let x := play w s pre
  have lo : here s ≤ here x := lower w s pre
  have stamp : here (play w s l) = here x+(d.val+1) := by
    rw [eq];simp only [here,x,gravity_clock _ _ _ live ok,endTick];omega
  have zero : d = 0 := Fin.ext (show d.val = 0 by omega)
  subst d
  obtain ⟨_,cool,stay⟩ := same_tick (show here x = here s by omega) live
  have hit : (gravity w x 0).locked := eq ▸ locked
  by_cases cold : x.body.locking = 0
  · left
    have unchanged : play w (cooled s) pre = play w s pre := by
      rw [cool]
      change cooled x = x
      simp only [cooled,← cold]
    have replay : play w (cooled s) l = play w s l := by
      rw [split];unfold play at unchanged ⊢;rw [List.foldl_append,List.foldl_append,unchanged]
    refine ⟨replay,?_⟩
    rw [← replay] at endOK locked ⊢
    exact Approach.Embargo.pressure (s:=cooled s) valid on aligned endOK
      (show here s+1-here s < s.safe.val by omega) locked
      (fun _ => Approach.cold _ (show here s+1-here s ≤ 6 by omega))
  right
  have same : x = {s with soft:=x.soft} := (stay cold).2 (by rw [fresh.1];decide)
  have body : x.body = s.body := by rw [same]
  have reset : x.body.resets = 0 := body ▸ fresh.1
  have off : x.locked = false := by simp [State.done] at live;exact live.1
  let next := {x with now:=Fin.ofNat' (endTick x 0) (by decide),safe:=cap 7 (x.safe.val-1)}
  have stop : (descend w (duration x 0) false 41 (fallDistance w x (duration x 0) false) next).locked := by
    simp only [gravity,live,ok,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,
      reset,show (0:Fin 16).val = 0 from rfl,decide_eq_false (by decide : ¬(0:Nat) ≥ 15),
      Bool.false_and] at hit
    split at hit <;> exact hit
  have late : 30 < x.body.locking+duration x 0 := expired (s:=next) _ _ _ off reset stop
  refine ⟨?_,x.soft,?_,eq.trans (congrArg (fun q => gravity w q 0) same),?_⟩
  · have time : duration x 0 = duration s 0 := by rw [same];rfl
    rwa [body,time] at late
  · exact congrArg (fun q => legalCut q 0) same ▸ ok
  · simp [boost,fresh.2]

open Scalar

-- The old delay is useful only if the same tape fails to produce this
-- lock with a cleared timer. A live last beat after a new low then
-- cannot borrow even a single accelerated turn to reach the floor.
theorem clearance {peak : Scalar} (valid : Active w s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (safe : 1 < s.safe.val) (fresh : TurnMask.Fresh s.body)
    (endOK : here (play w s l) ≤ here s+1) (locked : (play w s l).locked)
    (needed : play w (cooled s) l ≠ play w s l)
    (air : 0 < Timed.clearance w 41 s.body.pose)
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak) :
    int (Timed.clearance w 41 s.body.pose) <
      faster (peak*(frac 1 10 + frac 1 (2^52))) (frac 5 100) * w.handling.sdf := by
  obtain ⟨_,soft,cut,eq,still⟩ := (last_beat valid on aligned safe fresh endOK locked).resolve_left
    (fun h => needed h.1)
  rw [eq] at locked
  have over := Overrun.of_locked (s:={s with soft}) (d:=0) valid on cut air locked
  exact SpanSpeed.coast (s:={s with soft}) finite pos high aligned cut
    (Nat.sub_eq_zero_iff_le.mp still) (room _ valid.1) over

end FirstLock.Coast
