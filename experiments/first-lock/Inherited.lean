import Lifetime
import CounterRange

/- While the original timer survives, a successful tap must leave all
   reset credits spent. After a new low not even one such tap is possible. -/
namespace FirstLock.Inherited
open Agenda Dominance TurnTravel
open CounterRange (delta)

-- Test the actual bits at every cut, including the initial snapshot.
def Unbroken (g : World) (s : State) (l : List Action) : Prop :=
  ¬∃ pre post, l = pre ++ post ∧ (play g s pre).body.locking = 0

private def Before (a b : Body) : Prop :=
  b.low = a.low ∧ ∃ n : Nat, b.turns.val = min 63 (a.turns.val+n) ∧
    b.total.val = min 31 (a.total.val+n) ∧ (b.resets.val = 15 ∨ (n = 0 ∧ b.resets = a.resets))

private abbrev Fresh (b : Body) := b.low = b.pose.y ∧ b.turns = 0 ∧ b.resets = 0

-- Require a regular height only after recording a low, never at restore.
private def History (g : World) (a b : Body) := Before a b ∨ (Fresh b ∧ Active g b)
private def Kept (g : World) (s q : State) := q.held = s.held ∧ History g s.body q.body

variable {g : World} {a b c : Body} {s q : State} {l k : List Action}

private def Same (b c : Body) :=
  b.low = c.low ∧ b.turns = c.turns ∧ b.total = c.total ∧ b.resets = c.resets

-- The instant fall happens before resetDelay in a shift. A new low
-- anywhere in it would leave zero resets and thus clear the timer.
private theorem falling {d : Scalar} (hit : fallStep g b d = some c) :
    c.locking = b.locking ∧ c.total = b.total ∧ (c.resets = 0 ∨ Same c b) := by
  unfold fallStep at hit
  cases e : fallMotion g b.pose b.y d with
  | none => rw [e] at hit;cases hit
  | some pair =>
    rw [e] at hit
    have eq : b.recordFall pair.1 pair.2 = c := Option.some.inj hit
    rw [← eq];unfold Body.recordFall;split
    · exact ⟨rfl,rfl,.inl rfl⟩
    · exact ⟨rfl,rfl,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem unspent {d : Scalar} (hit : fallStep g b d = some c) (zero : b.resets = 0) :
    (Timed.erased b c).locking = b.locking ∧ (Timed.erased b c).resets = 0 := by
  obtain ⟨timer,_,keep⟩ := falling hit
  have resets : c.resets = 0 := keep.elim id (fun h => h.2.2.2.trans zero)
  unfold Timed.erased;split <;> exact ⟨timer,resets⟩

private theorem slammed (g : World) (n : Nat) (b : Body) :
    (slam g n b).locking = b.locking ∧ ((slam g n b).resets.val = 15 → Same (slam g n b) b) := by
  induction n generalizing b with
  | zero => exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    rw [slam];cases hit : fallStep g b 1 with
    | none => exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
    | some c =>
      obtain ⟨timer,_,keep⟩ := falling hit
      refine ⟨(ih c).1.trans timer,fun full => ?_⟩
      obtain ⟨low,t,u,r⟩ := (ih c).2 full
      obtain ⟨low',t',u',r'⟩ := keep.resolve_left (by intro z;rw [r,z] at full;cases full)
      exact ⟨low.trans low',t.trans t',u.trans u',r.trans r'⟩

private theorem History.tap (h : History g a b) (i : Nat) (low : c.low = b.low)
    (turns : c.turns = cap 63 (b.turns.val+i)) (total : c.total = cap 31 (b.total.val+i))
    (resets : c.resets = b.moved.resets) (full : c.resets.val = 15) : History g a c := by
  rcases h with ⟨prev,n,t,u,_⟩|⟨⟨_,_,r⟩,_⟩
  · left;refine ⟨low.trans prev,n+i,?_,?_,.inl full⟩ <;> simp only [turns,total,cap] <;> omega
  · rw [resets,Body.moved,r] at full;cases full

private theorem paid (nz : b.resetDelay.locking ≠ 0) : b.resetDelay = b ∧ b.resets.val = 15 := by
  unfold Body.resetDelay at nz ⊢;split
  · rename_i cheap;rw [if_pos cheap] at nz;exact False.elim (nz rfl)
  · exact ⟨rfl,by omega⟩

-- A button retaining the timer can change more than the soft flag
-- only if one move reaches the reset cap.
private def Tap (g : World) (s q r : State) :=
  Kept g s r ∧ r.body.locking = q.body.locking ∧
    (q.body.resets.val+1 < 15 → r = {q with soft:=r.soft})

private theorem Kept.still (h : Kept g s q) : Tap g s q q := ⟨h,rfl,fun _ => rfl⟩

private theorem Kept.shifted (h : Kept g s q) (dx : Int) (nz : (shift g q dx).body.locking ≠ 0) :
    Tap g s q (shift g q dx) := by
  simp only [shift] at nz ⊢
  split at nz
  · rename_i blocked;rw [if_pos blocked];exact h.still
  · rename_i pass;rw [if_neg pass]
    obtain ⟨eq,full⟩ := paid nz
    rw [eq]
    let b := {q.body.moved with spin:=Spin.plain,pose:=q.body.pose.move dx 0}
    let c := if g.instant q then slam g 41 b else b
    change c.resets.val = 15 at full
    have same : c.locking = b.locking ∧ Same c b := by
      dsimp only [c] at full ⊢;split at full
      · rename_i fast;rw [if_pos fast]
        exact ⟨(slammed g 41 b).1,(slammed g 41 b).2 full⟩
      · rename_i slow;rw [if_neg slow];exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨clock,low,t,u,r⟩ := same
    refine ⟨⟨h.1,h.2.tap 0 low (Fin.ext (by rw [t];simp only [b,Body.moved,cap];omega))
      (Fin.ext (by rw [u];simp only [b,Body.moved,cap];omega)) r full⟩,clock,?_⟩
    rw [r] at full;simp only [b,Body.moved,cap] at full;omega

private theorem Kept.rotated (h : Kept g s q) (d : Rotation) (nz : (rotate g q d).body.locking ≠ 0) :
    Tap g s q (rotate g q d) := by
  unfold rotate at nz ⊢
  cases e : turn g.board q.body.pose d q.body.lowerKick with
  | none => exact h.still
  | some pair =>
    obtain ⟨p,test⟩ := pair
    rw [e] at nz
    simp only [Body.turn] at nz ⊢
    obtain ⟨eq,full⟩ := paid nz
    rw [eq];refine ⟨⟨h.1,h.2.tap 1 rfl rfl rfl rfl full⟩,rfl,?_⟩
    simp only [Body.moved,cap] at full;omega

private theorem Kept.swapped (h : Kept g s q) (live : (swap g q).done = false)
    (nz : (swap g q).body.locking ≠ 0) :
    Tap g s q (swap g q) := by
  unfold swap at live nz ⊢;split
  · exact h.still
  · rename_i first;rw [if_neg first] at nz live
    split
    · rename_i failed;rw [failed] at live;simp [State.done] at live
    · rename_i p born;rw [born] at nz
      apply False.elim;apply nz
      dsimp only;split
      · exact (slammed g 41 _).1
      · rfl

private theorem Kept.pressed (h : Kept g s q) (key : Key) (live : (press g q key).done = false)
    (nz : (press g q key).body.locking ≠ 0) : Tap g s q (press g q key) := by
  unfold press at live nz ⊢;split
  · exact h.still
  · rename_i on;rw [if_neg on] at live nz
    cases key with
    | left | right => exact h.shifted _ nz
    | cw | half | ccw => exact h.rotated _ nz
    | hold => exact h.swapped live nz
    | soft => exact ⟨h,rfl,fun _ => rfl⟩
    | drop =>
      dsimp only at live ⊢;split at live
      · rename_i safe;rw [if_pos safe];exact h.still
      · cases live

private theorem start (g : World) (s : State) : Kept g s s :=
  ⟨rfl,.inl ⟨rfl,0,by omega,by omega,.inr ⟨rfl,rfl⟩⟩⟩

theorem button (key : Key) (live : (press g s key).done = false)
    (nz : (press g s key).body.locking ≠ 0) :
    (press g s key).body.locking = s.body.locking ∧
    (s.body.resets.val+1 < 15 → press g s key = {s with soft:=(press g s key).soft}) :=
  ((start g s).pressed key live nz).2

-- Once a descent records a low, subsequent successful probes either
-- stay on that row or set the next record. Only the former can keep it.
private theorem History.fall (h : History g a b) (valid : Reach.Valid g b) {d : Scalar}
    (pos : 0 < d) (small : d ≤ 1) (hit : fallStep g b d = some c) :
    History g a c ∧ Reach.Valid g c := by
  obtain ⟨active,_⟩ := Reach.enter valid pos small hit
  refine ⟨?_,Reach.restored active.1 (Window.cell active.good).2.1⟩
  rcases (Natural.Power.record active hit).2 with ⟨_,low,t,r⟩|⟨above,low,t,r⟩
  · exact .inr ⟨⟨low,t,r⟩,active⟩
  rcases h with old|⟨⟨prev,turns,resets⟩,ready⟩
  · left;unfold Before;rw [low,t,r,(falling hit).2.1];exact old
  · refine .inr ⟨⟨?_,t.trans turns,r.trans resets⟩,active⟩
    have air : grounded g.board b.pose = false := by
      cases floor : grounded g.board b.pose
      · rfl
      · rw [supported g b ready.good floor] at hit;cases hit
    obtain ⟨x,eq,_,_,whereTo⟩ := clear_step ready air d pos small
    rw [hit] at eq;cases eq
    rcases whereTo with ⟨_,same⟩|⟨down,_⟩
    · rw [low,prev,same]
    · have next := (row_below b.pose (clear_y _ _ valid.free).1).1
      rw [prev,down] at above
      change b.pose.piece.origin - signed (b.pose.move 0 (-1)).y = b.pose.row+1 at next
      unfold Pose.row at next;omega

private theorem Kept.descended (h : Kept g s q) (valid : Reach.Valid g q.body) (dt : Scalar)
    (force : Bool) (n : Nat) (d : Scalar) (live : (descend g dt force n d q).done = false) :
    Kept g s (descend g dt force n d q) := by
  induction n generalizing q d with
  | zero => exact h
  | succ n ih =>
    rw [descend] at live ⊢;split
    · exact h
    · rename_i pos;rw [if_neg pos] at live
      dsimp only at live ⊢
      let step := if d < 1 then d else (1:Scalar)
      cases hit : fallStep g q.body step with
      | none =>
        rw [hit] at live;dsimp only at live ⊢;split at live
        · cases live
        · rename_i stay;rw [if_neg stay];exact h
      | some b =>
        have range : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
          · decide
        obtain ⟨next,ok⟩ := h.2.fall valid range.1 range.2 hit
        rw [hit] at live;dsimp only at live ⊢
        refine ih ?_ ?_ _ live
        · split <;> exact ⟨h.1,next⟩
        · split <;> exact ⟨ok.free,ok.band,ok.fresh⟩

private theorem Kept.step (h : Kept g s q) (valid : Reach.Valid g q.body) (a : Action)
    (live : ((motion g).step q a).done = false) (nz : ((motion g).step q a).body.locking ≠ 0) :
    Kept g s ((motion g).step q a) := by
  cases a with
  | press key => exact (h.pressed key live nz).1
  | release key =>
    cases key <;> try exact h
    simp only [motion,Motion.step];split <;> exact h
  | wait d =>
    simp only [motion,Motion.step,gravity] at live ⊢;split
    · exact h
    · rename_i go;rw [if_neg go] at live
      let advanced := {q with now:=Fin.ofNat' (endTick q d) (by decide),safe:=cap 7 (q.safe.val-1)}
      have start : Kept g s advanced := h
      split at live
      · rename_i late;rw [if_pos late];exact start.descended valid _ _ _ _ live
      · rename_i early;rw [if_neg early];exact start.descended valid _ _ _ _ live

private theorem kept (h : Lifetime.Source g s) (live : (play g s l).done = false)
    (unbroken : Unbroken g s l) : Kept g s (play g s l) := by
  have run (q : State) (valid : Reach.Valid g q.body) (start : Kept g s q)
      (on : (play g q l).done = false) (keep : Unbroken g q l) : Kept g s (play g q l) := by
    clear live unbroken
    induction l generalizing q with
    | nil => exact start
    | cons a l ih =>
      let r := (motion g).step q a
      have active : r.done = false := by
        cases done : r.done
        · rfl
        · change (play g r l).done = false at on
          rw [play,stopped _ _ _ done,done] at on;cases on
      have nz : r.body.locking ≠ 0 := fun eq => keep ⟨[a],l,rfl,eq⟩
      apply ih r (Reach.step valid a).valid (start.step valid a active nz) on
      rintro ⟨pre,post,eq,zero⟩
      exact keep ⟨a::pre,post,by rw [eq];rfl,zero⟩
  exact run s h.valid (start g s) live unbroken

theorem held (h : Lifetime.Source g s)
    (live : (play g s l).done = false) (unbroken : Unbroken g s l) :
    (play g s l).held = s.held := (kept h live unbroken).1

private def slot (a b : Body) :=
  if b.resets.val = 15 then delta a b else if Fresh b then 64+b.total.val else 96

def width := 97
def code (s q : State) := slot s.body q.body

private theorem small (a b : Body) : delta a b < 64 := by unfold delta;omega

theorem bound (s q : State) : code s q < width := by
  unfold code width slot;split
  · have := small s.body q.body;omega
  · split <;> omega

private theorem History.full (h : History g a b) (r : b.resets.val = 15) :
    b.low = a.low ∧ b.turns.val = min 63 (a.turns.val+delta a b) ∧
    b.total.val = min 31 (a.total.val+delta a b) := by
  rcases h with ⟨low,n,t,u,_⟩|⟨⟨_,_,zero⟩,_⟩
  · exact ⟨low,by unfold delta;omega⟩
  · rw [zero] at r;cases r

private theorem History.unchanged (h : History g a b) (r : b.resets.val ≠ 15) (f : ¬Fresh b) :
    Same b a := by
  obtain ⟨low,n,t,u,reset⟩ := h.resolve_right (fun x => f x.1)
  obtain ⟨rfl,same⟩ := reset.resolve_left r
  exact ⟨low,Fin.ext (by omega),Fin.ext (by omega),same⟩

private theorem restore (hb : History g a b) (hc : History g a c) (pose : b.pose = c.pose)
    (eq : slot a b = slot a c) : Same b c := by
  have := small a b
  have := small a c
  by_cases rb : b.resets.val = 15 <;> by_cases rc : c.resets.val = 15 <;>
    simp only [slot,rb,rc,if_true,if_false] at eq
  · obtain ⟨lb,tb,ub⟩ := hb.full rb
    obtain ⟨lc,tc,uc⟩ := hc.full rc
    rw [eq] at tb ub
    exact ⟨lb.trans lc.symm,Fin.ext (tb.trans tc.symm),Fin.ext (ub.trans uc.symm),Fin.ext (by omega)⟩
  · split at eq <;> omega
  · split at eq <;> omega
  · split at eq <;> split at eq
    · rename_i fb fc
      obtain ⟨lb,tb,zb⟩ := fb
      obtain ⟨lc,tc,zc⟩ := fc
      rw [pose] at lb
      exact ⟨lb.trans lc.symm,tb.trans tc.symm,Fin.ext (by omega),zb.trans zc.symm⟩
    · omega
    · omega
    · rename_i fb fc
      obtain ⟨lb,tb,ub,zb⟩ := hb.unchanged rb fb
      obtain ⟨lc,tc,uc,zc⟩ := hc.unchanged rc fc
      exact ⟨lb.trans lc.symm,tb.trans tc.symm,ub.trans uc.symm,zb.trans zc.symm⟩

theorem injective (h : Lifetime.Source g s)
    (live₁ : (play g s l).done = false) (unbroken₁ : Unbroken g s l)
    (live₂ : (play g s k).done = false) (unbroken₂ : Unbroken g s k)
    (pose : (play g s l).body.pose = (play g s k).body.pose)
    (eq : code s (play g s l) = code s (play g s k)) :
    (play g s l).body.low = (play g s k).body.low ∧
    (play g s l).body.turns = (play g s k).body.turns ∧
    (play g s l).body.total = (play g s k).body.total ∧
    (play g s l).body.resets = (play g s k).body.resets :=
  restore (kept h live₁ unbroken₁).2 (kept h live₂ unbroken₂).2 pose eq

end FirstLock.Inherited
