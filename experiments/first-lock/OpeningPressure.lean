import Lifetime
import BoundaryFlight

/- With at most one reset left, the remaining fuel in the current
   record block tells whether any lateral move or turn has succeeded.
   This also covers restored heights and failed inputs. -/
namespace FirstLock.OpeningPressure
open Scalar Dominance TurnMask TurnTravel
open Agenda (play)

variable {w : World} {s q : State} {b c : Body} {l : List Action} {d : Fin 10}

private def Column (b c : Body) := c.pose.x = b.pose.x ∧ c.pose.rot = b.pose.rot

private theorem probe {x : Scalar} (hit : fallStep w b x = some c) :
    Column b c ∧ c.locking = b.locking ∧ (c.resets = b.resets ∨ c.resets = 0) := by
  unfold fallStep at hit
  cases e : fallMotion w b.pose b.y x with
  | none => rw [e] at hit;cases hit
  | some pair =>
    rw [e] at hit
    have eq : b.recordFall pair.1 pair.2 = c := Option.some.inj hit
    unfold fallMotion at e;dsimp only at e
    generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = check at e
    split at e
    · cases e
    · cases e;rw [←eq];unfold Body.recordFall;split
      · exact ⟨⟨rfl,rfl⟩,rfl,.inr rfl⟩
      · exact ⟨⟨rfl,rfl⟩,rfl,.inl rfl⟩

private theorem slam_count (w : World) (n : Nat) (b : Body) :
    (slam w n b).locking = b.locking ∧ ((slam w n b).resets = b.resets ∨ (slam w n b).resets = 0) := by
  induction n generalizing b with
  | zero => exact ⟨rfl,.inl rfl⟩
  | succ n ih =>
    rw [slam];cases hit : fallStep w b 1 with
    | none => exact ⟨rfl,.inl rfl⟩
    | some c =>
      obtain ⟨_,time,r⟩ := probe hit
      refine ⟨(ih c).1.trans time,?_⟩
      rcases (ih c).2 with eq|zero
      · rw [eq];exact r
      · exact .inr zero

-- A successful tap spends a reset before any whole probes. If the
-- landing did not keep that count it must lie below the old record.
private theorem slam_record (v : Reach.Valid w b) (n : Nat) :
    let c := slam w n b
    signed c.pose.y ≤ signed b.pose.y ∧ signed c.low ≤ signed b.low ∧
      (c.resets = b.resets ∨ signed c.pose.y < signed b.low) := by
  induction n generalizing b with
  | zero => exact ⟨Int.le_refl _,Int.le_refl _,.inl rfl⟩
  | succ n ih =>
    rw [slam]
    cases hit : fallStep w b 1 with
    | none => exact ⟨Int.le_refl _,Int.le_refl _,.inl rfl⟩
    | some c =>
      dsimp only
      obtain ⟨active,_,drop,_⟩ := BoundaryFlight.full v hit
      obtain ⟨lower,low,paid⟩ := ih (Reach.restored active.1 (Window.cell active.good).2.1)
      rcases (Natural.Power.record active hit).2 with ⟨record,atRow,_⟩|⟨_,same,_,count⟩
      · rw [atRow] at low
        exact ⟨by omega,by omega,.inr (by omega)⟩
      · rw [same] at low paid
        rw [count] at paid
        exact ⟨by omega,low,paid⟩

-- Pull the strict reset budget back across a tap at the new pose.
-- With zero budget even a fresh arrival must still reach a deeper
-- record. The unrestricted budget (16) survives a saturated tap.
theorem tap_budget (v : Reach.Valid w b) (n budget : Nat) (record : Int) :
    let c := (slam w n b.moved).resetDelay
    c.resets.val < budget ∨ record < signed c.low →
    b.resets.val < (if budget < 16 then budget-1 else budget) ∨
      (if budget = 0 ∨ n = 0 then record else min record (signed c.pose.y)) < signed b.low := by
  have valid : Reach.Valid w b.moved := ⟨v.free,v.band,v.fresh⟩
  obtain ⟨_,low,paid⟩ := slam_record valid n
  have cost : b.moved.resets.val = min 15 (b.resets.val+1) := rfl
  change signed (slam w n b.moved).low ≤ signed b.low at low
  have step : (slam w n b.moved).resets = b.moved.resets ∨
      (n ≠ 0 ∧ signed (slam w n b.moved).pose.y < signed b.low) := by
    cases n
    · exact .inl rfl
    · exact paid.imp_right fun below => ⟨by omega,below⟩
  dsimp only [Body.resetDelay]
  split <;> (try dsimp only) <;> split <;> split <;> omega

private theorem button (key : Key) (live : (press w s key).done = false)
    (before : 14 ≤ s.body.resets.val) (after : 14 ≤ (press w s key).body.resets.val) :
    let c := (press w s key).body
    c.locking = s.body.locking ∧ (c.resets.val < 15 → Column s.body c) := by
  have still : s.body.locking = s.body.locking ∧ (s.body.resets.val < 15 → Column s.body s.body) :=
    ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
  have moved (b : Body) (time : b.locking = s.body.locking)
      (r : b.resets = s.body.moved.resets ∨ b.resets = 0) (high : 14 ≤ b.resetDelay.resets.val) :
      b.resetDelay.locking = s.body.locking ∧ (b.resetDelay.resets.val < 15 → Column s.body b.resetDelay) := by
    unfold Body.resetDelay at high ⊢;split at high <;> rename_i test
    · simp only [Body.moved,cap] at r;rcases r with r|r <;> rw [r] at test high <;> simp at test high <;> omega
    · rw [if_neg test];exact ⟨time,fun lt => False.elim (test lt)⟩
  have side (dx : Int) (h : 14 ≤ (shift w s dx).body.resets.val) :
      let c := (shift w s dx).body
      c.locking = s.body.locking ∧ (c.resets.val < 15 → Column s.body c) := by
    simp only [shift] at h ⊢;split at h
    · rename_i blocked;rw [if_pos blocked];exact still
    · rename_i free;rw [if_neg free]
      apply moved _ _ _ h
      · split
        · exact (slam_count ..).1
        · rfl
      · split
        · exact (slam_count ..).2
        · exact .inl rfl
  have turn (r : Rotation) (h : 14 ≤ (rotate w s r).body.resets.val) :
      let c := (rotate w s r).body
      c.locking = s.body.locking ∧ (c.resets.val < 15 → Column s.body c) := by
    simp only [rotate] at h ⊢
    cases e : FirstLock.turn w.board s.body.pose r s.body.lowerKick with
    | none => exact still
    | some pair => rw [e] at h;simp only [Body.turn] at h ⊢;exact moved _ rfl (.inl rfl) h
  unfold press at live after ⊢;split
  · exact still
  · rename_i on;rw [if_neg on] at live after
    cases key with
    | left | right => exact side _ after
    | cw | half | ccw => exact turn _ after
    | soft => exact still
    | drop =>
      dsimp only at live ⊢;split at live
      · rename_i safe;rw [if_pos safe];exact still
      · cases live
    | hold =>
      simp only [swap] at after ⊢;split
      · exact still
      · rename_i free;rw [if_neg free] at after;split
        · exact still
        · rename_i p ok;rw [ok] at after
          let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
          have zero : (slam w 41 b).resets = 0 := (slam_count w 41 b).2.elim id id
          change 14 ≤ (if w.instant s then slam w 41 b else b).resets.val at after
          split at after
          · rw [zero] at after;cases after
          · cases after

private theorem descent (dt : Scalar) (force : Bool) (n : Nat) (x : Scalar)
    (live : (descend w dt force n x s).done = false) :
    let c := (descend w dt force n x s).body
    Column s.body c ∧ (c.locking = s.body.locking ∨ c.locking = s.body.locking+dt) := by
  induction n generalizing s x with
  | zero => exact ⟨⟨rfl,rfl⟩,.inl rfl⟩
  | succ n ih =>
    rw [descend] at live ⊢;split
    · exact ⟨⟨rfl,rfl⟩,.inl rfl⟩
    · rename_i pos;rw [if_neg pos] at live;dsimp only at live ⊢
      cases hit : fallStep w s.body (if x < 1 then x else 1) with
      | none =>
        rw [hit] at live;dsimp only at live ⊢;split at live
        · cases live
        · rename_i off;rw [if_neg off];exact ⟨⟨rfl,rfl⟩,.inr rfl⟩
      | some c =>
        rw [hit] at live
        let q := {s with body:=Timed.erased s.body c}
        have h : Column s.body q.body ∧ q.body.locking = s.body.locking := by
          obtain ⟨col,time,_⟩ := probe hit
          dsimp only [q,Timed.erased];split <;> exact ⟨col,time⟩
        obtain ⟨⟨a,b⟩,time⟩ := ih (s:=q) _ live
        rw [h.2] at time
        exact ⟨⟨a.trans h.1.1,b.trans h.1.2⟩,time⟩

private theorem step (root : Lifetime.Source w s) (grid : s.now.val%5 = 0) (a : Action)
    (live : ((motion w).step s a).done = false) (before : 14 ≤ s.body.resets.val)
    (after : 14 ≤ ((motion w).step s a).body.resets.val) :
    let c := ((motion w).step s a).body
    s.body.locking.units ≤ c.locking.units ∧ (c.resets.val < 15 → Column s.body c) := by
  cases a with
  | press key =>
    obtain ⟨time,col⟩ := button (s:=s) (w:=w) key live before after
    exact ⟨by change s.body.locking.units ≤ (press w s key).body.locking.units;rw [time];omega,col⟩
  | release key =>
    cases key <;> try exact ⟨Int.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
    simp only [motion,Motion.step];split <;> exact ⟨Int.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
  | wait d =>
    simp only [motion,Motion.step,gravity] at live ⊢;split
    · exact ⟨Int.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
    · rename_i go;rw [if_neg go] at live
      let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
      let force := forced w s
      let x := fallDistance w s (duration s d) force
      let b := (descend w (duration s d) force 41 x next).body
      have active : (descend w (duration s d) force 41 x next).done = false := by split at live <;> exact live
      obtain ⟨col,time⟩ := descent _ _ _ _ active
      have delay : s.body.locking.units ≤ b.locking.units := by
        change b.locking = s.body.locking ∨ b.locking = s.body.locking+duration s d at time
        rcases time with eq|eq
        · rw [eq];omega
        · rw [eq];have growth := TimerRange.growth s d _ grid root.start root.stop
          simp only [scale,Nat.reducePow] at growth;omega
      split <;> exact ⟨delay,fun _ => col⟩

-- The low four bits of the existing decreasing fuel encode spare resets.
-- Matching the endpoint record and Hold suffices: no prefix can spend
-- fuel and recover it later.
private theorem residue (s : State) : Reach.fuel s % 16 = 15-s.body.resets.val := by
  change (min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+
    (if s.held then 0 else 41*16))%16 = _
  split <;> omega

private theorem stable (root : Lifetime.Source w s) (grid : s.now.val%5 = 0)
    (live : (play w s l).done = false) (before : 14 ≤ s.body.resets.val)
    (block : Reach.fuel s / 16 = Reach.fuel (play w s l) / 16) :
    let b := (play w s l).body
    s.body.resets.val ≤ b.resets.val ∧ s.body.locking.units ≤ b.locking.units ∧
      (b.resets.val < 15 → Column s.body b) := by
  induction l generalizing s with
  | nil => exact ⟨Nat.le_refl _,Int.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
  | cons a l ih =>
    let q := (motion w).step s a
    change (play w q l).done = false at live
    change Reach.fuel s / 16 = Reach.fuel (play w q l) / 16 at block
    have active : q.done = false := by
      cases done : q.done
      · rfl
      · rw [play,stopped _ _ _ done,done] at live;cases live
    have next : Lifetime.Source w q := root.follow [a] active
    have align : q.now.val%5 = 0 :=
      (Lifetime.grid w s [a]).elim (fun eq => by rw [show q.now = s.now from eq];exact grid) id
    have left : Reach.fuel q ≤ Reach.fuel s := (Reach.step root.valid a).cost
    have right := (Reach.trace next.valid l).cost
    have paid : s.body.resets.val ≤ q.body.resets.val := by
      have := residue s;have := residue q;omega
    obtain ⟨time,col⟩ := step root grid a active before (by change 14 ≤ q.body.resets.val;omega)
    obtain ⟨more,delay,stay⟩ := ih next align live (by omega) (by omega)
    refine ⟨Nat.le_trans paid more,Int.le_trans time delay,fun quiet => ?_⟩
    change (play w q l).body.resets.val < 15 at quiet
    have old := col (by change q.body.resets.val < 15;omega)
    exact ⟨(stay quiet).1.trans old.1,(stay quiet).2.trans old.2⟩

theorem history (root : Lifetime.Source w s) (grid : s.now.val%5 = 0)
    (live : (play w s l).done = false) (before : 14 ≤ s.body.resets.val)
    (held : (play w s l).held = s.held) (low : (play w s l).body.low = s.body.low) :
    let b := (play w s l).body
    s.body.resets.val ≤ b.resets.val ∧ s.body.locking.units ≤ b.locking.units ∧
      (b.resets.val < 15 → b.pose.x = s.body.pose.x ∧ b.pose.rot = s.body.pose.rot) := by
  apply stable root grid live before
  let q := play w s l
  change (min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16))/16 =
    (min 40 (q.body.low.val-126)*16+(15-q.body.resets.val)+(if q.held then 0 else 41*16))/16
  dsimp only [q];rw [held,low];split <;> omega

private theorem later (root : Lifetime.Source w s)
    (time : s.body.locking.units ≤ q.body.locking.units) (late : s.body.locking + minimum > 30) :
    q.body.locking + minimum > 30 :=
  Int.lt_of_lt_of_le late (round_le (Int.add_nonneg root.start (by decide))
    (Int.add_le_add_right time minimum.units) (by decide))

-- Expiry survives a record set *during* the next wait. No assumption
-- about the landing row or the remaining reset count is needed here.
theorem expiring (root : Lifetime.Source w s) (grid : s.now.val%5 = 0)
    (live : (play w s l).done = false) (hot : Lane.expiring.fits s.body)
    (held : (play w s l).held = s.held) (low : (play w s l).body.low = s.body.low)
    (valid : Active w (play w s l).body) (cut : legalCut (play w s l) d)
    (air : 0 < Timed.clearance w 41 (play w s l).body.pose) :
    let q := play w s l
    (gravity w q d).locked = true ↔
      int (Timed.clearance w 41 q.body.pose) < fallDistance w q (duration q d) false := by
  have time := (history root grid live hot.1 held low).2.1
  exact Overrun.imminent_iff valid live cut air
    ((Lifetime.grid w s l).elim (fun eq => by rw [eq];exact grid) id)
    (later (q:=play w s l) root time hot.2)

-- The first whole probe of an imported height can skip a row or
-- collide early. After a successful probe even the zero-room endpoint
-- is regular and any positive remainder probes support.
private theorem impact (valid : Reach.Valid w s.body) (dt x : Scalar) (n : Nat)
    (space : Timed.clearance w 41 s.body.pose < n)
    (ready : 0 < Timed.clearance w 41 s.body.pose ∨ Active w s.body)
    (over : (Timed.clearance w 41 s.body.pose:Int)*scale < x.units)
    (paid : s.body.locking+dt > 30 ∨
      (s.body.resets.val = 15 ∧ signed s.body.low ≤ signed s.body.pose.y - Timed.clearance w 41 s.body.pose)) :
    (descend w dt false n x s).locked := by
  induction n generalizing s x with
  | zero => omega
  | succ n ih =>
    have pos : ¬x ≤ 0 := by
      change ¬x.units ≤ (0:Scalar).units;rw [unit_zero]
      simp only [scale,Nat.reducePow] at over;omega
    rw [descend,if_neg pos];dsimp only
    cases hit : fallStep w s.body (if x < 1 then x else 1) with
    | none =>
      dsimp only;split
      · rfl
      · rename_i skip
        simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false,not_or] at skip
        rcases paid with late|⟨full,_⟩
        · exact False.elim (skip.1 late)
        · exact False.elim (skip.2 (by omega))
    | some b =>
      have room' : 0 < Timed.clearance w 41 s.body.pose := by
        rcases ready with h|h
        · exact h
        rw [Timed.clearance];split
        · rename_i floor;rw [supported _ _ h.good floor] at hit;cases hit
        · omega
      have whole : ¬x < 1 := by
        change ¬x.units < (1:Scalar).units;rw [unit_one]
        simp only [scale,Nat.reducePow] at over ⊢;omega
      rw [if_neg whole] at hit
      obtain ⟨active,_,drop,len⟩ := BoundaryFlight.full valid hit
      let t := {s with body:=Timed.erased s.body b}
      have next : Active w t.body := by dsimp only [t,Timed.erased];split <;> exact active
      have whereTo : t.body.pose = b.pose := by dsimp only [t,Timed.erased];split <;> rfl
      have small := TurnTravel.room _ active.1
      have distance := (Overrun.excess_step x whole _ small).mpr
        (by simp only [scale,Nat.reducePow] at over ⊢;omega)
      rw [if_neg whole]
      apply ih (s:=t) (Reach.restored next.1 (Window.cell next.good).2.1) (x-1)
        (by rw [whereTo];omega) (.inr next) (by rw [whereTo];exact distance)
      obtain ⟨timer,record⟩ := Natural.Power.record active hit
      rcases paid with late|⟨full,low⟩
      · left;dsimp only [t,Timed.erased];split <;> rwa [timer]
      · obtain ⟨_,same,_,reset⟩ := record.resolve_left (by omega)
        have fits : signed b.low ≤ signed b.pose.y - Timed.clearance w 41 b.pose := by rw [same];omega
        right;dsimp only [t,Timed.erased];split <;> exact ⟨by rw [reset];exact full,fits⟩

theorem forced_contact (root : Lifetime.Source w s) (grid : s.now.val%5 = 0)
    (live : (play w s l).done = false) (before : 14 ≤ s.body.resets.val)
    (held : (play w s l).held = s.held) (low : (play w s l).body.low = s.body.low)
    (cut : legalCut (play w s l) d) :
    let q := play w s l
    let rows := Timed.clearance w 41 q.body.pose
    (s.body.locking + minimum > 30 ∨
      (signed s.body.low ≤ signed q.body.pose.y - rows ∧
        (s.body.resets.val = 15 ∨ q.body.pose.x ≠ s.body.pose.x ∨ q.body.pose.rot ≠ s.body.pose.rot))) →
    (0 < rows ∨ Active w q.body) →
    int rows < fallDistance w q (duration q d) false → (gravity w q d).locked := by
  intro q rows guard ready over
  obtain ⟨count,time,stay⟩ := history root grid live before held low
  have valid : Reach.Valid w q.body := (Reach.trace root.valid l).valid
  have space : rows < 41 := TurnTravel.room _ valid.free
  have align : q.now.val%5 = 0 :=
    (Lifetime.grid w s l).elim (fun eq => by rw [show q.now = _ from eq];exact grid) id
  change q.done = false at live
  change legalCut q d = true at cut
  let t := {q with now:=Fin.ofNat' (endTick q d) (by decide),safe:=cap 7 (q.safe.val-1)}
  have finish : (gravity w q d).locked = (descend w (duration q d) (forced w q) 41
      (fallDistance w q (duration q d) (forced w q)) t).locked := by
    simp only [gravity,live,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,forced,t]
    split <;> rfl
  rw [finish]
  by_cases force : forced w q = true
  · rw [force]
    have floor := ((Bool.and_eq_true ..).mp force).2
    have empty : rows = 0 := by dsimp only [rows];rw [Timed.clearance,if_pos floor]
    have active := ready.resolve_left (by omega)
    rw [descend,if_neg (forced_positive w q d)]
    dsimp only [t];rw [supported w q.body active.good floor]
    simp only [Bool.or_true,Bool.true_or,if_true];rfl
  rw [Bool.eq_false_iff.mpr force]
  let x := fallDistance w q (duration q d) false
  have high : (rows:Int)*scale < x.units := by
    change (int rows).units < x.units at over
    rwa [integral _ (by omega) (by omega)] at over
  have hit : (descend w (duration q d) false 41 x t).locked := by
    apply impact (s:=t) valid _ _ _ space ready high
    rcases guard with hot|⟨floor,moved⟩
    · exact .inl (expires q d align (later (q:=q) root time hot))
    right
    have paid : q.body.resets.val = 15 := by
      apply Classical.byContradiction;intro short
      obtain ⟨a,b⟩ := stay (show q.body.resets.val < 15 by omega)
      change s.body.resets.val ≤ q.body.resets.val at count
      rcases moved with full|dx|dr
      · omega
      · exact dx a
      · exact dr b
    exact ⟨paid,by change signed q.body.low ≤ signed q.body.pose.y - rows;rw [show q.body.low = _ from low];exact floor⟩
  exact hit

end FirstLock.OpeningPressure
