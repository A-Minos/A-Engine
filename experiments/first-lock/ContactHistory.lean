import Altitude

/- Airborne spin can only come from the original target. A nonzero
   airborne timer with reset credit can survive an irregular restored
   probe, but not a tap after Hold or a new low. -/
namespace FirstLock.ContactHistory
open Agenda Scalar TurnTravel Dominance CounterRange

structure Facts (g : World) (s q : State) : Prop where
  airSpin : grounded g.board q.body.pose = false → q.body.spin = .plain ∨ q.target = s.target
  airDelay : grounded g.board q.body.pose = false → 0 < q.body.resets.val →
    q.body.resets.val < 15 → q.body.locking = 0 ∨ Old s q
  full : q.body.pose.piece ≠ .t → q.body.spin = .full → q.target = s.target
  young : q.body.total.val < 31 → q.body.spin = .plain ∨
    q.body.spin = verdict g.board q.body.pose 1 ∨ q.target = s.target ∨ Altitude.Seed q

-- Only test five can change the verdict at a fixed pose. While kicks
-- still reset the phase, remember that test's exact height and margin.
private def Mark (g : World) (s q : State) :=
  q.target = s.target ∨ q.body.spin = .plain ∨
  ∃ n, q.body.spin = verdict g.board q.body.pose n ∧
    (q.body.total.val < 31 → q.body.spin = verdict g.board q.body.pose 1 ∨
      (Interior q.body ∧ Altitude.Seed q))

-- Before the first successful fall we cannot identify a blocked probe
-- with support. Keep the original counter offsets in that case.
private def Delay (g : World) (s q : State) :=
  Old s q ∨ (Active g q.body ∧ (grounded g.board q.body.pose = false →
    0 < q.body.resets.val → q.body.resets.val < 15 → q.body.locking = 0))

private structure History (g : World) (s q : State) : Prop where
  spin : Mark g s q
  delay : Delay g s q

variable {g : World} {s q : State} {b c : Body}

private theorem History.facts (h : History g s q) : Facts g s q := by
  constructor
  · intro air
    rcases h.spin with same|plain|⟨n,eq,_⟩
    · exact .inr same
    · exact .inl plain
    · exact .inl (eq.trans (by simp [State.target,verdict,air]))
  · intro air pos lt
    exact h.delay.elim Or.inr fun fresh => .inl (fresh.2 air pos lt)
  · intro other full
    rcases h.spin with same|plain|⟨n,eq,_⟩
    · exact same
    · cases full.symm.trans plain
    · have bad := full.symm.trans eq
      simp [State.target,verdict,other] at bad
      repeat' first | contradiction | split at bad
  · intro lt
    rcases h.spin with same|plain|⟨n,_,fresh⟩
    · exact .inr (.inr (.inl same))
    · exact .inl plain
    · exact .inr ((fresh lt).imp_right fun kick => .inr kick.2)

private theorem fall {d : Scalar} (hit : fallStep g b d = some c) :
    c.spin = b.spin ∧ c.locking = b.locking ∧ (c.pose.y = b.pose.y → c.pose = b.pose) ∧
    c.total = b.total ∧
    (c.resets.val = 0 ∨ (c.low = b.low ∧ c.turns = b.turns ∧ c.resets = b.resets)) := by
  simp only [fallStep,fallMotion] at hit
  generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = probe at hit
  generalize advanceY b.y d = y at hit
  split at hit
  · cases hit
  · simp only [Option.map,Option.some.injEq] at hit
    subst c
    have same (y : Scalar) (eq : (b.pose.project y).y = b.pose.y) : b.pose.project y = b.pose := by
      change coord _ = _ at eq
      simp only [Pose.project,eq]
    unfold Body.recordFall;split
    · exact ⟨rfl,rfl,same _,rfl,.inl rfl⟩
    · exact ⟨rfl,rfl,same _,rfl,.inr ⟨rfl,rfl,rfl⟩⟩

-- Instant descent does not erase the spin itself; both callers start it
-- with a plain piece. Even a single successful probe enters Active.
private theorem instant (v : Reach.Band b) (g : World) (q : State) :
    let c := if g.instant q then slam g 41 b else b
    c.spin = b.spin ∧ c.locking = b.locking ∧ (c = b ∨ Active g c) := by
  have run (n : Nat) (a : Body) (band : Reach.Band a) :
      (slam g n a).spin = a.spin ∧ (slam g n a).locking = a.locking ∧
      (slam g n a = a ∨ Active g (slam g n a)) := by
    induction n generalizing a with
    | zero => exact ⟨rfl,rfl,.inl rfl⟩
    | succ n ih =>
      rw [slam];split
      · exact ⟨rfl,rfl,.inl rfl⟩
      · rename_i c hit
        obtain ⟨_,_,inside,free,_⟩ := Reach.normalized band (by decide) (by decide) hit
        have active := regular_active (w:=g) free (interior_regular c inside)
        obtain ⟨spin,timer,_⟩ := fall hit
        obtain ⟨last,keep,endAt⟩ := ih c (Reach.restored (w:=g) free inside.cell.2.1).band
        exact ⟨last.trans spin,keep.trans timer,.inr (endAt.elim (fun eq => eq.symm ▸ active) id)⟩
  dsimp only;split
  · exact run _ _ v
  · exact ⟨rfl,rfl,.inl rfl⟩

private theorem tap (q : State) (b : Body) (mark : Mark g s {q with body:=b.resetDelay})
    (ready : Old s {q with body:=b} ∨ Active g b) : History g s {q with body:=b.resetDelay} := by
  refine ⟨mark,?_⟩
  unfold Body.resetDelay;split
  · exact ready.imp_right fun active => ⟨active,fun _ _ _ => rfl⟩
  · rename_i spent
    exact ready.imp_right fun active => ⟨active,fun _ _ lt => False.elim (spent lt)⟩

private theorem History.shifted (h : History g s q) (v : Reach.Valid g q.body) (dx : Int) :
    History g s (shift g q dx) := by
  simp only [shift];split
  · exact h
  · rename_i clear
    let b := {q.body.moved with pose:=q.body.pose.move dx 0,spin:=Spin.plain}
    have band : Reach.Band b := by simp only [Reach.Band,b,Body.moved,row_side];exact v.band
    obtain ⟨spin,_,endAt⟩ := instant band g q
    apply tap q (if g.instant q then slam g 41 b else b)
    · exact .inr (.inl ((after_delay _).2.1.trans spin))
    rcases endAt with same|active
    · rw [same]
      rcases h.delay with ⟨low,n,t,u,r⟩|⟨active,_⟩
      · exact .inl ⟨low,n,t,u,by simp only [b,Body.moved,cap];omega⟩
      · right;refine ⟨Bool.eq_false_iff.mpr clear,?_⟩
        simp only [b,Body.moved,row_side];exact active.2
    · exact .inr active

private theorem History.rotated (h : History g s q) (v : Reach.Valid g q.body) (r : Rotation) :
    History g s (rotate g q r) := by
  unfold rotate;split
  · exact h
  · rename_i p n ok
    have mark : Mark g s {q with body:=q.body.turn g p n} := by
      have pose : (q.body.turn g p n).pose = p := (after_delay _).1
      have spin : (q.body.turn g p n).spin = verdict g.board p n := (after_delay _).2.1
      refine Or.inr (.inr ⟨n,by dsimp only;rw [pose,spin],fun lt => ?_⟩)
      dsimp only at lt ⊢
      by_cases fifth : n = 5
      · have young : q.body.total.val ≤ 30 := by
          simp only [Body.turn,Body.resetDelay,cap] at lt;split at lt <;> dsimp only at lt <;> omega
        obtain ⟨inside,height⟩ := Reach.reset_height v ok (by simp [fifth,young])
        exact .inr ⟨inside,Altitude.Seed.kicked (by dsimp only;rw [pose];exact height)⟩
      · left;rw [pose,spin];simp [verdict,fifth]
    unfold Body.turn
    apply tap
    · exact mark
    rcases h.delay with ⟨low,k,t,u,resets⟩|⟨active,_⟩
    · left;refine ⟨low,k+1,?_⟩;simp only [Body.moved,cap];omega
    · rw [active.good.kick] at ok
      have next := turned active r p n ok
      simp only [Active,Body.turn,(after_delay _).1,(after_delay _).2.2] at next
      exact .inr next

private theorem History.swapped (h : History g s q) (v : Reach.Valid g (swap g q).body) :
    History g s (swap g q) := by
  unfold swap at v ⊢;split
  · exact h
  · rename_i first
    split
    · exact ⟨h.spin,h.delay⟩
    · rename_i p found
      rw [if_neg first,found] at v
      let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
      have inside : Interior b := interior_spawn p
      have band : Reach.Band b := by
        have row := inside.cell.2.1
        change -(-b.y.units/(scale:Int)) = b.pose.row at row
        simp only [Reach.Band,scale,Nat.reducePow] at row ⊢;omega
      obtain ⟨spin,timer,endAt⟩ := instant band g q
      refine ⟨.inr (.inl spin),.inr ⟨?_,fun _ _ _ => timer⟩⟩
      rcases endAt with same|active
      · apply regular_active v.free;apply interior_regular
        change Interior (if g.instant q then slam g 41 b else b)
        rwa [same]
      · exact active

private theorem History.pressed (h : History g s q) (v : Reach.Valid g q.body) (k : Key)
    (live : (press g q k).done = false) : History g s (press g q k) := by
  have next := (Reach.button v k).1.valid
  unfold press at live next ⊢;split
  · exact h
  · rename_i on
    rw [if_neg on] at live next
    cases k with
    | left | right => exact h.shifted v _
    | cw | half | ccw => exact h.rotated v _
    | soft => exact ⟨h.spin,h.delay⟩
    | hold => exact h.swapped next
    | drop =>
      dsimp only at live ⊢;split
      · exact h
      · rw [if_neg ‹_›] at live;cases live

private theorem History.falling (h : History g s q) {d : Scalar}
    (hit : fallStep g q.body d = some c) (active : Active g c) :
    History g s {q with body:=Timed.erased q.body c} := by
  obtain ⟨spin,timer,same,total,counts⟩ := fall hit
  have delay : Delay g s {q with body:=c} := by
    rcases counts with zero|⟨low,turns,resets⟩
    · exact .inr ⟨active,fun _ pos _ => False.elim (Nat.not_lt_of_ge (Nat.le_of_eq zero) pos)⟩
    rcases h.delay with ⟨old,n,t,u,r⟩|⟨before,paid⟩
    · left;refine ⟨low.trans old,n,?_⟩
      simp only [turns,total,resets];exact ⟨t,u,r⟩
    · have air : grounded g.board q.body.pose = false := by
        cases floor : grounded g.board q.body.pose
        · rfl
        · rw [supported g q.body before.good floor] at hit;cases hit
      right;refine ⟨active,fun _ pos lt => timer.trans (paid air ?_ ?_)⟩
      · rwa [← resets]
      · rwa [← resets]
  unfold Timed.erased;split
  · rename_i row
    refine ⟨?_,delay⟩
    simp only [Mark,State.target,same ((beq_iff_eq ..).mp row),spin,total]
    rcases h.spin with old|plain|⟨n,ver,fresh⟩
    · exact .inl old
    · exact .inr (.inl plain)
    by_cases plain : q.body.spin = .plain
    · exact .inr (.inl plain)
    refine .inr (.inr ⟨n,ver,fun lt => ?_⟩)
    rcases fresh lt with normal|⟨inside,_⟩
    · exact .inl normal
    -- A non-plain reset is supported. Even a fractional probe that
    -- would leave the pose unchanged has to pass the support check.
    have floor : grounded g.board q.body.pose = true := by
      cases air : grounded g.board q.body.pose
      · exact False.elim (plain (ver.trans (by simp [verdict,air])))
      · rfl
    rw [supported g q.body (regular_window _ (interior_regular _ inside)) floor] at hit
    cases hit
  · exact ⟨.inr (.inl rfl),delay⟩

private theorem History.descended (h : History g s q) (v : Reach.Valid g q.body)
    (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar)
    (live : (descend g dt force n d q).done = false) :
    History g s (descend g dt force n d q) := by
  induction n generalizing d q with
  | zero => exact h
  | succ n ih =>
    rw [descend] at live ⊢;split
    · exact h
    · rename_i pos
      rw [if_neg pos] at live
      dsimp only at live ⊢
      let step := if d < 1 then d else 1
      have small : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
        · decide
      cases hit : fallStep g q.body step with
      | none =>
        rw [hit] at live
        dsimp only at live ⊢;split
        · rw [if_pos ‹_›] at live;cases live
        · refine ⟨h.spin,?_⟩
          rcases h.delay with old|⟨active,_⟩
          · exact .inl old
          · refine .inr ⟨active,fun air => ?_⟩
            obtain ⟨_,ok,_⟩ := clear_step active air step small.1 small.2
            rw [hit] at ok;cases ok
      | some c =>
        rw [hit] at live
        have active := (Reach.enter v small.1 small.2 hit).1
        have valid := Reach.restored (w:=g) active.1 (Window.cell active.good).2.1
        apply ih (h.falling hit active) _ _ live
        simp only [Timed.erased];split <;> exact ⟨valid.free,valid.band,valid.fresh⟩

private theorem History.waited (h : History g s q) (v : Reach.Valid g q.body) (d : Fin 10)
    (live : (gravity g q d).done = false) : History g s (gravity g q d) := by
  unfold gravity at live ⊢;split
  · exact h
  · rename_i go
    rw [if_neg go] at live
    let start := {q with now:=Fin.ofNat' (endTick q d) (by decide),safe:=cap 7 (q.safe.val-1)}
    have first : History g s start := ⟨h.spin,h.delay⟩
    have run := first.descended v (duration q d) (TurnMask.forced g q) 41
      (fallDistance g q (duration q d) (TurnMask.forced g q))
    dsimp only at live ⊢;split
    · rw [if_pos ‹_›] at live
      exact ⟨(run live).spin,(run live).delay⟩
    · rw [if_neg ‹_›] at live
      exact run live

private theorem History.follow (h : History g s q) (v : Reach.Valid g q.body)
    (l : List Action) (live : (play g q l).done = false) : History g s (play g q l) := by
  induction l generalizing q with
  | nil => exact h
  | cons a l ih =>
    let next := (motion g).step q a
    have on : next.done = false := by
      cases done : next.done
      · rfl
      · change (play g next l).done = false at live
        rw [play,stopped g next l done,done] at live;cases live
    apply ih (q:=next) _ (Reach.step v a).valid live
    cases a with
    | press k => exact h.pressed v k on
    | wait d => exact h.waited v d on
    | release k =>
      cases k <;> try exact h
      simp only [next,motion,Motion.step];split
      · exact h
      · exact ⟨h.spin,h.delay⟩

theorem trace (h : Lifetime.Source g s) (l : List Action) (live : (play g s l).done = false) :
    let q := play g s l
    Facts g s q := by
  have start : History g s s := ⟨.inl rfl,.inl ⟨rfl,0,by omega⟩⟩
  exact (start.follow h.valid l live).facts

end FirstLock.ContactHistory
