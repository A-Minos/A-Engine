import Approach

/- A cut at which the first downward kick becomes affordable need not
   suffice for a lock. Between that kick and the next positive segment
   every downward crossing must be marked, even with unlimited taps. -/
namespace FirstLock.KickBand
open Agenda TurnTravel

-- The physical prefix on the selected branch, up to (but not including)
-- its first downward kick or hard drop. A wait includes a possible natural
-- lock. A successful Hold starts a fresh prefix at the actual Hold time.
inductive Air (u : Window) (held : Bool) : State → Prop
  | root (same : u.root.1.held = held) : Air u held u.root.1
  | hold {s : State} (reach : u.reached s) (live : s.done = false) (old : s.held ≠ held)
      (same : (press u.world s .hold).held = held) : Air u held (press u.world s .hold)
  | tap {s : State} (pre : Air u held s) (live : s.done = false) (a : Action)
      (q : State) (step : (motion u.world).step s a = q) (same : q.held = held)
      (un : q.locked = false) (stamp : here q = here s)
      (up : signed s.body.pose.y ≤ signed q.body.pose.y) : Air u held q
  | wait {s : State} (pre : Air u held s) (live : s.done = false) (d : Fin 10)
      (legal : legalCut s d) : Air u held (gravity u.world s d)

structure Band where
  goal : Target
  top : Int
  entry : Int
  down : Int
  cut : Nat
  low : Int
  marked : Int → Prop

def Band.includes (v : Band) (p : Pose) := p.piece = v.goal.pose.piece ∧ signed p.y ≤ v.top

def Band.cross (v : Band) (p q : Pose) :=
  signed q.y < signed p.y → signed p.y ≤ v.down ∧
    ∀ b, signed q.y < b → b ≤ signed p.y → v.marked b

def Band.gap (v : Band) (b : Int) := v.entry < b ∧ b ≤ v.low ∧ ¬v.marked b

def Supported (w : World) (q : Target) := q.spin = .plain ∨ grounded w.board q.pose

-- All heights use signed, upward board coordinates. The source ceiling
-- justifies ignoring kicks above spawn. Check the selected SRS test, not
-- all offsets. A descent y → y-2 covers both y and y-1. The entrance
-- test uses the sorted-cell key, not a single I/S/Z representative. For
-- non-plain Spin the ray starts on support and is therefore stationary.
structure Certificate (u : Window) (v : Band) : Prop where
  start : u.root.1.held = v.goal.held → v.includes u.root.1.body.pose ∧ Supported u.world u.root.1.target
  birth : v.goal.held → ∀ p, u.world.replacement.bind
    (fun k => spawn u.world.board k u.world.lastClear) = some p → v.includes p
  turn : ∀ p, v.includes p → blocked u.world.board p = false → ∀ r, r ≠ 0 → ∀ q i,
    FirstLock.turn u.world.board p r = some (q,i) → signed q.y ≤ v.top ∧ v.cross p q
  entrance : ∀ q, blocked u.world.board q.pose = false → Supported u.world q →
    (Spatial.bottom u.world q).key = v.goal.key → signed q.pose.y ≤ v.entry
  still : ∀ s, u.reached s → s.done = false → here s ≤ v.cut → u.world.instant s = false
  flight : ∀ s, Air u v.goal.held s → here s ≤ v.cut →
    if here s < v.cut then max v.entry v.down < signed s.body.pose.y
    else v.low ≤ signed s.body.pose.y

variable {w : World} {s : State} {u : Window} {v : Band} {b : Int}

-- Natural locking happens at support. In particular, the lock's slam
-- cannot bypass the air bound, and a fall never transports a Spin.
private structure Fall (w : World) (s q : State) : Prop where
  kind : q.body.pose.piece = s.body.pose.piece
  down : signed q.body.pose.y ≤ signed s.body.pose.y
  spin : Supported w q.target
  stop : q.locked → grounded w.board q.body.pose

private theorem descent (valid : Active w s.body) (spin : Supported w s.target)
    (un : s.locked = false) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Fall w s (descend w dt force n d s) := by
  induction n generalizing s d with
  | zero => exact ⟨rfl,Int.le_refl _,spin,by simp [descend,un]⟩
  | succ n ih =>
    rw [descend];split
    · exact ⟨rfl,Int.le_refl _,spin,by simp [un]⟩
    · rename_i pos
      dsimp only
      cases floor : grounded w.board s.body.pose with
      | true =>
        let x := {s.body with locking:=s.body.locking+dt}
        have stop : slam w 41 x = x := by rw [slam,Dominance.supported w x valid.good floor 1]
        rw [Dominance.supported w s.body valid.good floor];dsimp only;split
        · simp only [lock,stop];exact ⟨rfl,Int.le_refl _,spin,fun _ => floor⟩
        · exact ⟨rfl,Int.le_refl _,spin,fun _ => floor⟩
      | false =>
        let step := if d < 1 then d else (1:Scalar)
        have size : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · rename_i short;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt short⟩
          · decide
        obtain ⟨c,hit,active,tag,whereTo⟩ := clear_step valid floor step size.1 size.2
        let q := {s with body:=Timed.erased s.body c}
        have plain : s.body.spin = .plain := spin.resolve_right (by change ¬grounded w.board s.body.pose;simp [floor])
        have on : Active w q.body := by dsimp only [q,Timed.erased];split <;> exact active
        have clean : Supported w q.target := by
          left;dsimp only [q,State.target,Timed.erased];split
          · exact tag.trans plain
          · rfl
        have eq : q.body.pose = c.pose := by dsimp only [q,Timed.erased];split <;> rfl
        rw [hit]
        obtain ⟨kind,down,next,stop⟩ := ih (s:=q) on clean un (d-step)
        rw [eq] at kind down
        refine ⟨?_,?_,next,stop⟩
        · rcases whereTo with ⟨_,same⟩|⟨same,_⟩ <;> rw [same] at kind <;> exact kind
        · rcases whereTo with ⟨_,same⟩|⟨same,_⟩
          · rwa [same] at down
          · have below := (row_below s.body.pose (Dominance.clear_y _ _ valid.1).1).1
            refine Int.le_trans down ?_
            rw [same];simp only [Pose.row,Pose.move,Pose.make] at below ⊢;omega

private theorem waited (valid : Active w s.body) (spin : Supported w s.target)
    (live : s.done = false) (d : Fin 10) (legal : legalCut s d) : Fall w s (gravity w s d) := by
  let p := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let force := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let dt := duration s d
  have un : s.locked = false := by simp [State.done] at live;exact live.1
  obtain ⟨kind,down,tag,stop⟩ := descent (s:=p) valid spin un dt force 41 (fallDistance w s dt force)
  simp only [gravity,live,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split <;> exact ⟨kind,down,tag,stop⟩

-- Retain the physical prefix until the first downward kick. Thereafter
-- the only information needed is the cut and the side of the boundary.
private def Above (u : Window) (v : Band) (b : Int) (s : State) :=
  Air u v.goal.held s ∨ (here s = v.cut ∧ b ≤ signed s.body.pose.y)

private def Guard (u : Window) (v : Band) (b : Int) (s : State) :=
  s.held = v.goal.held → if s.locked then s.target.key ≠ v.goal.key
    else v.includes s.body.pose ∧ Supported u.world s.target ∧ Above u v b s

private theorem height (ctx : Certificate u v) (gap : v.gap b)
    (high : Above u v b s) (time : here s ≤ v.cut) :
    v.entry < signed s.body.pose.y ∧
      (here s < v.cut → v.down < signed s.body.pose.y) ∧
      (here s = v.cut → b ≤ signed s.body.pose.y) := by
  unfold Band.gap at gap
  rcases high with air|last
  · have bound := ctx.flight s air time
    split at bound <;> omega
  · omega

private theorem tap (ctx : Certificate u v) (gap : v.gap b)
    (live : s.done = false) (safe : Guard u v b s) (time : here s ≤ v.cut)
    (a : Action) (q : State) (step : (motion u.world).step s a = q)
    (same : q.held = s.held) (un : q.locked = false) (stamp : here q = here s)
    (effect : v.includes s.body.pose → Supported u.world s.target →
      v.includes q.body.pose ∧ Supported u.world q.target ∧ v.cross s.body.pose q.body.pose) :
    Guard u v b q := by
  intro branch
  have off : s.locked = false := by simp [State.done] at live;exact live.1
  have before := safe (same.symm.trans branch)
  rw [if_neg (by simp [off])] at before
  rw [if_neg (by simp [un])]
  obtain ⟨place,spin,cross⟩ := effect before.1 before.2.1
  refine ⟨place,spin,?_⟩
  have high := before.2.2
  obtain ⟨_,early,last⟩ := height ctx gap high time
  by_cases down : signed q.body.pose.y < signed s.body.pose.y
  · obtain ⟨source,mark⟩ := cross down
    have now : here s = v.cut := by omega
    right;refine ⟨stamp.trans now,Int.not_lt.mp (fun lt => gap.2.2 (mark b lt (last now)))⟩
  · rcases high with air|⟨now,above⟩
    · exact Or.inl (.tap air live a q step branch un stamp (Int.not_lt.mp down))
    · exact Or.inr ⟨stamp.trans now,by omega⟩

private theorem pressed (ctx : Certificate u v) (gap : v.gap b)
    (reach : u.reached s) (valid : Active u.world s.body) (live : s.done = false)
    (safe : Guard u v b s) (time : here s ≤ v.cut) (k : Key) :
    Guard u v b (press u.world s k) := by
  let w := u.world
  have still := ctx.still s reach live time
  have off : s.locked = false := by simp [State.done] at live;exact live.1
  have carry (q : State) (eq : press w s k = q) (same : q.held = s.held) (un : q.locked = false)
      (effect : v.includes s.body.pose → Supported w s.target →
        v.includes q.body.pose ∧ Supported w q.target ∧ v.cross s.body.pose q.body.pose) :
      Guard u v b q :=
    tap ctx gap live safe time (.press k) q eq same un (by rw [← eq,here,press_clock];rfl) effect
  have side (dx : Int) (eq : press w s k = shift w s dx) : Guard u v b (shift w s dx) := by
    simp only [shift,show w.instant s = false from still,Bool.false_eq_true,if_false] at eq ⊢
    split
    · exact safe
    · rename_i free;rw [if_neg free] at eq
      apply carry _ eq rfl off
      intro place _
      simp only [Band.includes,Supported,State.target,Band.cross,(after_delay _).1,(after_delay _).2.1,
        Pose.move,Pose.make,Int.add_zero,restore_coord]
      exact ⟨place,.inl trivial,by omega⟩
  have angular (r : Rotation) (key : r ≠ 0) (eq : press w s k = rotate w s r) :
      Guard u v b (rotate w s r) := by
    simp only [rotate,valid.good.kick] at eq ⊢;split
    · exact safe
    · rename_i p i result;rw [result] at eq
      apply carry _ eq rfl off
      intro place _
      obtain ⟨ceiling,cross⟩ := ctx.turn _ place valid.1 r key p i result
      simp only [Band.includes,Supported,State.target,Body.turn,(after_delay _).1,(after_delay _).2.1]
      refine ⟨⟨(kind_turn _ _ _ _ _ result).trans place.1,ceiling⟩,?_,cross⟩
      cases floor : grounded w.board p with
      | true => exact .inr rfl
      | false => exact .inl (by simp [verdict,floor])
  simp only [press,live,Bool.false_eq_true,if_false]
  cases k with
  | left | right => exact side _ (by simp [press,live])
  | cw => exact angular 1 (by decide) (by simp [press,live])
  | ccw => exact angular 3 (by decide) (by simp [press,live])
  | half => exact angular 2 (by decide) (by simp [press,live])
  | soft =>
    apply carry {s with soft:=true} (by simp [press,live]) rfl off
    exact fun place spin => ⟨place,spin,fun h => False.elim (Int.lt_irrefl _ h)⟩
  | drop =>
    dsimp only;split
    · exact safe
    · intro same
      have before := safe same
      rw [if_neg (by simp [off])] at before
      have high := (height ctx gap before.2.2 time).1
      obtain ⟨pos,spin⟩ := Agenda.ray u.world s.body valid 41
      have eq : (lock u.world s).target = Spatial.bottom u.world s.target := by
        simp only [lock,State.target,Spatial.bottom,pos,spin]
      change (lock u.world s).target.key ≠ v.goal.key
      rw [eq]
      exact fun hit => Int.not_lt.mpr (ctx.entrance s.target valid.1 before.2.1 hit) high
  | hold =>
    have fresh := @Air.hold u v.goal.held s reach live
    simp only [swap,still,Bool.false_eq_true,if_false];split
    · exact safe
    · rename_i empty;split
      · rename_i blocked
        apply carry {s with dead:=true} (by simp [w,press,swap,live,empty,blocked]) rfl off
        exact fun place spin => ⟨place,spin,fun h => False.elim (Int.lt_irrefl _ h)⟩
      · rename_i p born
        simp only [press,live,swap,empty,born,still,Bool.false_eq_true,if_false] at fresh
        intro same
        change true = v.goal.held at same
        rw [if_neg (show ¬s.locked = true by simp [off])]
        exact ⟨ctx.birth same.symm p born,Or.inl rfl,Or.inl (fresh (by rw [← same];decide) same)⟩

private theorem through (ctx : Certificate u v) (gap : v.gap b)
    (reach : u.reached s) (valid : Active u.world s.body) (safe : Guard u v b s)
    (l : List Action) (endAt : here (play u.world s l) ≤ v.cut) : Guard u v b (play u.world s l) := by
  induction l generalizing s with
  | nil => exact safe
  | cons a l ih =>
    cases live : s.done with
    | true => unfold play;rw [Dominance.stopped _ _ _ live];exact safe
    | false =>
      let q := (motion u.world).step s a
      have time := Nat.le_trans (Agenda.lower _ _ _) endAt
      have next : here q ≤ v.cut := Nat.le_trans (Agenda.lower _ q l) endAt
      have post : Active u.world q.body := (path u.world s [a] valid).1
      apply ih (s:=q) (reach.extend [a]) post _ endAt
      cases a with
      | press k => exact pressed ctx gap reach valid live safe time k
      | release k =>
        cases k <;> try exact safe
        simp only [q,motion,Motion.step,live,Bool.false_eq_true,if_false]
        have off : s.locked = false := by simp [State.done] at live;exact live.1
        apply tap ctx gap live safe time (.release .soft) {s with soft:=false}
          (by simp [motion,Motion.step,live]) rfl off rfl
        exact fun place spin => ⟨place,spin,fun h => False.elim (Int.lt_irrefl _ h)⟩
      | wait d =>
        cases legal : legalCut s d with
        | false => simpa [q,motion,Motion.step,gravity,legal] using safe
        | true =>
          have earlier : here s < v.cut := by
            simp only [q,motion,Motion.step,here,gravity_clock _ _ _ live legal,endTick] at next
            unfold here;omega
          intro same
          have before := safe ((Approach.gravity_held u.world s d).symm.trans same)
          rw [if_neg (by simp [State.done] at live; simp [live.1])] at before
          obtain ⟨⟨kind,top⟩,tag,air|⟨now,_⟩⟩ := before
          · have high : Above u v b q := Or.inl (.wait air live d legal)
            have fall : Fall u.world s q := waited valid tag live d legal
            split
            · rename_i hit
              have floor := fall.stop hit
              have ray : Spatial.bottom u.world q.target = q.target := by
                simp only [Spatial.bottom,Spatial.ray,State.target,floor,if_true]
              intro target
              have low := ctx.entrance q.target post.1 fall.spin (by rw [ray];exact target)
              exact Int.not_lt.mpr low (height ctx gap high next).1
            · exact ⟨⟨fall.kind.trans kind,Int.le_trans fall.down top⟩,fall.spin,high⟩
          · omega

theorem delayed (ctx : Certificate u v) (gap : v.gap b)
    (valid : Active u.world u.root.1.body) (live : u.root.1.done = false)
    (l : List Action) (hit : (play u.world u.root.1 l).locked)
    (goal : (play u.world u.root.1 l).target.key = v.goal.key) :
    v.cut+1 ≤ here (play u.world u.root.1 l) := by
  apply Nat.succ_le_of_lt;apply Nat.lt_of_not_ge;intro time
  have start : Guard u v b u.root.1 := by
    intro same
    rw [if_neg (by simp [State.done] at live; simp [live.1])]
    exact ⟨(ctx.start same).1,(ctx.start same).2,Or.inl (.root same)⟩
  have same := congrArg (fun k : Spatial.Signature => k.2.2.2) goal
  have safe := through (s:=u.root.1) ctx gap ⟨[],rfl⟩ valid start l time same
  rw [if_pos hit] at safe
  exact safe goal

-- Normalize automatic shifts and retain the actual first-lock timestamp.
theorem run (ctx : Certificate u v) (gap : v.gap b)
    (valid : Active u.world u.root.1.body) (live : u.root.1.done = false)
    {l : List Action} {t : Nat} (hit : Run u.world u.root v.goal l t) :
    (v.cut+1)*5 ≤ t := by
  let tape := normalize (motion u.world) (repeatController u.world) u.root l
  have paid : score v.goal (play u.world u.root.1 tape) = some t := by
    dsimp only [play,tape];rw [normalize_exact];exact hit
  unfold score at paid;split at paid
  · rename_i ok
    obtain ⟨locked,key⟩ := (Bool.and_eq_true ..).mp ok
    have time := delayed ctx gap valid live tape locked (of_decide_eq_true key)
    have eq := Option.some.inj paid
    unfold here at time;omega
  · cases paid

end FirstLock.KickBand
