import Layer

/- Exits::find on the instant branch. Once the last successful tap has
   been chosen the incoming Spin is irrelevant. Store just the origin of
   its source; expansion considers every legal orientation there. -/
namespace FirstLock.Ingress
open Spatial TurnTravel Agenda

structure Table where
  goal : Target
  height : Int
  seen : Coord → Coord → Prop

def Table.marked (a : Table) (p : Pose) := a.seen p.x p.y

def Table.legal (a : Table) (w : World) (p : Pose) :=
  p.piece = a.goal.pose.piece ∧ blocked w.board p = false

def Table.key (a : Table) (w : World) (p : Pose) (spin : Spin) :=
  (bottom w ⟨p,spin,a.goal.held⟩).key

-- Only successful taps. Use the selected SRS test (including test 1),
-- not merely membership in an unordered list of kick offsets.
inductive Tap (w : World) (p : Pose) : Pose → Spin → Prop
  | side (dx : Int) (dir : dx = -1 ∨ dx = 1) (free : blocked w.board (p.move dx 0) = false) :
      Tap w p (p.move dx 0) .plain
  | turn (r : Rotation) (key : r ≠ 0) (q : Pose) (i : Nat)
      (ok : FirstLock.turn w.board p r = some (q,i)) : Tap w p q (verdict w.board q i)

-- Local obligations on the exhausted table. The final ray compares
-- sorted cells, including opposite I/S/Z orientations, and a non-plain
-- verdict only needs testing on support. Intermediate in-place turns
-- require no lookup. No slam source above the launch row is requested.
structure Closed (w : World) (a : Table) : Prop where
  last : ∀ p, a.legal w p → ∀ q spin, Tap w p q spin → (spin = .plain ∨ grounded w.board q) →
    a.key w q spin = a.goal.key → a.marked p
  middle : ∀ p, a.legal w p → ∀ q spin, Tap w p q spin → (p.x,p.y) ≠ (q.x,q.y) →
    a.marked q → a.marked p
  slam : ∀ p, a.legal w p → ∀ dx, dx = -1 ∨ dx = 1 → blocked w.board (p.move dx 0) = false →
    signed p.y ≤ a.height → ∀ q, grounded w.board q → signed q.y < signed p.y →
    Spatial.ray w.board 41 (p.move dx 0) = q → a.marked q → a.marked p
  low : ∀ p, a.legal w p → a.marked p → signed p.y < a.height
  sky : ∀ p, a.legal w p → signed p.y = a.height → ¬a.marked (Spatial.ray w.board 41 p)

variable {w : World} {a : Table} {p q : Pose} {spin : Spin} {s : State}

-- Only the last taps depend on the particular goal of this branch.
theorem Closed.retarget (ok : Closed w a) (z : Target) (piece : z.pose.piece = a.goal.pose.piece)
    (held : z.held = a.goal.held)
    (last : ∀ p, a.legal w p → ∀ q spin, Tap w p q spin → (spin = .plain ∨ grounded w.board q) →
      a.key w q spin = z.key → a.marked p) :
    Closed w {a with goal:=z} := by
  constructor <;> simp only [Table.legal,Table.marked,Table.key,piece,held]
  · exact last
  · exact ok.middle
  · exact ok.slam
  · exact ok.low
  · exact ok.sky

private theorem angular (valid : Active w s.body) (live : s.done = false) {r : Rotation}
    (key : r ≠ 0) {i : Nat}
    (test : turn w.board s.body.pose r = some (q,i)) :
    ∃ k, press w s k = {s with body:=s.body.turn w q i} := by
  have buttons : ∀ d : Rotation, d ≠ 0 → d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases buttons r key with rfl|rfl|rfl
  · exact ⟨.cw,by simp [press,live,rotate,valid.good.kick,test]⟩
  · exact ⟨.half,by simp [press,live,rotate,valid.good.kick,test]⟩
  · exact ⟨.ccw,by simp [press,live,rotate,valid.good.kick,test]⟩

-- With soft released and natural gravity below 20G, any legal face
-- at this origin suffices. The optional reorientation uses SRS test 1;
-- the next tap overwrites its verdict as well as any incoming Spin.
theorem connect (valid : Active w s.body) (live : s.done = false) (off : w.instant s = false)
    (same : p = {s.body.pose with rot:=p.rot}) (free : blocked w.board p = false)
    (tap : Tap w p q spin) :
    ∃ l, l.length ≤ 2 ∧ (play w s l).target = ⟨q,spin,s.held⟩ ∧ (play w s l).now = s.now ∧
      (play w s l).done = false ∧ (play w s l).safe = s.safe := by
  have align : ∃ u : State, (u = s ∨ ∃ k, press w s k = u) ∧ u.body.pose = p ∧
      Active w u.body ∧ u.done = false ∧ w.instant u = false ∧ u.now = s.now ∧
      u.held = s.held ∧ u.safe = s.safe := by
    have options : ∀ a b : Rotation, a = b ∨ b-a ≠ 0 ∧ a+(b-a) = b := by decide
    rcases options s.body.pose.rot p.rot with eq|⟨key,eq⟩
    · exact ⟨s,.inl rfl,by rw [← eq] at same;exact same.symm,valid,live,off,rfl,rfl,rfl⟩
    · have turn1 : turn w.board s.body.pose (p.rot-s.body.pose.rot) = some (p,1) := by
        have zero : s.body.pose.move 0 0 = s.body.pose := by simp [Pose.move,Pose.make,restore_coord]
        simp only [turn,List.enum,List.enumFrom,List.map,zero,eq,← same,List.find?_cons,free,Bool.not_false]
      exact ⟨_,.inr (angular valid live key turn1),by simp only [Body.turn,(after_delay _).1],
        TurnTravel.turned valid _ _ _ turn1,live,off,rfl,rfl,rfl⟩
  obtain ⟨u,path,pos,active,on,still,time,branch,gate⟩ := align
  have step : ∃ k, (press w u k).target = ⟨q,spin,s.held⟩ ∧ (press w u k).now = s.now ∧
      (press w u k).done = false ∧ (press w u k).safe = s.safe := by
    cases tap with
    | side dx dir clear =>
      have move : ∃ k, press w u k = shift w u dx := by
        rcases dir with rfl|rfl
        · exact ⟨.left,by simp [press,on]⟩
        · exact ⟨.right,by simp [press,on]⟩
      obtain ⟨k,act⟩ := move
      refine ⟨k,?_⟩
      simp only [act,shift,pos,clear,still,Bool.false_eq_true,if_false]
      refine ⟨?_,time,on,gate⟩
      simp only [State.target,(after_delay _).1,(after_delay _).2.1,branch]
    | turn _ key _ _ test =>
      rw [← pos] at test
      obtain ⟨k,act⟩ := angular active on key test
      refine ⟨k,?_⟩;rw [act]
      refine ⟨?_,time,on,gate⟩
      simp only [State.target,Body.turn,(after_delay _).1,(after_delay _).2.1,branch]
  obtain ⟨k,result⟩ := step
  rcases path with rfl|⟨j,first⟩
  · exact ⟨[.press k],by simp,result⟩
  · rw [← first] at result
    exact ⟨[.press j,.press k],by simp,result⟩

-- The last shift from the adjacent open column, and the same shift
-- inside a tuck. A blocked tap must not be mistaken for a slam.
theorem touch (valid : Active w s.body) (instant : w.instant s) (dx : Int)
    (free : blocked w.board (s.body.pose.move dx 0) = false) :
    (shift w s dx).target = ⟨Spatial.ray w.board 41 (s.body.pose.move dx 0),.plain,s.held⟩ := by
  let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  have active : Active w b := by
    refine ⟨free,?_⟩
    simp only [b,Body.moved,row_side];exact valid.2
  obtain ⟨pos,tag⟩ := Agenda.ray w b active 41
  simp only [shift,free,instant,if_true,Bool.false_eq_true,if_false,State.target,
    (after_delay _).1,(after_delay _).2.1]
  change Target.mk (slam w 41 b).pose (slam w 41 b).spin s.held = _
  rw [pos,tag]

private theorem fall_y (free : blocked w.board p = false) :
    signed (p.move 0 (-1)).y = signed p.y - 1 := by
  have step := (row_below p (Dominance.clear_y _ _ free).1).1
  simp only [Pose.row,Pose.move,Pose.make] at step ⊢;omega

-- A full ray always stops, so a second hard drop preserves the key.
private theorem landing (free : blocked w.board p = false) :
    let q := Spatial.ray w.board 41 p
    q.piece = p.piece ∧ blocked w.board q = false ∧ grounded w.board q ∧
      (q = p ∨ signed q.y < signed p.y) := by
  suffices ∀ n, Timed.clearance w n p < n →
      let q := Spatial.ray w.board n p
      q.piece = p.piece ∧ blocked w.board q = false ∧ grounded w.board q ∧
        (q = p ∨ signed q.y < signed p.y) from this 41 (room _ free)
  intro n stop
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    cases floor : grounded w.board p with
    | true => rw [Spatial.ray,if_pos floor];exact ⟨rfl,free,floor,.inl rfl⟩
    | false =>
      rw [Timed.clearance,if_neg (by simp [floor])] at stop
      rw [Spatial.ray,if_neg (by simp [floor])]
      obtain ⟨piece,ok,ground,lower⟩ := ih (p:=p.move 0 (-1)) floor (by omega)
      refine ⟨piece,ok,ground,.inr ?_⟩
      have step := fall_y (w:=w) free
      rcases lower with eq|lt
      · rw [eq,step];omega
      · omega

-- If a high slam ends below the launch row, its ray includes a legal
-- pose at that row. Thus an exhausted sky probe rules it out, even if
-- wall kicks have raised the active origin above the snapshot.
theorem crossing (free : blocked w.board p = false) (h : Int) (above : h ≤ signed p.y)
    (below : signed (Spatial.ray w.board 41 p).y < h) :
    ∃ sky, sky.piece = p.piece ∧ blocked w.board sky = false ∧ signed sky.y = h ∧
      Spatial.ray w.board 41 sky = Spatial.ray w.board 41 p := by
  have dist := Int.toNat_of_nonneg (show 0 ≤ signed p.y - h by omega)
  generalize (signed p.y-h).toNat = n at dist
  induction n generalizing p with
  | zero => exact ⟨p,rfl,free,by omega,rfl⟩
  | succ n ih =>
    have air : grounded w.board p = false := by
      cases g : grounded w.board p
      · rfl
      · rw [Spatial.ray,if_pos g] at below;omega
    have fits : 1 ≤ Timed.clearance w 41 p := by
      rw [Timed.clearance,if_neg (by simp [air])];omega
    have eq : Spatial.ray w.board 41 (p.move 0 (-1)) = Spatial.ray w.board 41 p :=
      congrArg Target.pose (Layer.projected (q:=⟨p,.plain,false⟩) free (.inl rfl) 1 fits)
    have next := fall_y (w:=w) free
    obtain ⟨sky,piece,ok,y,last⟩ := ih (p:=p.move 0 (-1)) air (by omega) (by rwa [eq]) (by omega)
    exact ⟨sky,piece,ok,y,last.trans eq⟩

private structure Outside (w : World) (a : Table) (p : Pose) (spin : Spin) : Prop where
  kind : p.piece = a.goal.pose.piece
  unseen : ¬a.marked p
  miss : a.key w p spin ≠ a.goal.key
  support : spin = .plain ∨ grounded w.board p

private theorem tapped (ok : Closed w a) (legal : a.legal w p) (absent : ¬a.marked p)
    (tap : Tap w p q spin) : Outside w a q spin := by
  have support : spin = .plain ∨ grounded w.board q := by
    cases tap with
    | side => exact .inl rfl
    | turn _ _ q _ _ =>
      cases floor : grounded w.board q
      · exact .inl (by simp [verdict,floor])
      · exact .inr rfl
  refine ⟨?_,?_,fun hit => absent (ok.last p legal q spin tap support hit),support⟩
  · cases tap with
    | side => exact legal.1
    | turn _ _ _ _ test => exact (kind_turn _ _ _ _ _ test).trans legal.1
  · intro marked
    by_cases same : (p.x,p.y) = (q.x,q.y)
    · exact absent (by simp only [Table.marked,(Prod.mk.inj same).1,(Prod.mk.inj same).2];exact marked)
    · exact absent (ok.middle _ legal _ _ tap same marked)

-- A final soft-held shift has exactly the ordinary shift's projection.
-- Only an intermediate slam needs the extra reverse edge.
private theorem plunged (ok : Closed w a) (free : blocked w.board p = false)
    (before : Outside w a p .plain)
    (short : signed p.y < a.height → ∀ q, grounded w.board q → signed q.y < signed p.y →
      Spatial.ray w.board 41 p = q → ¬a.marked q) :
    Outside w a (Spatial.ray w.board 41 p) .plain := by
  obtain ⟨piece,legal,floor,down⟩ := landing (w:=w) free
  have kind := piece.trans before.kind
  refine ⟨kind,?_,?_,.inl rfl⟩
  · intro marked
    by_cases high : a.height ≤ signed p.y
    · obtain ⟨sky,k,open',height,last⟩ := crossing free a.height high (ok.low _ ⟨kind,legal⟩ marked)
      exact ok.sky _ ⟨k.trans before.kind,open'⟩ height (by rw [last];exact marked)
    · rcases down with same|lower
      · exact before.unseen (by rwa [same] at marked)
      · exact short (Int.lt_of_not_ge high) _ floor lower rfl marked
  · have eq : Spatial.ray w.board 41 (Spatial.ray w.board 41 p) = Spatial.ray w.board 41 p := by
      rw [Spatial.ray,if_pos floor]
    simpa only [Table.key,bottom,eq] using before.miss

-- Check only the actual starting pose (or the actual replacement
-- returned by spawn). Its own plain hard drop is a direct landing,
-- never one of the extra goals passed to the reverse search.
def Fresh (w : World) (a : Table) (p : Pose) :=
  p.piece = a.goal.pose.piece ∧ signed p.y = a.height ∧ a.key w p .plain ≠ a.goal.key

def Birth (w : World) (a : Table) :=
  ∀ p, w.replacement.bind (fun k => spawn w.board k w.lastClear) = some p → Fresh w a p

structure Start (w : World) (a : Table) (s : State) : Prop where
  active : Active w s.body
  live : s.done = false
  current : s.held = a.goal.held → Fresh w a s.body.pose ∧ s.body.spin = .plain
  hold : s.held ≠ a.goal.held → a.goal.held → Birth w a

private theorem fresh (ok : Closed w a) (free : blocked w.board p = false)
    (start : Fresh w a p) : Outside w a p .plain := by
  refine ⟨start.1,fun marked => ?_,start.2.2,.inl rfl⟩
  exact Int.ne_of_lt (ok.low p ⟨start.1,free⟩ marked) start.2.1

-- A mismatch either cannot be repaired or requires a successful Hold.
-- In the latter case we need no geometric assumptions on the old piece.
private def Guard (w : World) (a : Table) (s : State) :=
  if s.locked then s.target.key ≠ a.goal.key
  else if s.held = a.goal.held then Outside w a s.body.pose s.body.spin
  else a.goal.held → Birth w a

private theorem shifted (ok : Closed w a) (valid : Active w s.body) (un : s.locked = false)
    (safe : Guard w a s) (dx : Int) (dir : dx = -1 ∨ dx = 1) : Guard w a (shift w s dx) := by
  simp only [shift];split
  · exact safe
  · rename_i pass
    simp only [Guard,un,Bool.false_eq_true,if_false] at safe ⊢
    split at safe <;> rename_i branch
    · rw [if_pos branch]
      let p := s.body.pose.move dx 0
      have free : blocked w.board p = false := (Bool.not_eq_true ..).mp pass
      have legal : a.legal w s.body.pose := ⟨safe.kind,valid.1⟩
      have site := tapped ok legal safe.unseen (.side dx dir free)
      simp only [(after_delay _).1,(after_delay _).2.1]
      split
      · rename_i instant
        have dest := touch valid instant dx free
        simp only [shift,if_neg pass,if_pos instant,State.target,(after_delay _).1,
          (after_delay _).2.1,Target.mk.injEq] at dest
        rw [dest.1,dest.2.1]
        apply plunged ok free site
        have y : p.y = s.body.pose.y := by simp [p,Pose.move,Pose.make,restore_coord]
        intro low q floor lower last marked
        change signed p.y < a.height at low
        change signed q.y < signed p.y at lower
        rw [y] at low lower
        exact safe.unseen (ok.slam _ legal dx dir free (Int.le_of_lt low) q floor lower last marked)
      · exact site
    · rw [if_neg branch];exact safe

private theorem rotated (ok : Closed w a) (valid : Active w s.body) (un : s.locked = false)
    (safe : Guard w a s) (r : Rotation) (key : r ≠ 0) : Guard w a (rotate w s r) := by
  simp only [rotate,valid.good.kick];split
  · exact safe
  · rename_i q i test
    simp only [Guard,un,Bool.false_eq_true,if_false,Body.turn,(after_delay _).1,
      (after_delay _).2.1] at safe ⊢
    split at safe <;> rename_i branch
    · rw [if_pos branch]
      exact tapped ok ⟨safe.kind,valid.1⟩ safe.unseen (.turn r key q i test)
    · rw [if_neg branch];exact safe

private theorem swapped (ok : Closed w a) (un : s.locked = false) (safe : Guard w a s) :
    Guard w a (swap w s) := by
  simp only [swap];split
  · exact safe
  · rename_i unused
    split
    · exact safe
    · rename_i p born
      simp only [Guard,un,Bool.false_eq_true,if_false] at safe ⊢
      split
      · rename_i branch
        rw [if_neg (by rwa [← branch])] at safe
        have start := safe branch.symm p born
        have free : blocked w.board p = false := by
          cases h : w.replacement with
          | none => simp [h] at born
          | some k =>
            rw [h] at born
            change spawn w.board k w.lastClear = some p at born
            unfold spawn at born
            generalize List.map _ _ = xs at born
            clear start
            induction xs with
            | nil => cases born
            | cons x _ ih =>
              rw [List.find?_cons] at born;split at born
              · rename_i pass;cases born;simpa using pass
              · exact ih born
        have site := fresh ok free start
        split
        · let b : Body := ⟨p,Scalar.int p.row-Scalar.frac 4 100,p.y,.plain,0,0,0,0⟩
          have active : Active w b :=
            regular_active free (Dominance.interior_regular b (interior_spawn p))
          obtain ⟨pos,tag⟩ := Agenda.ray w b active 41
          change Outside w a (slam w 41 b).pose (slam w 41 b).spin
          rw [pos,tag]
          exact plunged ok free site (fun low => False.elim (Int.ne_of_lt low start.2.1))
        · exact site
      · rename_i no;exact fun yes => False.elim (no yes.symm)

private theorem pressed (ok : Closed w a) (valid : Active w s.body) (live : s.done = false)
    (safe : Guard w a s) (k : Key) : Guard w a (press w s k) := by
  have un : s.locked = false := by simp [State.done] at live;exact live.1
  simp only [press,live,Bool.false_eq_true,if_false]
  cases k with
  | left => exact shifted ok valid un safe _ (.inl rfl)
  | right => exact shifted ok valid un safe _ (.inr rfl)
  | cw | ccw | half => exact rotated ok valid un safe _ (by decide)
  | hold => exact swapped ok un safe
  | soft => exact safe
  | drop =>
    dsimp only;split
    · exact safe
    · change (lock w s).target.key ≠ a.goal.key
      intro hit
      have same : s.held = a.goal.held := congrArg (fun k : Signature => k.2.2.2) hit
      rw [Guard,if_neg (by simp [un]),if_pos same] at safe
      obtain ⟨pos,tag⟩ := Agenda.ray w s.body valid 41
      apply safe.miss
      simp only [lock,State.target,pos,tag,same] at hit
      exact hit

private theorem initial (ok : Closed w a) (start : Start w a s) : Guard w a s := by
  have on := start.live
  simp [State.done] at on
  rw [Guard,if_neg (by simp [on.1])]
  split
  · rename_i branch
    obtain ⟨init,plain⟩ := start.current branch
    rw [plain];exact fresh ok start.active.1 init
  · exact start.hold (by assumption)

-- A winning tape has a first legal wait. The entire preceding button
-- sequence preserves the clock, the actual gravity and the exclusion.
private theorem escape (ok : Closed w a) (valid : Active w s.body) (safe : Guard w a s)
    (l : List Action) (locked : (play w s l).locked) (hit : (play w s l).target.key = a.goal.key) :
    ∃ q d tail, q.now = s.now ∧ q.gravity = s.gravity ∧ Active w q.body ∧ Guard w a q ∧
      q.done = false ∧ legalCut q d ∧ play w s l = play w (gravity w q d) tail := by
  induction l generalizing s with
  | nil =>
    change s.locked = true at locked
    rw [Guard,if_pos locked] at safe
    exact False.elim (safe hit)
  | cons action l ih =>
    cases live : s.done with
    | true =>
      unfold play at locked hit
      rw [Dominance.stopped _ _ _ live] at locked hit
      rw [Guard,if_pos locked] at safe
      exact False.elim (safe hit)
    | false =>
      let p := (motion w).step s action
      have step : (p.now = s.now ∧ Guard w a p) ∨ ∃ d, legalCut s d ∧ p = gravity w s d := by
        cases action with
        | press k => exact .inl ⟨press_clock ..,pressed ok valid live safe k⟩
        | release k =>
          left
          cases k <;> try exact ⟨rfl,safe⟩
          simpa [p,motion,Motion.step,live] using safe
        | wait d =>
          cases legal : legalCut s d
          · left;simpa [p,motion,Motion.step,gravity,legal] using safe
          · exact .inr ⟨d,legal,rfl⟩
      rcases step with ⟨time,guard⟩|⟨d,cut,eq⟩
      · obtain ⟨active,rate⟩ := path w s [action] valid
        obtain ⟨q,d,tail,now,g,rest⟩ := ih (s:=p) active guard locked hit
        exact ⟨q,d,tail,now.trans time,g.trans (rate time),rest⟩
      · refine ⟨s,d,l,rfl,rfl,valid,safe,live,cut,?_⟩
        change play w p l = _
        rw [eq]

private theorem later (ok : Closed w a) (valid : Active w s.body) (safe : Guard w a s)
    (l : List Action) (locked : (play w s l).locked) (hit : (play w s l).target.key = a.goal.key) :
    here s < here (play w s l) := by
  obtain ⟨q,d,tail,time,_,_,_,on,cut,eq⟩ := escape ok valid safe l locked hit
  rw [eq]
  apply Nat.lt_of_lt_of_le _ (Agenda.lower ..)
  rw [here,here,gravity_clock _ _ _ on cut,endTick,time];omega

-- No assumption on soft state or timing is needed for exclusion: both
-- the ordinary and instantaneous shift are covered at every press.
theorem delayed (ok : Closed w a) (start : Start w a s) (l : List Action)
    (locked : (play w s l).locked) (hit : (play w s l).target.key = a.goal.key) :
    here s < here (play w s l) :=
  later ok start.active (initial ok start) l locked hit

private theorem cut_lower {g : Game} {z : Target} (d : Fin 10)
    (delay : ∀ l, (play w g.1 l).locked → (play w g.1 l).target.key = z.key →
      here g.1 + d.val + 1 ≤ here (play w g.1 l))
    {l : List Action} {t : Nat} (hit : Run w g z l t) : endTick g.1 d ≤ t := by
  let tape := normalize (motion w) (repeatController w) g l
  have paid : score z (play w g.1 tape) = some t := by
    dsimp only [play,tape];rw [normalize_exact];exact hit
  unfold score at paid;split at paid
  · rename_i result
    obtain ⟨locked,key⟩ := (Bool.and_eq_true ..).mp result
    have later := delay tape locked (of_decide_eq_true key)
    have time := Option.some.inj paid
    unfold endTick;unfold here at later;omega
  · cases paid

private theorem attained {g : Game} {z : Target} {c : Claim}
    (tape : checkTape w g c) (goal : c.z.key = z.key)
    (bound : ∀ {l t}, Run w g z l t → c.time ≤ t) :
    ∃ l, search w g c.z = some (c.time,l) := by
  obtain ⟨t,l,sol,le⟩ := checked_upper_bound w g c tape
  have lo := bound (allowed_run w g z l t (same_key goal (search_sound w g c.z t l sol)))
  exact ⟨l,by rwa [Nat.le_antisymm lo le]⟩

theorem run {g : Game} (ok : Closed w a) (start : Start w a g.1) {l : List Action} {t : Nat}
    (hit : Run w g a.goal l t) : endTick g.1 0 ≤ t :=
  cut_lower 0 (delayed ok start) hit

-- A replayed witness on the next cut therefore certifies the optimum
-- of the full search, including automatic shifts and all opening choices.
theorem earliest {g : Game} (ok : Closed w a) (start : Start w a g.1) (c : Claim)
    (tape : checkTape w g c) (goal : c.z.key = a.goal.key) (next : c.time = endTick g.1 0) :
    ∃ l, search w g c.z = some (c.time,l) := by
  apply attained tape goal;intro l t hit;rw [next];exact run ok start hit

-- The second table changes only the origin bitmap. Its seeds are the
-- old bitmap (n = 0), two unobstructed rows above each legal face,
-- and the whole open column above a supported face.
structure Lift (w : World) (a : Table) (seen : Coord → Coord → Prop) : Prop where
  exits : Closed w a
  entry : Closed w {a with seen}
  rise : ∀ p, a.legal w p → ∀ n, n ≤ Timed.clearance w 41 p →
    let q := Spatial.ray w.board n p
    (n ≤ 2 ∨ grounded w.board q) → a.marked q → seen p.x p.y

variable {seen : Coord → Coord → Prop}

theorem Lift.retarget (ok : Lift w a seen) (z : Target) (piece : z.pose.piece = a.goal.pose.piece)
    (held : z.held = a.goal.held)
    (last : ∀ p, a.legal w p → ∀ q spin, Tap w p q spin → (spin = .plain ∨ grounded w.board q) →
      a.key w q spin = z.key → a.marked p) : Lift w {a with goal:=z} seen := by
  refine ⟨ok.exits.retarget z piece held last,ok.entry.retarget z piece held ?_,?_⟩
  · intro p legal q spin tap support hit
    exact ok.rise p legal 0 (Nat.zero_le _) (.inl (by decide)) (last p legal q spin tap support hit)
  · simp only [Table.legal,Table.marked,piece];exact ok.rise

-- Track any one cell of the face, rather than bounding the origin.
-- The same cell stays in rows 0..38 all the way down the column.
private theorem ceiling (free : blocked w.board p = false) : Timed.clearance w 41 p < 39 := by
  have cell (p : Pose) (ok : blocked w.board p = false) (x y : Int) (mem : (x,y) ∈ p.piece.shape) :
      let h := signed p.y + (orient p.piece p.rot x y).2
      0 ≤ h ∧ h < 39 := by
    have inside : ¬blocked w.board p := by simp [ok]
    rw [blocked,List.any_eq_true] at inside
    dsimp only;apply Classical.byContradiction;intro bad
    apply inside
    refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
    simp only [occupied,Bool.or_eq_true,decide_eq_true_eq];omega
  have bound (n : Nat) (p : Pose) (ok : blocked w.board p = false)
      (x y : Int) (mem : (x,y) ∈ p.piece.shape) :
      (Timed.clearance w n p:Int) ≤ signed p.y + (orient p.piece p.rot x y).2 := by
    induction n generalizing p with
    | zero => exact (cell p ok x y mem).1
    | succ n ih =>
      cases floor : grounded w.board p
      · rw [Timed.clearance,if_neg (by simp [floor])]
        have down := ih (p.move 0 (-1)) floor mem
        rw [fall_y (w:=w) ok] at down
        change _ ≤ _ + (orient p.piece p.rot x y).2 at down;omega
      · rw [Timed.clearance,if_pos floor];exact (cell p ok x y mem).1
  have existsCell (k : Kind) : ∃ x y, (x,y) ∈ k.shape := by
    cases k <;> exact ⟨_,_,List.mem_cons_self ..⟩
  obtain ⟨x,y,mem⟩ := existsCell p.piece
  have := Int.lt_of_le_of_lt (bound 41 p free x y mem) (cell p free x y mem).2
  omega

-- The physical row is exactly the ray prefix used by rise. A positive
-- displacement clears Spin, and consuming the clearance means support.
private theorem column (z : Target) (n k : Nat) (fits : n ≤ Timed.clearance w k z.pose)
    (stop : Timed.clearance w k z.pose < k) :
    let q := row z n
    q.held = z.held ∧ q.pose.piece = z.pose.piece ∧ q.pose = Spatial.ray w.board n z.pose ∧
    q.spin = (if n = 0 then z.spin else .plain) ∧
    (n = Timed.clearance w k z.pose → grounded w.board q.pose) := by
  induction n generalizing z k with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro end'
    cases k with
    | zero => omega
    | succ k =>
      cases floor : grounded w.board z.pose
      · rw [Timed.clearance,if_neg (by simp [floor])] at end';omega
      · exact floor
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases floor : grounded w.board z.pose with
      | true => rw [Timed.clearance,if_pos floor] at fits;omega
      | false =>
        rw [Timed.clearance,if_neg (by simp [floor])] at fits stop
        obtain ⟨held,piece,pos,tag,ground⟩ := ih (below z) k (Nat.le_of_succ_le_succ fits)
          (Nat.lt_of_succ_lt_succ stop)
        simp only [row,Spatial.ray,Timed.clearance,floor,Bool.false_eq_true,if_false]
        refine ⟨held,piece,pos,?_,fun eq => ground (Nat.succ.inj eq)⟩
        rw [tag];simp [below]

-- Evaluate the padded binary64 envelopes for all acceleration counts.
-- At 3G even 33 extra turns leave the natural distance below two rows.
-- SDF infinity exceeds the entire height available to a falling face.
open Scalar in
set_option maxRecDepth 4096 in
private theorem limits (s : State) :
    (high 41 false 3 (boost s)).units < 2*(scale:Int) ∧
    39*(scale:Int) ≤ (low 41 true 0 (boost s)).units := by
  have check : ∀ i : Fin 34, (high 41 false 3 i.val).units < 2*(scale:Int) ∧
      39*(scale:Int) ≤ (low 41 true 0 i.val).units := by decide
  exact check ⟨boost s,by unfold boost;omega⟩

-- Only this wait uses the old rate. The first tap or slam after it
-- uses the new state, including any increment at the frame boundary.
private theorem advance (ok : Lift w a seen) (valid : Active w s.body) (live : s.done = false)
    (safe : Guard w {a with seen} s) (cut : legalCut s 0) (aligned : s.now.val%5 = 0)
    (sdf : w.handling.sdf = 41) (nonneg : 0 ≤ s.gravity) (slow : s.gravity ≤ 3) :
    Guard w a (gravity w s 0) := by
  obtain ⟨n,r⟩ := physical s valid live cut aligned ⟨41,by decide,by decide,sdf⟩
    0 3 (by decide) nonneg slow false (by simp)
  obtain ⟨held,piece,pos,tag,ground⟩ := column (w:=w) s.target n 41 r.fits (room _ valid.1)
  have reach : n ≤ 2 ∨ grounded w.board (row s.target n).pose := by
    rcases Nat.eq_or_lt_of_le r.fits with stop|air
    · exact .inr (ground stop)
    left
    have up := r.upper
    have down := r.air air
    obtain ⟨hi,lo⟩ := limits s
    rw [sdf] at up down
    cases soft : s.soft
    · rw [soft] at up;simp [reserve,Scalar.scale] at up hi;omega
    · have height := ceiling (w:=w) valid.1
      rw [soft] at down;simp [Scalar.scale] at down lo;omega
  have same : (gravity w s 0).held = s.held := (congrArg Target.held r.vertex).trans held
  have un : s.locked = false := by simp [State.done] at live;exact live.1
  simp only [Guard,un,Bool.false_eq_true,if_false] at safe ⊢
  by_cases branch : s.held = a.goal.held
  · rw [if_pos branch] at safe
    have miss : (bottom w (gravity w s 0).target).key ≠ a.goal.key := by
      rw [r.vertex,Layer.projected (w:=w) (q:=s.target) valid.1 safe.support n r.fits]
      simp only [State.target,branch];exact safe.miss
    split
    · rename_i locked
      have floor : grounded w.board (gravity w s 0).target.pose := by
        rw [r.vertex];exact ground (r.natural locked)
      rw [bottom,Spatial.ray,if_pos floor] at miss
      exact miss
    · rw [if_pos (same.trans branch)]
      change Outside w a (gravity w s 0).target.pose (gravity w s 0).target.spin
      rw [r.vertex]
      refine ⟨piece.trans safe.kind,?_,?_,?_⟩
      · rw [pos] at reach ⊢
        exact fun mark => safe.unseen (ok.rise _ ⟨safe.kind,valid.1⟩ n r.fits reach mark)
      · rw [r.vertex] at miss
        have held' : (row s.target n).held = a.goal.held := held.trans branch
        simpa only [Table.key,bottom,held'] using miss
      · cases n with
        | zero => exact safe.support
        | succ n => exact .inl (by simp [tag])
  · rw [if_neg branch] at safe
    split
    · intro hit
      exact branch (same.symm.trans (congrArg (fun k : Signature => k.2.2.2) hit))
    · rw [if_neg (by rwa [same])];exact safe

-- A longer first wait pays both beats by itself. At exactly one beat
-- the smaller table excludes all remaining buttons and natural locks.
theorem delayed_two (ok : Lift w a seen) (start : Start w a s) (aligned : s.now.val%5 = 0)
    (sdf : w.handling.sdf = 41) (nonneg : 0 ≤ s.gravity) (slow : s.gravity ≤ 3)
    (l : List Action) (locked : (play w s l).locked) (hit : (play w s l).target.key = a.goal.key) :
    here s + 2 ≤ here (play w s l) := by
  have entry : Start w {a with seen} s := ⟨start.active,start.live,start.current,start.hold⟩
  obtain ⟨q,d,tail,time,g,valid,safe,on,cut,eq⟩ :=
    escape ok.entry start.active (initial ok.entry entry) l locked hit
  rw [eq] at locked hit ⊢
  have clock : here (gravity w q d) = here s + d.val + 1 := by
    rw [here,here,gravity_clock _ _ _ on cut,endTick,time];omega
  by_cases short : d = 0
  · subst d
    have guard := advance ok valid on safe cut (by rwa [time]) sdf (by rwa [g]) (by rwa [g])
    have next := later (s:=gravity w q 0) ok.exits (path w q [.wait 0] valid).1 guard tail locked hit
    omega
  · have step := Agenda.lower w (gravity w q d) tail
    have pos : d.val ≠ 0 := fun h => short (Fin.ext h)
    omega

theorem run_two {g : Game} (ok : Lift w a seen) (start : Start w a g.1) (aligned : g.1.now.val%5 = 0)
    (sdf : w.handling.sdf = 41) (nonneg : 0 ≤ g.1.gravity) (slow : g.1.gravity ≤ 3)
    {l : List Action} {t : Nat} (hit : Run w g a.goal l t) : endTick g.1 1 ≤ t :=
  cut_lower 1 (delayed_two ok start aligned sdf nonneg slow) hit

theorem earliest_two {g : Game} (ok : Lift w a seen) (start : Start w a g.1)
    (aligned : g.1.now.val%5 = 0) (sdf : w.handling.sdf = 41)
    (nonneg : 0 ≤ g.1.gravity) (slow : g.1.gravity ≤ 3)
    (c : Claim) (tape : checkTape w g c) (goal : c.z.key = a.goal.key) (next : c.time = endTick g.1 1) :
    ∃ l, search w g c.z = some (c.time,l) := by
  apply attained tape goal;intro l t hit;rw [next]
  exact run_two ok start aligned sdf nonneg slow hit

end FirstLock.Ingress
