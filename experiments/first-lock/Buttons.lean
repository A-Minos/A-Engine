import Band

namespace FirstLock.Timed
open Scalar Spatial

def under (w : World) (instant : Bool) (m : Mark) :=
  if instant then plunge w 41 m else m

-- Compile the board-dependent part of each button once per target.
-- Only the counter update depends on the incoming band.
structure Move where
  apply : Band → Mark

-- In instant gravity the same horizontal tap can cross several rows.
-- Precompute its path but apply every record-low update in order.
def dropMove (w : World) : Nat → Target → Move
  | 0,q => ⟨Mark.mk q⟩
  | n+1,q =>
    if grounded w.board q.pose then ⟨Mark.mk q⟩ else
    let p := q.pose.move 0 (-1)
    let rest := dropMove w n ⟨p,.plain,q.held⟩
    ⟨fun a => rest.apply (a.fell p.y)⟩

private theorem drop_eq (w : World) (n : Nat) (q : Target) (a : Band) :
    (dropMove w n q).apply a = plunge w n ⟨q,a⟩ := by
  induction n generalizing q a with
  | zero => rfl
  | succ n ih =>
    simp only [dropMove,plunge,Mark.below]
    split
    · rfl
    · exact ih _ _

def sideMove (w : World) (q : Target) (instant : Bool) (dx : Int) : Move :=
  let p := q.pose.move dx 0
  if blocked w.board p then ⟨Mark.mk q⟩ else
  let dest := Target.mk p .plain q.held
  let fall := if instant then dropMove w 41 dest else ⟨Mark.mk dest⟩
  ⟨fun a => fall.apply a.moved⟩

-- Most targets can rotate in place. Build the kick candidates only if
-- that first test collides.
private def tryTurn (b : Board) (p : Pose) (r : Rotation) :=
  let q := {p with rot := p.rot + r}
  if blocked b q then turn b p r else some (q,1)

private theorem tryTurn_eq (b : Board) (p : Pose) (r : Rotation) :
    tryTurn b p r = turn b p r := by
  have zero : p.move 0 0 = p := by simp [Pose.move,Pose.make,restore_coord]
  simp only [tryTurn];split
  · rfl
  · rename_i free
    simp only [turn,List.enum,List.enumFrom,List.map,zero,List.find?_cons,
      Bool.eq_false_iff.mpr free,Bool.not_false]

def turnMove (w : World) (q : Target) (r : Rotation) : Move :=
  match tryTurn w.board q.pose r with
  | none => ⟨Mark.mk q⟩
  | some (p,n) =>
    let dest := Target.mk p (verdict w.board p n) q.held
    ⟨fun a => ⟨dest,a.turned n⟩⟩

-- The spawned mark, including its instant descent, is independent of
-- both the incoming target and its counters.
def spawnMove (w : World) (instant : Bool) : Option Move :=
  match w.replacement.bind (fun k => spawn w.board k w.lastClear) with
  | none => none
  | some p =>
    let dest := under w instant ⟨⟨p,.plain,true⟩,⟨p.y,960000,960000,0,0,0,0,0,true,false⟩⟩
    some ⟨fun _ => dest⟩

def swapMove (q : Target) (spawned : Option Move) : Move :=
  if q.held then ⟨Mark.mk q⟩ else spawned.getD ⟨Mark.mk q⟩

def along (w : World) (m : Mark) (instant : Bool) (dx : Int) := (sideMove w m.q instant dx).apply m.band
def angular (w : World) (m : Mark) (r : Rotation) := (turnMove w m.q r).apply m.band
def replace (w : World) (m : Mark) (instant : Bool) := (swapMove m.q (spawnMove w instant)).apply m.band

def push (w : World) (m : Mark) (instant : Bool) : Key → Mark
  | .left => along w m instant (-1)
  | .right => along w m instant 1
  | .cw => angular w m 1
  | .half => angular w m 2
  | .ccw => angular w m 3
  | .hold => replace w m instant
  | .drop | .soft => m

variable {w : World} {xs : Rows Target} {ys : List Signature} {s : State} {m : Mark}

private theorem settled (ok : Closed w xs ys) (instant : Bool) (b : Body) (held : Bool)
    (h : m.Fits b held) (mem : xs.has m.q) (plain : m.q.spin = .plain) :
    (under w instant m).Fits (if instant then slam w 41 b else b) held := by
  unfold under;split
  · exact plunged ok _ h mem plain
  · exact h

private theorem side (ok : Closed w xs ys) (h : m.Fits s.body s.held)
    (dx : Int) (free : xs.has (Spatial.side w s.target dx)) :
    (along w m (w.instant s) dx).Fits (shift w s dx).body (shift w s dx).held := by
  simp only [along,sideMove,h.1,shift]
  split
  · exact ⟨rfl,h.2⟩
  · rename_i legal
    simp only [Spatial.side,State.target,legal,if_false] at free
    let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    let next : Mark := ⟨⟨b.pose,.plain,s.held⟩,m.band.moved⟩
    have f : next.Fits b s.held := ⟨rfl,Band.side h.2 dx⟩
    obtain ⟨loc,band⟩ := settled ok (w.instant s) b s.held f free rfl
    have eq : (if w.instant s then dropMove w 41 next.q else ⟨Mark.mk next.q⟩).apply next.band =
        under w (w.instant s) next := by
      unfold under;split
      · exact drop_eq ..
      · rfl
    rw [eq]
    refine ⟨?_,Band.delayed band⟩
    simp only [(after_delay _).1,(after_delay _).2.1];exact loc

private theorem swap_fit (ok : Closed w xs ys) (h : m.Fits s.body s.held) (mem : xs.has m.q) :
    (swap w s).dead = true ∨ (replace w m (w.instant s)).Fits (swap w s).body (swap w s).held := by
  have member := (ok _ mem).2.1 .hold
  simp only [replace,swapMove,spawnMove,h.1,swap] at *
  split
  · right;exact ⟨rfl,h.2⟩
  · rename_i un
    split
    · exact .inl rfl
    · rename_i p legal
      simp only [edge,h.1,un,if_false,legal] at member
      let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
      let birth : Mark := ⟨⟨p,.plain,true⟩,⟨p.y,960000,960000,0,0,0,0,0,true,false⟩⟩
      have f : birth.Fits b true := by
        refine ⟨rfl,?_,960000,Int.le_refl _,Int.le_refl _,by decide,by decide,
          (Micro.spawn p).inside (by decide) (by decide),Micro.spawn p⟩
        simp [Band.Counts,b,birth]
      rw [legal]
      exact Or.inr (settled ok (w.instant s) b true f member rfl)

private theorem turn_fit (h : m.Fits s.body s.held) (r : Rotation) :
    (angular w m r).Fits (rotate w s r).body (rotate w s r).held := by
  have inside : Interior s.body := by obtain ⟨_,_,_,p⟩ := h.2.2;exact p.inside
  simp only [angular,turnMove,tryTurn_eq,h.1,rotate,inside.kick]
  cases ok : turn w.board s.body.pose r with
  | none => exact ⟨rfl,h.2⟩
  | some val =>
    obtain ⟨p,n⟩ := val
    refine ⟨?_,Band.twist h.2 r p n ok⟩
    have facts := interior_turn w s.body inside r p n ok
    simp only [facts.2.1,facts.2.2]

theorem press_safety (w : World) (s : State) (on : s.done = false) (k : Key) :
    (press w s k).safe = s.safe ∧ ((press w s k).locked = true → s.safe.val = 0) := by
  have un : s.locked = false := by cases eq : s.locked <;> simp [State.done,eq] at on ⊢
  cases k <;> simp only [press,on,Bool.false_eq_true,if_false,shift,rotate,swap,lock]
  all_goals repeat' split
  all_goals simp [un] <;> omega

theorem pressing (ok : Closed w xs ys) (h : m.Fits s.body s.held) (mem : xs.has m.q)
    (on : s.done = false) (k : Key) :
    let z := press w s k
    z.gravity = s.gravity ∧ ((z.dead = true ∧ z.locked = false) ∨
      if z.locked then z.target = bottom w m.q else (push w m (w.instant s) k).Fits z.body z.held) := by
  have un : s.locked = false := by cases eq : s.locked <;> simp [State.done,eq] at on ⊢
  have horizontal (dx : Int) (child : xs.has (Spatial.side w s.target dx)) :
      (shift w s dx).gravity = s.gravity ∧ (((shift w s dx).dead = true ∧ (shift w s dx).locked = false) ∨
        if (shift w s dx).locked then (shift w s dx).target = bottom w m.q else
          (along w m (w.instant s) dx).Fits (shift w s dx).body (shift w s dx).held) := by
    have eq : (shift w s dx).gravity = s.gravity ∧ (shift w s dx).locked = false := by
      simp only [shift]; split <;> exact ⟨rfl,un⟩
    rw [if_neg (by simp [eq.2])]
    exact ⟨eq.1,Or.inr (side ok h dx child)⟩
  have turn (r : Rotation) : (rotate w s r).gravity = s.gravity ∧
      (((rotate w s r).dead = true ∧ (rotate w s r).locked = false) ∨ if (rotate w s r).locked then (rotate w s r).target = bottom w m.q
        else (angular w m r).Fits (rotate w s r).body (rotate w s r).held) := by
    have eq : (rotate w s r).gravity = s.gravity ∧ (rotate w s r).locked = false := by
      simp only [rotate]; split <;> exact ⟨rfl,un⟩
    rw [if_neg (by simp [eq.2])]
    exact ⟨eq.1,Or.inr (turn_fit h r)⟩
  have next := (ok _ mem).2.1
  rw [h.1] at next
  simp only [press,on,Bool.false_eq_true,if_false]
  cases k with
  | left => exact horizontal (-1) (next .left)
  | right => exact horizontal 1 (next .right)
  | cw => exact turn 1
  | ccw => exact turn 3
  | half => exact turn 2
  | soft => simp only [push,un,Bool.false_eq_true,if_false];exact ⟨trivial,Or.inr h⟩
  | hold =>
    have eq : (swap w s).gravity = s.gravity ∧ (swap w s).locked = false := by
      simp only [swap];split <;> first | exact ⟨rfl,un⟩ | split <;> exact ⟨rfl,un⟩
    dsimp only
    rw [if_neg (by simp [eq.2])]
    exact ⟨eq.1,(swap_fit ok h mem).imp_left fun d => ⟨d,eq.2⟩⟩
  | drop =>
    dsimp only
    split
    · simp only [push,un,Bool.false_eq_true,if_false];exact ⟨trivial,Or.inr h⟩
    · obtain ⟨_,_,_,phase⟩ := h.2.2
      rw [h.1] at mem
      obtain ⟨_,pos,sp,_⟩ := slide ok 41 s.body s.body.spin s.held phase.inside mem
      simp only [lock,if_true,State.target,bottom,pos,sp,h.1];exact ⟨trivial,Or.inr trivial⟩

end FirstLock.Timed
