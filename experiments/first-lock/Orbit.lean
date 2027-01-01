import Clock
import Projection

/- Equal occupied cells do not generally mean equal moves: I/S/Z
   have different kick origins. O has no kicks and its rotation count
   is unobservable apart from the separate acceleration counter. -/
namespace FirstLock

def Pose.square (p : Pose) : Pose := {p with rot := if p.piece == .o then 0 else p.rot}
def Body.square (b : Body) : Body :=
  {b with pose := b.pose.square, total := if b.pose.piece == .o then 0 else b.total}
def State.square (s : State) := {s with body := s.body.square}

theorem square_twice (s : State) : s.square.square = s.square := by
  simp only [State.square,Body.square,Pose.square]
  split <;> rfl

theorem square_cells (p : Pose) : p.square.cells = p.cells := by
  by_cases h : p.piece = .o
  · simp [Pose.square,Pose.cells,orient,h]
  · simp [Pose.square,h]

theorem square_key (s : State) : s.square.target.key = s.target.key := by
  simp only [State.target,Target.key,State.square,Body.square,square_cells];rfl

private theorem hit (w : World) (p : Pose) : blocked w.board p.square = blocked w.board p := by
  simp only [blocked,square_cells]

private theorem on_floor (w : World) (p : Pose) :
    grounded w.board p.square = grounded w.board p := hit w (p.move 0 (-1))

private theorem square_fall (w : World) (d : Scalar) (b : Body) :
    (fallStep w b.square d).map Body.square = (fallStep w b d).map Body.square := by
  have test (y : Scalar) : blocked w.board (b.pose.square.project y) = blocked w.board (b.pose.project y) :=
    hit w (b.pose.project y)
  simp only [fallStep,fallMotion,show b.square.y = b.y from rfl,
    show b.square.pose = b.pose.square from rfl,test]
  generalize Scalar.advanceY b.y d = y
  generalize (if (b.y+1).isInt then b.y+1-Scalar.frac 2 1000000 else b.y+1) = probe
  split
  · simp only [Option.map]
  · simp only [Option.map,Body.recordFall,show b.square.low = b.low from rfl,
      show (b.pose.square.project y).piece = b.pose.piece from rfl,
      show (b.pose.project y).piece = b.pose.piece from rfl]
    simp only [Body.square,Pose.square,Pose.project];split <;> split <;> rfl

private theorem square_slam (w : World) (n : Nat) (b : Body) :
    (slam w n b.square).square = (slam w n b).square := by
  induction n generalizing b with
  | zero => simp only [slam,Body.square,Pose.square];split <;> rfl
  | succ n ih =>
    have h := square_fall w 1 b
    rw [slam, slam]
    cases e : fallStep w b.square 1 <;> cases f : fallStep w b 1 <;>
      simp only [e,f,Option.map,Option.some.injEq] at h
    · simp only [Body.square,Pose.square];split <;> rfl
    · rename_i a c
      change (slam w n a).square = (slam w n c).square
      rw [← ih a, ← ih c, h]

private theorem square_lock (w : World) (s : State) :
    (lock w s.square).square = (lock w s).square :=
  congrArg (fun body => {s with body, locked:=true}) (square_slam w 41 s.body)

private theorem spin_clear (a b : Body) (h : a.square = b.square) (y : Coord) :
    (if a.pose.y == y then a else {a with spin:=.plain}).square =
    (if b.pose.y == y then b else {b with spin:=.plain}).square := by
  have hy : a.pose.y = b.pose.y := congrArg (fun x => x.pose.y) h
  rw [hy];split
  · exact h
  · exact congrArg (fun x : Body => {x with spin:=.plain}) h

private theorem square_descend (w : World) (dt : Scalar) (forced : Bool)
    (n : Nat) (d : Scalar) (s : State) :
    (descend w dt forced n d s.square).square = (descend w dt forced n d s).square := by
  induction n generalizing s d with
  | zero => exact square_twice _
  | succ n ih =>
    by_cases z : d ≤ 0
    · rw [descend,if_pos z,descend,if_pos z,square_twice]
    rw [descend,if_neg z,descend,if_neg z]
    dsimp only
    generalize (if d < 1 then d else 1) = step
    have h := square_fall w step s.body
    cases e : fallStep w s.body.square step <;> cases g : fallStep w s.body step <;>
      simp only [show s.square.body=s.body.square from rfl,e,g,Option.map,Option.some.injEq] at h ⊢
    · let next := {s with body := {s.body with locking:=s.body.locking+dt}}
      let finish := decide (s.body.locking+dt > 30) || forced || decide (s.body.resets.val ≥ 15)
      change (if finish then lock w next.square else next.square).square =
        (if finish then lock w next else next).square
      split
      · exact square_lock ..
      · exact square_twice ..
    · rename_i a b
      let ta := if a.pose.y == s.body.pose.y then a else {a with spin:=.plain}
      let tb := if b.pose.y == s.body.pose.y then b else {b with spin:=.plain}
      have eq : ({s with body:=ta}:State).square = ({s with body:=tb}:State).square :=
        congrArg (fun body => {s with body}) (spin_clear a b h s.body.pose.y)
      change (descend w dt forced n (d-step) {s with body:=ta}).square =
        (descend w dt forced n (d-step) {s with body:=tb}).square
      rw [← ih _ {s with body:=ta}, eq, ih]

private theorem square_gravity (w : World) (s : State) (d : Fin 10) :
    (gravity w s.square d).square = (gravity w s d).square := by
  let p := {s with now := Fin.ofNat' (endTick s d) (by decide), safe:=cap 7 (s.safe.val-1)}
  let force := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  have h := square_descend w (duration s d) force 41 (fallDistance w s (duration s d) force) p
  simp only [gravity,show s.square.done=s.done from rfl,
    show legalCut s.square d = legalCut s d from rfl,
    show grounded w.board s.square.body.pose = grounded w.board s.body.pose from on_floor ..,
    show s.square.body.resets = s.body.resets from rfl,show endTick s.square d=endTick s d from rfl]
  split
  · exact square_twice ..
  · split
    · exact congrArg (fun x => {x with gravity:=s.gravity+Scalar.increment}) h
    · exact h

private theorem square_reset (a b : Body) (h : a.square = b.square) :
    a.resetDelay.square = b.resetDelay.square := by
  have same := congrArg Body.resets h
  change a.resets = b.resets at same
  have eq : (a.resets.val<15) = (b.resets.val<15) := by rw [same]
  simp only [Body.resetDelay,eq];split
  · exact congrArg (fun x : Body => {x with locking:=0}) h
  · exact h

private theorem square_shift (w : World) (s : State) (dx : Int) :
    (shift w s.square dx).square = (shift w s dx).square := by
  let p := s.body.pose.move dx 0
  let b : Body := {s.body.moved with pose:=p,spin:=.plain}
  have same : blocked w.board (s.square.body.pose.move dx 0) = blocked w.board p := hit w p
  simp only [shift,same,show w.instant s.square = w.instant s from rfl]
  change (if blocked w.board p then s.square else
      {s.square with body:=(if w.instant s then slam w 41 b.square else b.square).resetDelay}).square =
    (if blocked w.board p then s else
      {s with body:=(if w.instant s then slam w 41 b else b).resetDelay}).square
  split
  · exact square_twice ..
  · have eq : (if w.instant s then slam w 41 b.square else b.square).square =
        (if w.instant s then slam w 41 b else b).square := by
      split
      · exact square_slam ..
      · simp only [Body.square,Pose.square];split <;> rfl
    exact congrArg (fun body => {s with body}) (square_reset _ _ eq)

private theorem o_cells (p : Pose) (ho : p.piece = .o) (r : Rotation) :
    ({p with rot:=r} : Pose).cells = p.cells := by simp [Pose.cells,orient,ho]

private theorem o_clear (b : Board) (p : Pose) (ho : p.piece = .o) (r : Rotation) :
    blocked b {p with rot:=r} = blocked b p := by simp only [blocked,o_cells p ho]

private theorem o_spin (w : World) (p : Pose) (ho : p.piece = .o) (r : Rotation) :
    verdict w.board {p with rot:=r} 1 = verdict w.board p 1 := by
  have h (x y : Int) : blocked w.board (({p with rot:=r}:Pose).move x y) =
      blocked w.board (p.move x y) := o_clear w.board (p.move x y) ho r
  have no : (p.piece == .t) = false := by rw [ho];decide
  simp only [verdict,grounded,h,no,Bool.false_and,Bool.false_eq_true,if_false]

private theorem o_turn (w : World) (p : Pose) (ho : p.piece = .o) (r : Rotation) (lower : Bool) :
    turn w.board p r lower =
      if blocked w.board p then none else some ({p with rot:=p.rot+r},1) := by
  have shift : p.move 0 0 = p := by simp [Pose.move,Pose.make,restore_coord]
  have no : kicks p.piece p.rot (p.rot+r) = [] := by simp [kicks,ho]
  simp only [turn,no,List.enum,List.enumFrom,List.map,ite_self,shift,List.find?_cons,o_clear w.board p ho]
  cases blocked w.board p <;>rfl

theorem o_rotation (w : World) (s : State) (ho : s.body.pose.piece = .o) (r t : Rotation) :
    (rotate w s.square r).square = (rotate w s t).square := by
  have hit' : blocked w.board s.square.body.pose = blocked w.board s.body.pose := hit ..
  simp only [rotate,o_turn w s.square.body.pose ho r,o_turn w s.body.pose ho t,hit']
  by_cases e : blocked w.board s.body.pose = true
  · simp only [e,if_true];exact square_twice s
  · simp only [e,if_false]
    have left : ({s.square.body.pose with rot:=s.square.body.pose.rot+r} : Pose) =
      {s.body.pose with rot:=s.square.body.pose.rot+r} := rfl
    simp only [left,Body.turn,o_spin w s.body.pose ho,show decide (1>(1:Nat)) = false by decide,Bool.false_and,Bool.false_eq_true,if_false]
    simp only [State.square,Body.square,Pose.square,Body.moved,Body.resetDelay,ho,
      show (Kind.o == Kind.o) = true by decide, if_true]
    split <;> rfl

private theorem square_rotate (w : World) (s : State) (r : Rotation) :
    (rotate w s.square r).square = (rotate w s r).square := by
  by_cases h : s.body.pose.piece = .o
  · exact o_rotation w s h r r
  · have same : s.square = s := by simp [State.square,Body.square,Pose.square,h]
    rw [same]

private theorem square_press (w : World) (s : State) (k : Key) :
    (press w s.square k).square = (press w s k).square := by
  simp only [press,show s.square.done=s.done from rfl]
  split
  · exact square_twice s
  · cases k with
    | left | right => exact square_shift ..
    | cw | half | ccw => exact square_rotate ..
    | soft => exact square_twice {s with soft:=true}
    | drop =>
      change (if s.safe.val > 0 then s.square else lock w s.square).square =
        (if s.safe.val > 0 then s else lock w s).square
      split
      · exact square_twice ..
      · exact square_lock ..
    | hold =>
      simp only [swap,show s.square.held = s.held from rfl,show w.instant s.square = w.instant s from rfl]
      split
      · exact square_twice ..
      · split
        · exact square_twice {s with dead:=true}
        · rfl

theorem square_step (w : World) (s : State) (a : Action) :
    ((motion w).step s.square a).square = ((motion w).step s a).square := by
  cases a with
  | press k => exact square_press ..
  | wait d => exact square_gravity ..
  | release k =>
    cases k <;> try exact square_twice s
    simp only [motion,Motion.step,show s.square.done = s.done from rfl]
    split
    · exact square_twice s
    · exact square_twice {s with soft:=false}

theorem square_run (w : World) (s : State) (l : List Action) :
    (l.foldl (motion w).step s.square).square = (l.foldl (motion w).step s).square := by
  induction l generalizing s with
  | nil => exact square_twice _
  | cons a _ ih =>
    rw [List.foldl_cons,List.foldl_cons,← ih ((motion w).step s.square a),square_step,ih]

end FirstLock
