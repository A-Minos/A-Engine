import Start
import Projection

/- Identical inverse pairs can share their verdict and horizontal
   controller effects. A horizontal kick also needs a stable phase. -/
namespace FirstLock.ChargeBatch
open Scalar

def tap (k : Key) : List Action := [.press k, .release k]

def tape (a b : Key) : Nat → List Action
  | 0 => []
  | n+1 => tape a b n ++ (tap a ++ tap b)

def turns (k : Key) (r : Rotation) :=
  (k = .cw ∧ r = 1) ∨ (k = .ccw ∧ r = 3) ∨ (k = .half ∧ r = 2)

def count (b : Body) (n : Nat) : Body :=
  {b with
    resets := cap 15 (b.resets.val+n)
    turns := cap 63 (b.turns.val+n)
    total := cap 31 (b.total.val+n)
    locking := if n > 0 ∧ b.resets.val+1 < 15 then 0 else b.locking}

-- A full-speed probe wants the same counters as 32 inverse pairs. On
-- restored pieces the three counters need not have advanced together.
theorem fill (b : Body) (room : b.turns.val < 63) :
    let missing := max (max (63-b.turns.val) (31-b.total.val)) (15-b.resets.val)
    let pairs := (missing+1)/2
    0 < pairs ∧ pairs ≤ 32 ∧ count b (2*pairs) = count b 64 ∧
      ∀ n, count b (2*n) = count b 64 → pairs ≤ n := by
  intro missing pairs
  have enough : missing ≤ 2*pairs ∧ 0 < pairs ∧ pairs ≤ 32 := by
    dsimp only [pairs,missing];omega
  refine ⟨enough.2.1,enough.2.2,?_,?_⟩
  · simp only [count,cap,Body.mk.injEq,Fin.mk.injEq,true_and,and_true,
      show 2*pairs > 0 by omega,show 64 > (0:Nat) by decide]
    dsimp only [missing] at enough;omega
  · intro n same
    simp only [count,cap,Body.mk.injEq,Fin.mk.injEq,true_and] at same
    dsimp only [pairs,missing];omega

def charged (p : Game) (n : Nat) : Game := ({p.1 with body := count p.1.body n},p.2)

def finish (w : World) (p : Game) (q : Pose) (n : Nat) : Game :=
  let b := {count p.1.body n with
    pose := q
    spin := verdict w.board q 1
    y := p.1.body.y + int 0}
  ({p.1 with body := b}, delay w.handling p.2)

private theorem twice (h : Handling) (c : Controller) : delay h (delay h c) = delay h c := by
  unfold delay
  split <;> simp only [*,if_false,if_true] <;> repeat' first | rfl | split

private theorem counted (b : Body) (m n : Nat) : count (count b m) n = count b (m+n) := by
  simp only [count,cap,Body.mk.injEq,Fin.mk.injEq,true_and]
  refine ⟨by omega, by omega, by omega, ?_⟩
  repeat' first | rfl | split | omega

variable {w : World} {p : Game} {y : Pose} {k : Key} {r : Rotation}

private theorem played {test : Nat} (step : turns k r) (on : p.1.done = false)
    (go : turn w.board p.1.body.pose r = some (y,test)) (different : y ≠ p.1.body.pose)
    (phase : test = 1 ∨ p.1.body.lowerKick = false) :
    after w p (tap k) =
      ({p.1 with body := p.1.body.turn w y test}, delay w.handling p.2) := by
  have move : rotate w p.1 r = {p.1 with body := p.1.body.turn w y test} := by
    simp only [rotate,turn_at go _ phase]
  have changed : (p.1.body.turn w y test).pose != p.1.body.pose := by
    simp only [Body.turn,(after_delay _).1]
    exact (bne_iff_ne ..).mpr different
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [tap,after,List.foldl_cons,List.foldl_nil,raw,motion,Motion.step,repeatController,
      down,on,press,Bool.false_eq_true,if_false,move,changed,if_true,up]

private theorem stays (step : turns k r) (on : p.1.done = false)
    (dest : y = {p.1.body.pose with rot := p.1.body.pose.rot + r})
    (clear : blocked w.board y = false) : after w p (tap k) = finish w p y 1 := by
  let q := p.1.body.pose
  have stay : q.move 0 0 = q := by simp [Pose.move,Pose.make,restore_coord]
  have go : turn w.board q r = some (y,1) := by
    simp only [turn,List.enum,List.enumFrom,List.map,stay,← dest,List.find?_cons,clear]
    rfl
  have different : y ≠ q := by
    intro eq
    have hr := congrArg Pose.rot (eq.symm.trans dest)
    change q.rot = q.rot + r at hr
    have positive : ∀ a b : Fin 4, a = a+b → b = 0 := by decide
    have := positive _ _ hr
    rcases step with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
  have dy : signed p.1.body.pose.y - signed y.y = 0 := by rw [dest];simp
  have body : p.1.body.turn w y 1 = (finish w p y 1).1.body := by
    simp only [finish,count,Body.turn,Body.moved,Body.resetDelay,dy,cap,
      show decide (1>(1:Nat)) = false by decide, Bool.false_and,Bool.false_eq_true,if_false]
    split <;> split <;> first | rfl | omega
  rw [played step on go different (.inl rfl),body];rfl

private theorem combine (w : World) (p : Game) (q : Pose) (m n : Nat) :
    finish w (charged p m) q n = finish w p q (m+n) := by
  simp only [finish,charged,counted];rfl

private theorem again (w : World) (p : Game) (q dest : Pose) (m n : Nat)
    (small : p.1.body.y.units.natAbs < 2^1106) :
    finish w (finish w p q m) dest n = finish w p dest (m+n) := by
  have same : p.1.body.y + int 0 + int 0 = p.1.body.y + int 0 :=
    congrArg (fun x => round (x + (int 0).units) 1) (zero_translation _ small)
  rw [← combine]
  simp only [finish,charged,twice,same];rfl

private theorem append (w : World) (p : Game) (a b : List Action) :
    after w p (a ++ b) = after w (after w p a) b := List.foldl_append ..

-- Both the original pose and its partner must pass the first SRS test.
-- A second tap then returns to the original pose with no height kick.
theorem batch {a b : Key} {s : Rotation} (forward : turns a r) (reverse : turns b s)
    (on : p.1.done = false) (small : p.1.body.y.units.natAbs < 2^1106)
    (dest : y = {p.1.body.pose with rot := p.1.body.pose.rot + r})
    (back : p.1.body.pose = {y with rot := y.rot + s})
    (free : blocked w.board p.1.body.pose = false) (clear : blocked w.board y = false)
    (n : Nat) : after w p (tape a b (n+1)) =
      after w (charged p (2*n)) (tap a ++ tap b) := by
  have pair (g : Game) (live : g.1.done = false) (same : g.1.body.pose = p.1.body.pose)
      (bound : g.1.body.y.units.natAbs < 2^1106) :
      after w g (tap a ++ tap b) = finish w g p.1.body.pose 2 := by
    rw [append,stays forward live (by rw [same];exact dest) clear,
        stays reverse (p:=finish w g y 1) live back free,again _ _ _ _ _ _ bound]
  rw [pair (charged p (2*n)) on rfl small,combine]
  induction n with
  | zero =>
    rw [tape,tape,append]
    exact pair p on rfl small
  | succ n ih =>
    rw [tape,append,ih]
    have bound : (finish w p p.1.body.pose (2*n+2)).1.body.y.units.natAbs < 2^1106 := by
      change (p.1.body.y+int 0).units.natAbs < _
      rwa [zero_translation _ small]
    rw [pair (finish w p p.1.body.pose (2*n+2)) on rfl bound,
        again _ _ _ _ _ _ small,Nat.mul_succ]

-- The first pair has been played at the actual cut. Both subsequent
-- SRS tests return to the same row; beyond the kick threshold even a
-- horizontal round trip leaves the post-pair height unchanged.
private theorem flat {b : Body} {q : Pose} {test : Nat}
    (same : b.pose.y = q.y) (stable : test = 1 ∨ 30 < b.total.val)
    (normal : b.y + int 0 = b.y) :
    b.turn w q test = {count b 1 with pose := q, spin := verdict w.board q test} := by
  have keep : (decide (test > 1) && decide (b.total.val ≤ 30)) = false := by
    simp;omega
  simp only [Body.turn,Body.resetDelay,Body.moved,same,Int.sub_self,keep,
    Bool.false_and,Bool.false_eq_true,if_false,normal,count,cap]
  split <;> split <;> first | rfl | omega

private theorem repeat_pair {a b : Key} {s : Rotation} {i j : Nat}
    (forward : turns a r) (reverse : turns b s) (on : p.1.done = false)
    (go : turn w.board p.1.body.pose r = some (y,i))
    (back : turn w.board y s = some (p.1.body.pose,j))
    (different : y ≠ p.1.body.pose) (same : p.1.body.pose.y = y.y)
    (stable : (i = 1 ∧ j = 1) ∨ 30 < p.1.body.total.val)
    (normal : p.1.body.y + int 0 = p.1.body.y)
    (spin : verdict w.board p.1.body.pose j = p.1.body.spin)
    (controller : delay w.handling p.2 = p.2) (n : Nat) :
    after w p (tape a b n) = charged p (2*n) := by
  have pair (m : Nat) :
      after w (charged p m) (tap a ++ tap b) = charged p (m+2) := by
    let first := (count p.1.body m).turn w y i
    have one : first = {count p.1.body (m+1) with pose:=y,spin:=verdict w.board y i} := by
      dsimp only [first]
      rw [flat (b:=count p.1.body m) same (by simp only [count,cap];omega) normal,counted]
    have two : first.turn w p.1.body.pose j = count p.1.body (m+2) := by
      rw [flat (by rw [one];exact same.symm)
            (by rw [one];simp only [count,cap];omega) (by rw [one];exact normal),
          spin,one]
      let next := count p.1.body (m+1)
      change {count next 1 with pose:=p.1.body.pose,spin:=p.1.body.spin} = _
      rw [show count next 1 = count p.1.body (m+2) from counted ..]
      rfl
    have firstTest : i = 1 ∨ (charged p m).1.body.lowerKick = false := by
      rcases stable with h|h
      · exact .inl h.1
      · exact .inr (by simp only [charged,Body.lowerKick,count,cap]
                       rw [decide_eq_false (by omega),Bool.and_false])
    rw [append,played (p:=charged p m) forward on go different firstTest]
    let g : Game := ({p.1 with body:=first},delay w.handling p.2)
    have pos : g.1.body.pose = y := by dsimp only [g];rw [one]
    change after w g (tap b) = _
    have secondTest : j = 1 ∨ g.1.body.lowerKick = false := by
      rcases stable with h|h
      · exact .inl h.2
      · right
        simp only [g,one,Body.lowerKick,count,cap]
        rw [decide_eq_false (by omega),Bool.and_false]
    rw [played (w:=w) (p:=g) (y:=p.1.body.pose) (test:=j) reverse on (by rw [pos];exact back)
          (by rw [pos];exact Ne.symm different) secondTest]
    dsimp only [g]
    rw [two,twice,controller]
    rfl
  induction n with
  | zero =>
    have capped (n : Nat) (x : Fin (n+1)) : cap n x.val = x := by
      apply Fin.ext
      change min n x.val = x.val
      omega
    simp [tape,after,charged,count,capped]
  | succ n ih => rw [tape,append,ih,pair,Nat.mul_succ]

-- Use the same test rows as the repeated pair. In-place rotations are
-- valid even on integer heights; a displaced test row needs a new lookup.
theorem first_pair {a b : Key} {s : Rotation} {i j : Nat}
    (forward : turns a r) (reverse : turns b s) (on : p.1.done = false)
    (go : turn w.board p.1.body.pose r = some (y,i))
    (back : turn w.board y s = some (p.1.body.pose,j))
    (different : y ≠ p.1.body.pose) (same : p.1.body.pose.y = y.y)
    (phase : (i = 1 ∨ p.1.body.lowerKick = false) ∧
      (j = 1 ∨ (p.1.body.turn w y i).lowerKick = false))
    (n : Nat) :
    let q := after w p (tap a ++ tap b)
    ((i = 1 ∧ j = 1) ∨ 30 < q.1.body.total.val) →
    q.1.body.y + int 0 = q.1.body.y →
    after w p (tape a b (n+1)) = charged q (2*n) := by
  intro q stable normal
  let g : Game := ({p.1 with body:=p.1.body.turn w y i},delay w.handling p.2)
  have via : g.1.body.pose = y := by simp only [g,Body.turn,(after_delay _).1]
  have result : q = ({g.1 with body:=g.1.body.turn w p.1.body.pose j},delay w.handling g.2) := by
    dsimp only [q]
    rw [append,played forward on go different phase.1]
    exact played (p:=g) reverse on (by rw [via];exact back) (by rw [via];exact Ne.symm different) phase.2
  have pos : q.1.body.pose = p.1.body.pose := by simp only [result,Body.turn,(after_delay _).1]
  have head : tape a b (n+1) = (tap a ++ tap b) ++ tape a b n := by
    induction n with
    | zero => simp [tape]
    | succ _ ih =>
      exact (congrArg (fun l => l ++ (tap a ++ tap b)) ih).trans (List.append_assoc ..)
  rw [head,append]
  apply repeat_pair (p:=q) (w:=w) (i:=i) (j:=j) (y:=y) forward reverse
    (by rw [result];exact on) (by rw [pos];exact go) (by rw [pos];exact back)
    (by rw [pos];exact different) (by rw [pos];exact same) stable normal
  · rw [pos,result];simp only [Body.turn,(after_delay _).2.1]
  · rw [result];exact twice ..

-- projected_flight checks the row in both orientations up to a common
-- pivot. These are the only geometric checks needed after the releases
-- and the optional Hold, even when the rest of the spawn row is blocked.
inductive Corridor (w : World) : Pose → List Key → Pose → Nat → Prop
  | done (p : Pose) : Corridor w p [] p 0
  | slide {p q ks n} (right : Bool) (free : blocked w.board (p.move (if right then 1 else -1) 0) = false)
      (tail : Corridor w (p.move (if right then 1 else -1) 0) ks q n) :
      Corridor w p (horizontal right :: ks) q n
  | pivot {p q ks n k r} (key : turns k r)
      (free : blocked w.board {p with rot:=p.rot+r} = false)
      (tail : Corridor w {p with rot:=p.rot+r} ks q n) :
      Corridor w p (k :: ks) q (n+1)

def taps : List Key → List Action
  | [] => []
  | k::l => tap k ++ taps l

structure Ready (w : World) (p : Game) : Prop where
  live : p.1.done = false
  off : w.instant p.1 = false
  left : p.2.left.held = false
  right : p.2.right.held = false
  small : p.1.body.y.units.natAbs < 2^1106

structure Launch (w : World) (p q : Game) (dest : Pose) (moves spins : Nat) : Prop where
  ready : Ready w q
  pose : q.1.body.pose = dest
  height : q.1.body.y.units = p.1.body.y.units
  low : q.1.body.low = p.1.body.low
  turns : q.1.body.turns = cap 63 (p.1.body.turns.val + spins)
  total : q.1.body.total = cap 31 (p.1.body.total.val + spins)
  resets : q.1.body.resets = (count p.1.body moves).resets
  timer : q.1.body.locking = (count p.1.body moves).locking
  fixed : {q.1 with body:=p.1.body} = p.1

private theorem slide (ok : Ready w p) (right : Bool)
    (free : blocked w.board (p.1.body.pose.move (if right then 1 else -1) 0) = false) :
    Launch w p (after w p (tap (horizontal right)))
      (p.1.body.pose.move (if right then 1 else -1) 0) 1 0 := by
  cases right <;>
    simp only [horizontal,after,tap,List.foldl_cons,List.foldl_nil,raw,motion,Motion.step,
      repeatController,press,down,up,ok.live,shift,ok.off,Bool.false_eq_true,if_false,if_true] at free ⊢ <;>
    simp only [free,Bool.false_eq_true,if_false] <;>
    unfold Body.resetDelay <;> split <;>
    refine ⟨⟨ok.live,ok.off,?_,?_,ok.small⟩,rfl,rfl,rfl,?_,?_,rfl,?_,rfl⟩
  all_goals try apply Fin.ext; simp only [Body.moved,cap];omega
  all_goals try
    cases e : w.handling.cancel <;>
      simp [releaseSide,lateral,Controller.get,Controller.put,e,ok.left,ok.right]
  all_goals simp only [count,Body.moved,cap] at *;split <;> first | rfl | omega

private theorem pivot (ok : Ready w p) (key : turns k r)
    (free : blocked w.board {p.1.body.pose with rot:=p.1.body.pose.rot+r} = false) :
    Launch w p (after w p (tap k)) {p.1.body.pose with rot:=p.1.body.pose.rot+r} 1 1 := by
  rw [stays key ok.live rfl free]
  have same := zero_translation _ ok.small
  refine ⟨⟨ok.live,ok.off,?_,?_,?m⟩,rfl,same,rfl,rfl,rfl,rfl,rfl,rfl⟩
  case m => simp only [finish,same];exact ok.small
  all_goals simp only [finish,delay];split <;> first | exact ok.left | exact ok.right

-- Composition accounts for every actual move, not just the turns:
-- a long shift may exhaust the reset counter even before the flight.
private theorem join {u v : Game} {q d : Pose} {m n i : Nat}
    (first : Launch w p u d 1 i) (rest : Launch w u v q m n) :
    Launch w p v q (m+1) (n+i) := by
  refine ⟨rest.ready,rest.pose,rest.height.trans first.height,rest.low.trans first.low,?_,?_,?_,?_,?_⟩
  · rw [rest.turns,first.turns];apply Fin.ext;simp only [cap];omega
  · rw [rest.total,first.total];apply Fin.ext;simp only [cap];omega
  · rw [rest.resets];simp only [count,first.resets];apply Fin.ext;simp only [cap];omega
  · rw [rest.timer];simp only [count,first.timer,first.resets,cap]
    repeat' first | rfl | split | omega
  · have h := congrArg (fun s : State => {s with body:=p.1.body}) rest.fixed
    exact h.trans first.fixed

theorem align {q : Pose} {ks : List Key} {n : Nat} (ok : Ready w p)
    (path : Corridor w p.1.body.pose ks q n) :
    Launch w p (after w p (taps ks)) q ks.length n := by
  generalize pose : p.1.body.pose = a at path
  induction path generalizing p with
  | done =>
    refine ⟨ok,pose,rfl,rfl,?_,?_,?_,?_,rfl⟩
    all_goals simp [after,taps,count,cap,Fin.ext_iff] <;> omega
  | slide right free _ ih =>
    rw [taps,append]
    rw [← pose] at free
    have first := slide ok right free
    exact join first (ih first.ready (by rw [first.pose,pose]))
  | pivot key free _ ih =>
    rw [taps,append]
    rw [← pose] at free
    have first := pivot ok key free
    exact join first (ih first.ready (by rw [first.pose,pose]))

end FirstLock.ChargeBatch
