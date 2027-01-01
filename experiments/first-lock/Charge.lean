import Start
import Projection

/- Rotations may be batched only at an origin where both orientations
   fit without a kick. The last pair is still executed for its verdict
   and horizontal controller effects. -/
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
  have move : rotate w p.1 r = {p.1 with body := p.1.body.turn w y 1} := by
    simp only [rotate,show turn w.board p.1.body.pose r = some (y,1) from go]
  have pose : (p.1.body.turn w y 1).pose = y := by simp only [Body.turn,(after_delay _).1]
  have dy : signed p.1.body.pose.y - signed y.y = 0 := by rw [dest];simp
  have body : p.1.body.turn w y 1 = (finish w p y 1).1.body := by
    simp only [finish,count,Body.turn,Body.moved,Body.resetDelay,dy,cap,
      show decide (1>(1:Nat)) = false by decide, Bool.false_and,Bool.false_eq_true,if_false]
    split <;> split <;> first | rfl | omega
  have changed : (p.1.body.turn w y 1).pose != p.1.body.pose :=
    (bne_iff_ne ..).mpr (by rw [pose];exact different)
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [tap,after,List.foldl_cons,List.foldl_nil,raw,motion,Motion.step,repeatController,
      down,on,press,Bool.false_eq_true,if_false,move,changed,if_true,up] <;> rw [body] <;> rfl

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

end FirstLock.ChargeBatch
