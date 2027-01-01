import Altitude
import VisitCost

namespace FirstLock.MaskedVisit
open VisitCost Dominance CounterRange Agenda

-- Body::arrival reads y only through the mask. On regular bodies the
-- boundary guard of vertex_of is inactive; the index reads just the target.
def Compatible : Mode → Prop
  | .exact arrival vertex _ _ =>
    (∀ (a : Input) (y : Scalar) (tag : Nat), Phase.masked a.body.y = Phase.masked y →
      arrival a tag = arrival {a with body:={a.body with y:=y}} tag) ∧
    (∀ a b : Input, Regular a.body → Regular b.body → a.target = b.target → vertex a = vertex b)
  | _ => False

private theorem replace {mode : Mode} (ok : Compatible mode) (a : Input) (y : Scalar)
    (left : Regular a.body) (right : Regular {a.body with y:=y})
    (mask : Phase.masked a.body.y = Phase.masked y) :
    mode.query a = mode.query {a with body:={a.body with y:=y}} := by
  cases mode <;> try contradiction
  case exact arrival vertex lastWait free =>
    obtain ⟨lane,index⟩ := ok
    let b := a.key
    let c : Input := {b with body:={b.body with y:=y}}
    have x : Regular b.body := left
    have z : Regular c.body := right
    have v := index b c x z rfl
    have key : ({a with body:={a.body with y:=y}} : Input).key = c := rfl
    have target : c.target = b.target := rfl
    simp only [Mode.query,key,show a.key = b from rfl,x,z,if_true,v,
      show c.safe = b.safe from rfl,show c.body.low = b.body.low from rfl,
      show c.body.pose = b.body.pose from rfl,show c.body.locking = b.body.locking from rfl,target]
    have x' : Regular {b.body with resets:=0} := x
    have z' : Regular {c.body with resets:=0} := z
    cases vertex c <;> cases lastWait && decide (b.safe.val > 1) <;> try rfl
    all_goals
      dsimp only
      split <;> simp only [x,z,x',z',and_true,show c.safe = b.safe from rfl,
        show c.body.resets = b.body.resets from rfl] <;>
        exact congrArg (fun k => Query.exact k _) (lane _ y _ mask)

theorem query {mode : Mode} {g : World} {s : State} (ok : Compatible mode)
    (h : Lifetime.Source g s) (l k : List Action) :
    let a := play g s l
    let b := play g s k
    ¬Old s a → ¬Old s b → a.body.pose = b.body.pose → a.body.spin = b.body.spin →
    a.body.low = b.body.low → a.body.resets = b.body.resets → a.body.turns = b.body.turns →
    a.body.total = b.body.total → a.held = b.held → a.safe = b.safe → a.body.locking = b.body.locking →
    Phase.masked a.body.y = Phase.masked b.body.y → mode.query (input a) = mode.query (input b) := by
  intro a b left right pose spin low resets turns total held safe locking mask
  have same : ({input a with body:={a.body with y:=b.body.y}} : Input) = input b := by
    simp only [input,pose,spin,low,resets,turns,total,held,safe,locking]
  rw [← same]
  have reg : Regular ({input a with body:={a.body with y:=b.body.y}} : Input).body := by
    rw [same];exact Altitude.regular h k right
  exact MaskedVisit.replace ok (input a) b.body.y (Altitude.regular h l left) reg mask

end FirstLock.MaskedVisit
