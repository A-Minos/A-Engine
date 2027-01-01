import GateLedger

/- Residual height after a one-row entry. Only rotations ending below
   63 can buy another discounted beat; each of those lifts at most two
   rows. The last turn into saturation cannot buy such a beat. -/
namespace FirstLock.GateHeight
open Scalar Aperture GateLoss GateLedger
open RowBudget (unit)

variable {w : World} {root s q : State} {g : Scalar} {t n i j : Nat}
  {x y floor : Int} {kick : Bool}

def height (floor y : Int) (i : Nat) := y-floor+2*((62-i:Nat):Int)

def reserve (floor y : Int) (i : Nat) := height floor y i*charge i

def left (floor : Int) (b : Body) := reserve floor (signed b.pose.y) b.turns.val

-- This monotone label justifies substituting the graph's least
-- possible charge for the body's actual one on the entrance ray.
theorem lower_label (room : floor ≤ y) (order : i ≤ j) (cap : j ≤ 63) :
    reserve floor y j ≤ reserve floor y i := by
  have h : 0 ≤ height floor y j := by unfold height;omega
  have c : charge j ≤ charge i := by unfold charge;omega
  have a : height floor y j ≤ height floor y i := by unfold height;omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left c h)
    (Int.mul_le_mul_of_nonneg_right a (by unfold charge;omega))

theorem paid_rows (above : floor ≤ x) (down : (n:Int) ≤ y-x) (order : i ≤ j) (cap : j ≤ 63) :
    reserve floor x j+(n:Int)*charge i ≤ reserve floor y i := by
  have next := lower_label above order cap
  have space : height floor x i+n ≤ height floor y i := by unfold height;omega
  have cost := Int.mul_le_mul_of_nonneg_right space (show 0 ≤ charge i by unfold charge;omega)
  rw [Int.add_mul] at cost
  unfold reserve at next ⊢;omega

theorem tap (sdf : w.handling.sdf = 41) (valid : Reach.Valid w s.body)
    (move : Move w s q 0 kick) (order : s.body.turns.val ≤ q.body.turns.val)
    (src : floor ≤ signed s.body.pose.y) (dst : floor ≤ signed q.body.pose.y) :
    left floor q.body ≤ left floor s.body := by
  by_cases full : q.body.turns.val = 63
  · have same : left floor q.body = 0 := by
      unfold left reserve;rw [full,show charge 63 = 0 by decide,Int.mul_zero]
    rw [same];exact Int.mul_nonneg (by unfold height;omega) (by unfold charge;omega)
  have room : height floor (signed q.body.pose.y) q.body.turns.val ≤
      height floor (signed s.body.pose.y) s.body.turns.val := by
    rcases RowBudget.change sdf valid move with ⟨_,_,down⟩|⟨rise,r,p,k,_,ok,body⟩
    · unfold height;omega
    · have lift := (Reach.tests valid.free ok).2.2.2
      have same : q.body.pose = p := by
        rw [body];dsimp only [Body.turn,Body.resetDelay];split <;> rfl
      dsimp only at lift
      rw [same];unfold height;split at lift <;> omega
  have less : charge q.body.turns.val ≤ charge s.body.turns.val := by unfold charge;omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left less (by unfold height;omega))
    (Int.mul_le_mul_of_nonneg_right room (by unfold charge;omega))

-- Exactly the two integer-valued binary products of the Rust test.
def test (loss : Scalar) (floor y : Int) (turns : Nat) :=
  loss+int (height floor y turns)*int (63-turns:Nat)*50000 < 1000000

private theorem integer_product {a b : Scalar} {i j : Int}
    (one : a.units = i*scale) (two : b.units = j*scale)
    (fit : 0 ≤ i*j ∧ i*j < 2^32) : (a*b).units = i*j*scale := by
  change (round (a.units*b.units) scale).units = _
  rw [one,two,←Int.mul_assoc,Int.mul_right_comm i (scale:Int)]
  let v := i*j
  have bound := round_interval (v*scale*scale) scale (v*1048576) (v*1048576) (by decide)
  simp only [v,scale,quantum,Nat.reducePow] at bound ⊢;omega

private theorem exact (room : floor ≤ y ∧ y-floor ≤ 41) (count : 30 ≤ i ∧ i ≤ 63) :
    (int (height floor y i)*int (63-i:Nat)*50000).units = reserve floor y i*scale := by
  let h := height floor y i
  let c := ((63-i:Nat):Int)
  have size : 0 ≤ h ∧ h ≤ 105 := by dsimp only [h,height];omega
  have le : 0 ≤ c ∧ c ≤ 33 := by dsimp only [c];omega
  have high := Int.mul_le_mul_of_nonneg_left le.2 size.1
  have low := Int.mul_nonneg size.1 le.1
  have a : (int h*int c).units = h*c*scale := integer_product
    (integral _ (by omega) (by omega)) (integral _ (by omega) (by omega)) (by omega)
  have b : (50000:Scalar).units = 50000*(scale:Int) := by decide
  have value := integer_product a b (by omega)
  have eq : reserve floor y i = h*c*50000 := by
    unfold reserve charge;rw [show 63-(i:Int) = c by dsimp only [c];omega,←Int.mul_assoc]
  rw [eq];exact value

theorem accepted (pos : 0 ≤ root.gravity.units) (run : Ledger root t g)
    (room : floor ≤ y ∧ y-floor ≤ 41) (count : 30 ≤ i ∧ i ≤ 63) (check : test g floor y i) :
    spent root t+reserve floor y i*unit < 1000000*unit := by
  let delta := int (height floor y i)*int (63-i:Nat)*50000
  have value : delta.units = reserve floor y i*scale := exact room count
  have small : g.units+delta.units < 1000000*(scale:Int) := by
    apply Int.lt_of_not_ge;intro high
    have big : (1000000:Scalar).units ≤ (g+delta).units :=
      Int.le_trans (by decide : (1000000:Scalar).units ≤ (round (1000000*scale) 1).units)
        (TurnTravel.ordered high (by decide))
    exact Int.not_le.mpr check big
  have bill := run.paid pos
  simp only [unit,scale,Nat.reducePow] at value small ⊢;omega

end FirstLock.GateHeight
