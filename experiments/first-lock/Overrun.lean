import TurnRows
import SpanSpeed

/- A gravity segment probes support only with positive distance left.
   Keep the strict comparison even at the very next binary64 value. -/
namespace FirstLock.Overrun
open Scalar Dominance TurnMask TurnTravel

-- Below 64 rows, subtracting one from a whole-step budget is exact:
-- one lies on its binary lattice and the remainder needs no more bits.
theorem subtract (x : Scalar) (lo : (scale:Int) ≤ x.units)
    (hi : x.units < 64*(scale:Int)) : (x-1).units = x.units-scale := by
  let p := x.bits.val % sign / hidden - 1
  let k := hidden + x.bits.val % hidden
  have frac := Nat.mod_lt x.bits.val (by decide : 0 < hidden)
  have code : x.units = ↑(k*2^p) := by
    have cast (n : Nat) : Int.ofNat n = (n:Int) := rfl
    simp only [units,Nat.shiftLeft_eq,beq_iff_eq,k,p,cast] at lo ⊢
    split at lo
    · rename_i pos
      rw [if_pos pos]
      split at lo
      · simp only [scale,hidden,Nat.reducePow] at lo frac;omega
      · rename_i normal;rw [if_neg normal]
    · have : 0 < scale := by decide
      omega
  have size : p ≤ 1054 := by
    apply Nat.le_of_not_gt;intro high
    have lower : 2^(52+p) ≤ k*2^p := by
      rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    rw [code] at hi
    have big : 2^1106 ≤ 2^(52+p) := by
      apply Nat.pow_le_pow_right (by decide);omega
    simp only [scale,Nat.reducePow] at hi big;omega
  obtain ⟨q,eq⟩ := Nat.pow_dvd_pow 2 (show p ≤ 1074 by omega)
  have lattice : ((k:Int)-q)*↑(2^p:Nat) = x.units-scale := by
    rw [Int.sub_mul,code,scale,eq,Nat.mul_comm (2^p),Int.ofNat_mul,Int.ofNat_mul]
  have width : (x.units-scale).natAbs < 2^(p+53)*1 := by
    have top : k < 2^53 := by simp only [k,hidden,Nat.reducePow] at frac ⊢;omega
    have bound := Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos (n:=p) (by decide : 0 < 2))
    rw [code] at lo ⊢;rw [Nat.add_comm p,Nat.pow_add];omega
  have exactRow := round_lattice_sharp p size (x.units-scale) 1 (k-q:Int) (k-q:Int)
    (by decide) width (by rw [lattice];simp) (by rw [lattice];simp)
  change (round (x.units-(1:Scalar).units) 1).units = _
  rw [unit_one,Int.le_antisymm exactRow.2 exactRow.1,lattice]

theorem excess_step (x : Scalar) (whole : ¬ x < 1) (n : Nat) (small : n < 41) :
    (n:Int)*scale < (x-1).units ↔ ((n:Int)+1)*scale < x.units := by
  change ¬x.units < (1:Scalar).units at whole
  rw [unit_one] at whole
  by_cases hi : x.units < 64*(scale:Int)
  · rw [subtract x (by omega) hi,Int.add_mul,Int.one_mul];omega
  · have lower := round_lower (x.units-(1:Scalar).units) 1 (41*1048576) (by decide) (by decide)
    change (n:Int)*scale < (round (x.units-(1:Scalar).units) 1).units ↔ _
    rw [unit_one] at lower ⊢
    simp only [scale,quantum,Nat.reducePow] at hi lower ⊢;omega

variable {w : World} {s : State} {d : Fin 10}

-- A new low can clear the resets, but the timer is inherited unchanged.
private def Exit (over : Prop) (hit : Option Body) (late : Prop) (locked : Bool) :=
  ((∃ b, hit = some b) ↔ over) ∧
  (locked = true ↔ ∃ b, hit = some b ∧ (late ∨ b.resets.val ≥ 15))

private theorem probes (w : World) (s : State) (dt x : Scalar) (fuel : Nat)
    (valid : Active w s.body) (live : s.locked = false)
    (space : Timed.clearance w fuel s.body.pose < fuel) (size : fuel ≤ 41) :
    Exit ((Timed.clearance w fuel s.body.pose:Int)*scale < x.units)
      (impact w fuel x s.body) (s.body.locking + dt > 30) (descend w dt false fuel x s).locked := by
  induction fuel generalizing s x with
  | zero => omega
  | succ n ih =>
    rw [impact,descend]
    by_cases stop : x ≤ 0
    · rw [if_pos stop,if_pos stop]
      have notOver : ¬ (Timed.clearance w (n+1) s.body.pose:Int)*scale < x.units := by
        change x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop
        exact Int.not_lt.mpr (Int.le_trans stop (Int.mul_nonneg (by omega) (by decide)))
      simp [Exit,notOver,live]
    rw [if_neg stop,if_neg stop];dsimp only
    cases floor : grounded w.board s.body.pose with
    | true =>
      rw [Timed.clearance,if_pos floor,supported w s.body valid.good floor]
      have pos : 0 < x.units := by
        change ¬x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop;omega
      dsimp only;split <;> rename_i test <;>
        simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false] at test <;>
        simp [Exit,lock,live,test,pos]
    | false =>
      rw [Timed.clearance,if_neg (by simp [floor])] at space ⊢
      by_cases short : x < 1
      · obtain ⟨b,step,_⟩ := clear_step valid floor x (Int.lt_of_not_ge stop) (Int.le_of_lt short)
        rw [if_pos short,step];dsimp only
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        have notOver : ¬ ((Timed.clearance w n (s.body.pose.move 0 (-1)):Int)+1)*scale <
            x.units := by
          change x.units < (1:Scalar).units at short;rw [unit_one] at short
          simp only [scale,Nat.reducePow] at short ⊢;omega
        cases n <;> simp [Exit,impact,descend,notOver,empty,live]
      · obtain ⟨b,step,h,_,⟨bad,_⟩|⟨pos,_⟩⟩ := clear_step valid floor 1 (by decide) (by decide)
        · exact False.elim (bad rfl)
        rw [if_neg short,step];dsimp only
        let next := {s with body:=Timed.erased s.body b}
        have active : Active w next.body := by dsimp only [next,Timed.erased];split <;> exact h
        have loc : next.body.pose = s.body.pose.move 0 (-1) := by
          dsimp only [next,Timed.erased];split <;> exact pos
        have keep : next.body.locking = s.body.locking := by
          have same := (slam_history w s.body 1 valid.good).timer
          rw [slam,step] at same
          dsimp only [next,Timed.erased];split <;> exact same
        have room : Timed.clearance w n next.body.pose < n := by rw [loc];omega
        have result := ih next (x-1) active live room (by omega)
        rw [excess_step x short _ (by omega),loc,keep] at result
        exact result

-- Positive clearance excludes the forced 20G override even at 15 resets.
-- The frame-end gravity increment cannot affect this segment's lock bit.
private theorem segment (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose) :
    let x := fallDistance w s (duration s d) false
    Exit (int (Timed.clearance w 41 s.body.pose) < x) (impact w 41 x s.body)
      (s.body.locking + duration s d > 30) (gravity w s d).locked := by
  have floor : grounded w.board s.body.pose = false := by
    cases h : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos h] at air;omega
  have live : s.locked = false := by cases h : s.locked <;> simp [State.done,h] at on ⊢
  have space := room _ valid.1
  let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let x := fallDistance w s (duration s d) false
  have result := probes w next (duration s d) x 41 valid live space (by decide)
  change Exit ((int (Timed.clearance w 41 s.body.pose)).units < x.units) _ _ _
  rw [integral _ (by omega) (by omega)]
  simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,floor,Bool.and_false]
  split <;> exact result

theorem impact_iff (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose) :
    (∃ b, impact w 41 (fallDistance w s (duration s d) false) s.body = some b) ↔
      int (Timed.clearance w 41 s.body.pose) < fallDistance w s (duration s d) false :=
  (segment valid on cut air).1

theorem of_locked (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose) (locked : (gravity w s d).locked) :
    int (Timed.clearance w 41 s.body.pose) < fallDistance w s (duration s d) false := by
  obtain ⟨probe,finish⟩ := segment valid on cut air
  obtain ⟨b,hit,_⟩ := finish.mp locked
  exact probe.mp ⟨b,hit⟩

theorem of_excess (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose)
    (over : int (Timed.clearance w 41 s.body.pose) < fallDistance w s (duration s d) false)
    (late : s.body.locking + duration s d > 30) : (gravity w s d).locked := by
  obtain ⟨probe,finish⟩ := segment valid on cut air
  obtain ⟨b,hit⟩ := probe.mpr over
  exact finish.mpr ⟨b,hit,.inl late⟩

-- The imminent test uses 0.1 - EPSILON, not an ideal tenth of a frame.
-- The reset count matters for preceding taps, not for the fall itself.
theorem imminent_iff (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose) (aligned : s.now.val%5 = 0)
    (late : s.body.locking + minimum > 30) :
    (gravity w s d).locked = true ↔
      int (Timed.clearance w 41 s.body.pose) < fallDistance w s (duration s d) false := by
  exact ⟨of_locked valid on cut air,fun over => of_excess valid on cut air over
    (expires s d aligned late)⟩

-- The pressure table uses the longest rounded span for this length
-- across all frame-aligned departures in the query.
theorem window {root : State} {peak : Scalar} {off len : Nat}
    (valid : Active w s.body) (on : s.done = false) (cut : legalCut s d)
    (air : 0 < Timed.clearance w 41 s.body.pose) (locked : (gravity w s d).locked)
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak)
    (aligned : root.now.val%5 = 0) (stamp : s.now.val = root.now.val+off*5)
    (fits : off+(d.val+1) ≤ len) :
    int (Timed.clearance w 41 s.body.pose) <
      SpanSpeed.distance peak (SpanSpeed.window (root.now.val%50/5) len (d.val+1)) w.handling.sdf :=
  Int.lt_of_lt_of_le (of_locked valid on cut air locked)
    (SpanSpeed.window_upper finite pos high aligned stamp cut fits)

end FirstLock.Overrun
