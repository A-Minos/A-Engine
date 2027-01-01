import ApproachHeight

/- A hot timer cannot cause a direct lock while the current column has
   more clearance than the whole remaining flight. A successful movement
   leaves the column argument behind, but consumes a spare reset first. -/
namespace FirstLock.Approach
open Scalar Dominance TurnTravel Agenda

private def rate (soft : Nat) (b : Body) := soft + (b.turns.val-30)*50000

def Long (w : World) (soft : Nat) (b : Body) (k : Nat) :=
  b.resets.val+1 < 15 ∧ 1000000+k*rate soft b < Timed.clearance w 41 b.pose * 1000000

instance (w : World) (soft : Nat) (b : Body) (k : Nat) : Decidable (Long w soft b k) := by
  unfold Long;infer_instance

-- The lower edge of the first supported row in the falling_y coordinate.
-- Charge one full row only at entry. Subsequent waits keep their exact
-- fractional progress, including the endpoint at a logic-frame cut.
private def supportRow (w : World) (p : Pose) := p.row + (Timed.clearance w 41 p:Int) - 1

private def Flying (w : World) (soft : Nat) (b : Body) (k : Nat) :=
  b.resets.val+1 < 15 ∧ 1000000*b.y.units + (↑(k*rate soft b):Int)*scale <
    1000000*supportRow w b.pose*scale

variable {w : World} {s : State} {b c : Body} {soft k : Nat} {inside : State → Bool}

-- The same strict comparison fits the two unsaturated u32 expressions.
theorem long_words (v : Active w s.body) (maximal : soft ≤ 40000000) (safe : k < s.safe.val) :
    Timed.clearance w 41 s.body.pose * 1000000 ≤ Suffix.impossible ∧
    1000000+k*(soft+(s.body.turns.val-30)*50000) ≤ Suffix.impossible := by
  have cells := room s.body.pose v.1
  have high := Nat.mul_le_mul (show k ≤ 6 by omega)
    (show soft+(s.body.turns.val-30)*50000 ≤ 41650000 by omega)
  unfold Suffix.impossible;omega

private theorem start_flying (v : Active w b) (h : Long w soft b k) : Flying w soft b k := by
  refine ⟨h.1,?_⟩
  have high := v.good.2
  have room := h.2
  simp only [supportRow,scale,Nat.reducePow] at high ⊢;omega

private theorem Flying.air (h : Flying w soft b k) (v : Active w b) :
    grounded w.board b.pose = false := by
  apply Bool.eq_false_iff.mpr;intro floor
  have limit := h.2
  have low := v.good.1
  rw [supportRow,Timed.clearance,if_pos floor] at limit
  generalize k*rate soft b = n at limit
  simp only [scale,Nat.reducePow] at low limit;omega

private theorem clearance_extra (n : Nat) (p : Pose) (bound : Timed.clearance w n p < n) :
    Timed.clearance w (n+1) p = Timed.clearance w n p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [Timed.clearance] at bound
    rw [Timed.clearance,Timed.clearance.eq_2 w p n]
    split at bound <;> rename_i test
    · rw [if_pos test,if_pos test]
    · rw [if_neg test,if_neg test,ih _ (by omega)]

-- Gravity never changes the support of a column. It can only decrease
-- the two local counters, including on a new low in a fractional probe.
private structure Coast (w : World) (b c : Body) : Prop where
  column : supportRow w c.pose = supportRow w b.pose
  height : signed c.pose.y ≤ signed b.pose.y
  low : min (signed b.low) (signed c.pose.y) ≤ signed c.low
  turns : c.turns.val ≤ b.turns.val
  resets : c.resets.val ≤ b.resets.val

private theorem Coast.refl (w : World) (b : Body) : Coast w b b :=
  ⟨rfl,Int.le_refl _,Int.min_le_left ..,Nat.le_refl _,Nat.le_refl _⟩

private theorem Coast.trans {x : Body} (h : Coast w b c) (g : Coast w c x) : Coast w b x := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨f,g,h,i,j⟩ := g
  exact ⟨f.trans a,by omega,by omega,by omega,by omega⟩

private theorem probe {d : Scalar} (v : Active w b) (air : grounded w.board b.pose = false)
    (valid : Active w c) (hit : fallStep w b d = some c)
    (atRow : (d ≠ 1 ∧ c.pose = b.pose) ∨ (c.pose = b.pose.move 0 (-1) ∧ c.pose.y ≠ b.pose.y)) :
    Coast w b c := by
  have same : supportRow w c.pose = supportRow w b.pose ∧ signed c.pose.y ≤ signed b.pose.y := by
    rcases atRow with ⟨_,eq⟩|⟨eq,_⟩
    · rw [eq];exact ⟨rfl,Int.le_refl _⟩
    · have row := (row_below b.pose (clear_y _ _ v.1).1).1
      have len := clearance_extra 41 b.pose (room _ v.1)
      rw [Timed.clearance,if_neg (by simp [air])] at len
      rw [eq]
      constructor
      · unfold supportRow;rw [row,← len];omega
      · simp only [Pose.row,Pose.move,Pose.make] at row ⊢;omega
  rcases (Natural.Power.record valid hit).2 with ⟨_,low,t,r⟩|⟨_,low,t,r⟩ <;>
    exact ⟨same.1,same.2,by rw [low];omega,by rw [t];omega,by rw [r];omega⟩

private theorem coast (v : Active w s.body) (live : s.locked = false)
    (dt d : Scalar) (n : Nat) :
    let q := descend w dt false n d s
    Coast w s.body q.body ∧ (q.locked → grounded w.board q.body.pose) := by
  have stay (q : State) (on : q.locked = false) :
      Coast w q.body q.body ∧ (q.locked → grounded w.board q.body.pose) :=
    ⟨Coast.refl ..,by simp [on]⟩
  induction n generalizing s d with
  | zero => exact stay s live
  | succ n ih =>
    rw [descend];split
    · exact stay s live
    · rename_i pos;dsimp only
      cases floor : grounded w.board s.body.pose with
      | true =>
        let b := {s.body with locking:=s.body.locking+dt}
        have stop : slam w 41 b = b := by rw [slam,supported w b v.good floor]
        have same : Coast w s.body b :=
          ⟨rfl,Int.le_refl _,Int.min_le_left ..,Nat.le_refl _,Nat.le_refl _⟩
        rw [supported w s.body v.good floor];dsimp only;split
        · rw [lock];change Coast w s.body (slam w 41 b) ∧ _
          simp only [stop];exact ⟨same,fun _ => floor⟩
        · exact ⟨same,fun _ => floor⟩
      | false =>
        let step := if d < 1 then d else (1:Scalar)
        have dist : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · rename_i lt;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt lt⟩
          · decide
        obtain ⟨c,hit,valid,_,loc⟩ := clear_step v floor step dist.1 dist.2
        let q := {s with body:=Timed.erased s.body c}
        have active : Active w q.body := by dsimp only [q,Timed.erased];split <;> exact valid
        have first : Coast w s.body q.body := by
          have h := probe v floor valid hit loc
          dsimp only [q,Timed.erased];split <;> exact ⟨h.column,h.height,h.low,h.turns,h.resets⟩
        rw [hit]
        obtain ⟨rest,ground⟩ := ih (s:=q) active live (d-step)
        exact ⟨first.trans rest,ground⟩

private theorem fly (travel : Reach w inside soft) (mem : inside s) (v : Active w s.body)
    (live : s.done = false) (h : Flying w soft s.body k) (d : Fin 10) (legal : legalCut s d)
    (enough : d.val+1 ≤ k) :
    let q := gravity w s d
    q.locked = false ∧ Flying w soft q.body (k-(d.val+1)) ∧
      min (signed s.body.low) (signed q.body.pose.y) ≤ signed q.body.low := by
  let dt := duration s d
  let q := gravity w s d
  let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let distance := fallDistance w s dt false
  have air := h.air v
  have pos : q.body = (descend w dt false 41 distance next).body ∧
      q.locked = (descend w dt false 41 distance next).locked := by
    simp only [q,gravity,live,legal,air,Bool.and_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> exact ⟨rfl,rfl⟩
  have on : next.locked = false := by simp [State.done] at live;exact live.1
  have ray : Coast w s.body q.body ∧ (q.locked → grounded w.board q.body.pose) := by
    rw [pos.1,pos.2];exact coast (s:=next) v on dt distance 41
  obtain ⟨upper,budget⟩ := travel.travel s mem air d legal
  have step : 1000000*q.body.y.units ≤ 1000000*s.body.y.units +
      (↑((d.val+1)*rate soft s.body):Int)*scale := by
    have height : q.body.y.units ≤ s.body.y.units + max 0 distance.units + (176000+3*(41:Int))*Micro.fine := by
      rw [pos.1];exact segment_height (s:=next) v dt false 41 distance upper 176000 (.inl rfl)
    simp only [Int.ofNat_mul,rate,Int.ofNat_add,show (↑(50000:Nat):Int) = 50000 from rfl,
      distance,dt,boost,scale,Micro.fine,Nat.reducePow] at height budget ⊢;omega
  have split : (d.val+1)*rate soft s.body+(k-(d.val+1))*rate soft q.body ≤ k*rate soft s.body := by
    have cheaper : rate soft q.body ≤ rate soft s.body := by
      have := ray.1.turns;unfold rate;omega
    have rest := Nat.mul_le_mul_left (k-(d.val+1)) cheaper
    exact Nat.le_trans (Nat.add_le_add_left rest _)
      (by rw [← Nat.add_mul,Nat.add_sub_of_le enough];exact Nat.le_refl _)
  have after : Flying w soft q.body (k-(d.val+1)) := by
    have left := h.2
    have spare := h.1
    have dec := ray.1.resets
    refine ⟨by omega,?_⟩
    rw [ray.1.column]
    simp only [scale,Nat.reducePow] at step left ⊢;omega
  have valid : Active w q.body := (path w s [.wait d] v).1
  exact ⟨Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion ((ray.2 yes).symm.trans (after.air valid))),
    after,ray.1.low⟩

variable {u : Agenda.Window} {one : Bool} {g : Suffix.Stage} {l : List Action} {t cut : Nat}

theorem before_room (ctx : Corridor u inside one g) (travel : Reach u.world inside soft)
    (cover : ∀ x, u.reached x → x.done = false → here x ≤ cut → inside x)
    (aligned : u.root.1.now.val%5 = 0) (reach : u.reached s) (live : s.done = false)
    (valid : Active u.world s.body) (goal : (play u.world s l).held = s.held)
    (win : u.Win s l t) (endOK : t ≤ cut) (safe : cut-here s < s.safe.val)
    (early : Bool) (above : early → 0 < g.steps s.target →
      g.high s.target < signed s.body.low ∧
        (Ready one s.body (cut-here s) ∨ Long u.world soft s.body (cut-here s))) :
    ∃ pre tail, l = pre++tail ∧ Road u.world inside g s pre ∧
      here (play u.world s pre) ≤ t ∧ (early → here (play u.world s pre) < t) :=
  before_with ctx (Flying u.world soft) (fun _ _ h => h.1)
    (fun _ mem v on _ => fly travel mem v on) cover aligned reach live valid goal win endOK safe early
    (fun h pos => (above h pos).imp_right (Or.imp_right (start_flying valid)))

end FirstLock.Approach
