import Spatial
import Drift

/- A one-row gate becomes a forced lock at 50 turns since the last
   record low. The bound includes the separate binary64 roundings of
   frame endpoints, so it applies to arbitrary cuts and rising gravity. -/
namespace FirstLock.Pressure
open Spatial Scalar

def Fast (s : State) := s.now.val % 5 = 0 ∧ 16384*(quantum:Int) ≤ s.gravity.units

instance (s : State) : Decidable (Fast s) := by unfold Fast;infer_instance

def Boost (w : World) := 1637*(quantum:Int) ≤ (frac 5 100 * w.handling.sdf).units

instance (w : World) : Decidable (Boost w) := by unfold Boost;infer_instance

theorem rising (g : Scalar) (h : 16384*(quantum:Int) ≤ g.units) :
    16384*(quantum:Int) ≤ (g+increment).units := by
  apply round_lower _ 1 16384 (by decide) (by decide)
  have : 0 ≤ increment.units := by decide
  omega

private theorem elapsed (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0)
    (ok : legalCut s d) : 104800*(quantum:Int) ≤ (duration s d).units := by
  let a := s.now.val%50
  let b := endTick s d - s.now.val + a
  have room := (of_decide_eq_true ((Bool.and_eq_true ..).mp ok).1)
  have bound : a+5 ≤ b ∧ b ≤ 50 := by dsimp only [a,b,endTick] at *;omega
  have close (x : Nat) (hx : x ≤ 50) :
      (x:Int)*scale-(quantum:Int)*50 ≤ (frac x 50).units * 50 ∧
      (frac x 50).units * 50 ≤ (x:Int)*scale+(quantum:Int)*50 := by
    have eq : (x:Int)*scale = Int.ofNat (x*scale) := (Int.ofNat_mul ..).symm
    rw [eq]
    apply precision _ 50 (by decide)
    change x*scale < _
    simp only [scale, Nat.reducePow];omega
  have lo := close b bound.2
  have hi := close a (by omega)
  apply round_lower ((frac b 50).units - (frac a 50).units) 1 104800 (by decide) (by decide)
  simp only [scale,quantum,Nat.reducePow] at lo hi ⊢;omega

private theorem product (x y : Scalar) (a b c : Nat) (hc : c ≤ 2^40)
    (lower : c*1048576 ≤ a*b) (l : (a:Int)*quantum ≤ x.units) (r : (b:Int)*quantum ≤ y.units) :
    (c:Int)*quantum ≤ (x*y).units := by
  apply round_lower _ scale c (by decide) hc
  have nn : 0 ≤ (a:Int)*quantum := Int.mul_nonneg (by omega) (by decide)
  have pos : 0 ≤ y.units := Int.le_trans (Int.mul_nonneg (by omega) (by decide)) r
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_right l pos)
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left r nn)
  simp only [← Int.ofNat_mul, Int.ofNat_le]
  rw [show scale = 1048576 * quantum by decide]
  have rat := Nat.mul_le_mul_right quantum (Nat.mul_le_mul_right quantum lower)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using rat

-- All thresholds here count 2^-20 rows. 52400 is a lower bound
-- for half a subframe, 1637 for the unboosted movement at 1/64 G.
theorem excess (w : World) (s : State) (d : Fin 10) (fast : Fast s) (boost : Boost w)
    (ok : legalCut s d) (charged : 50 ≤ s.body.turns.val) :
    let dist := fallDistance w s (duration s d) false
    ¬dist < 1 ∧ ¬dist ≤ 0 ∧ ¬dist-1 ≤ 0 := by
  let dt := duration s d
  let soft := frac 5 100 * w.handling.sdf
  let base := s.gravity*dt
  let rate := if !s.soft then base else if w.handling.sdf == 41 then 400*dt
    else if base*w.handling.sdf < soft then soft else base*w.handling.sdf
  have time := elapsed s d fast.1 ok
  have baseMin : 1637*(quantum:Int) ≤ rate.units := by
    dsimp only [rate]
    split
    · exact product s.gravity dt 16384 104800 1637 (by decide) (by decide) fast.2 time
    · split
      · exact product 400 dt 16384 104800 1637 (by decide) (by decide) (by decide) time
      · split
        · exact boost
        · next h => exact Int.le_trans boost (Int.not_lt.mp h)
  let cnt := int (Int.ofNat (s.body.turns.val-30))
  have turns : 20971520*(quantum:Int) ≤ cnt.units := by
    change _ ≤ (int (↑(s.body.turns.val-30):Int)).units
    rw [integral _ (by omega) (by omega)]
    simp only [quantum,scale,Nat.reducePow];omega
  have half := product (frac 1 2) dt 524288 104800 52400 (by decide) (by decide) (by decide) time
  have accel := product (frac 1 2 * dt) cnt 52400 20971520 1048000 (by decide) (by decide) half turns
  let dist := rate + frac 1 2 * dt * cnt
  have hi : 1049637*(quantum:Int) ≤ dist.units := by
    apply round_lower _ 1 1049637 (by decide) (by decide)
    change _ ≤ rate.units + (frac 1 2 * dt * cnt).units
    omega
  have rem : (quantum:Int) ≤ (dist-1).units := by
    have h := round_lower (dist.units-(1:Scalar).units) 1 1 (by decide) (by decide)
    simpa only [Int.one_mul,show (↑(1:Nat):Int) = 1 from rfl] using
      (h (by rw [unit_one];simp only [quantum,scale,Nat.reducePow] at hi ⊢;omega))
  change ¬ dist.units < (1:Scalar).units ∧ ¬dist.units ≤ (0:Scalar).units ∧
    ¬(dist-1).units ≤ (0:Scalar).units
  rw [unit_one,unit_zero]
  simp only [quantum,scale,Nat.reducePow] at hi rem ⊢;omega

theorem new_low (p : Pose) (y : Scalar) (b : Body) (h : y.Inside p.row) :
    y > int (p.piece.origin - signed b.low) ↔ signed p.y < signed b.low := by
  have range : -199 ≤ p.piece.origin - signed b.low ∧ p.piece.origin - signed b.low < 200 :=
    row_range {p with y := b.low}
  change y.units > (int (p.piece.origin - signed b.low)).units ↔ _
  rw [integral _ (by omega) (by omega)]
  obtain ⟨l,u⟩ := h
  simp only [Pose.row,quantum,scale,Nat.reducePow] at l u ⊢;omega

-- A successful fall is the only way to lower this record. All heights
-- in one projected row give the same comparison, even without crossing.
theorem record (w : World) (b c : Body) (d : Scalar) (e : fallStep w b d = some c)
    (h : Interior c) : signed c.low ≤ signed c.pose.y ∧
    (signed b.low ≤ signed c.pose.y → c.low = b.low ∧ c.turns = b.turns ∧ c.resets = b.resets) := by
  unfold fallStep at e
  cases g : fallMotion w b.pose b.y d with
  | none => rw [g] at e;cases e
  | some pair =>
    rw [g] at e
    obtain ⟨p,y⟩ := pair
    have eq : b.recordFall p y = c := Option.some.inj e
    subst c
    unfold Body.recordFall at h ⊢
    split at h <;> rename_i low
    · rw [if_pos low]
      have moved := (new_low p y b h).mp low
      dsimp only;omega
    · rw [if_neg low]
      have stay : ¬signed p.y < signed b.low := fun lt => low ((new_low p y b h).mpr lt)
      exact ⟨Int.not_lt.mp stay,fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem full (w : World) (b : Body) (h : Interior b) (hy : -3 ≤ signed b.pose.y)
    (air : grounded w.board b.pose = false) :
    ∃ c, fallStep w b 1 = some c ∧ c.pose = b.pose.move 0 (-1) ∧ Interior c := by
  have proj := interior_full w b h
  rw [if_neg (by simp [air])] at proj
  cases e : fallStep w b 1 with
  | none => rw [e] at proj; cases proj
  | some c =>
    rw [e] at proj
    exact ⟨c,rfl,Option.some.inj proj,(interior_fall w b c h hy _ (by decide) (by decide) e).1⟩

private theorem impact (w : World) (s : State) (dt dist : Scalar)
    (h : Interior s.body) (height : -3 ≤ signed s.body.pose.y)
    (air : grounded w.board s.body.pose = false)
    (floor : grounded w.board (s.body.pose.move 0 (-1)))
    (low : signed s.body.low ≤ signed (s.body.pose.move 0 (-1)).y)
    (reset : 15 ≤ s.body.resets.val)
    (speed : ¬dist < 1 ∧ ¬dist ≤ 0 ∧ ¬dist-1 ≤ 0) :
    let z := descend w dt false 41 dist s
    z.locked = true ∧ z.target = ⟨s.body.pose.move 0 (-1),.plain,s.held⟩ := by
  obtain ⟨c,e,pose,hi⟩ := full w s.body h height air
  have kept := (record w s.body c _ e hi).2 (by rwa [pose])
  have same : (c.pose.y == s.body.pose.y) = false := by
    rw [pose];exact (beq_eq_false_iff_ne ..).mpr (row_below _ height).2
  have capped : c.resets.val ≥ 15 := by rwa [kept.2.2]
  have ground : grounded w.board c.pose := by rwa [pose]
  let b := {c with spin:=Spin.plain}
  have stop := grounded_stop w b hi ground
  rw [descend]
  simp only [speed.2.1,speed.1,if_false,e,same,Bool.false_eq_true]
  rw [descend]
  simp only [speed.2.2,if_false,show fallStep w {c with spin:=.plain} = fun _ => none from funext stop]
  let final := {b with locking:=b.locking+dt}
  have still : slam w 41 final = final := by
    rw [slam,grounded_stop w final hi ground 1]
  simp only [decide_eq_true capped,Bool.or_true,if_true,lock,State.target]
  change True ∧ Target.mk (slam w 41 final).pose (slam w 41 final).spin s.held = _
  rw [still, ← pose]
  exact ⟨trivial,rfl⟩

theorem forced_gate (w : World) (s : State) (d : Fin 10) (on : s.done = false)
    (legal : legalCut s d) (fast : Fast s) (boost : Boost w) (h : Interior s.body)
    (height : -3 ≤ signed s.body.pose.y) (air : grounded w.board s.body.pose = false)
    (floor : grounded w.board (s.body.pose.move 0 (-1)))
    (low : signed s.body.low ≤ signed (s.body.pose.move 0 (-1)).y)
    (reset : 15 ≤ s.body.resets.val) (charged : 50 ≤ s.body.turns.val) :
    (gravity w s d).locked = true ∧
    (gravity w s d).target = ⟨s.body.pose.move 0 (-1),.plain,s.held⟩ := by
  let advanced := {s with now := Fin.ofNat' (endTick s d) (by decide), safe := cap 7 (s.safe.val-1)}
  have hit := impact w advanced (duration s d) _ h height air floor low reset
    (excess w s d fast boost legal charged)
  simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,air,Bool.and_false]
  split <;> exact hit

end FirstLock.Pressure
