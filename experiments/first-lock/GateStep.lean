import GateHeight

/- Charge only effective time. An airborne cut pays its actual span;
   a blocked wait or instant shift cannot spend any phase. Store the
   credit as a potential at the current state, so no lifetime bound on
   the number of rotations or on time spent inside the room is needed. -/
namespace FirstLock.GateStep
open Scalar Dominance Aperture GateLoss GateLedger GateHeight
open Agenda (here)
open CoastWave (rate)
open OrbitEntry (rows Flight minimum Aligned)
open BoundaryFlight.Stride (Grid cell cell_range)
open RowBudget (unit)

variable {w : World} {root s q : State} {d : Fin 10} {n t end' : Nat} {kick : Bool}
  {floor : Int} {g : Scalar}

def Door (w : World) (s q : State) (n : Nat) :=
  Mouth w s q n ∧ 1 < Timed.clearance w 41 s.body.pose

-- The two geometry tests are independent: a one-row end which is on
-- support could be an overrun, and a longer ray may be crossed uncut.
theorem through (status : Aperture.Motion w 2000000 s q n kick) (move : Move w s q n kick)
    (gate : Door w s q n) :
    ∃ d : Fin 10, n = d.val+1 ∧ q = gravity w s d ∧ s.done = false ∧ legalCut s d ∧
      s.now.val%5 = 0 ∧ s.soft = false ∧ 1 ≤ distance w s d ∧
      (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale ∧
      q.done = false ∧ Grid q.body := by
  obtain ⟨a,time,plain,small,grid,flight,_,_⟩ := crossing status gate.1
  obtain ⟨_,down,_⟩ := gate.1
  have space := gate.2
  have fits : (distance w s a).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale := by
    obtain ⟨i,m,lower,_,row,raw⟩ := flight
    have := cell_range s.body
    dsimp only at raw
    simp only [BoundaryFlight.Stride.quantize,scale,Nat.reducePow] at lower ⊢;omega
  cases move with
  | fall d on' legal aligned live sample =>
    have same : d = a := by omega
    subst a
    exact ⟨d,rfl,rfl,on',legal,aligned,plain,(sample plain small).1,fits,live,grid⟩
  | _ => omega

-- An unblocked genuine flight within the charged interval. One row
-- per beat is a lower bound, and two is the upper bound while the
-- final saturated gate is still open. Keep the complete k-beat carry.
structure FlightCost (root : State) (t n : Nat) (s q : State) : Prop where
  down : (n:Int) ≤ rows s.body q.body
  high : rows s.body q.body ≤ (n:Int)*2
  bill : (cell s.body+((n:Int)*2-rows s.body q.body)*1000000)*unit+spent root t ≤
    cell q.body*unit+spent root (t+n)+((n:Int)*charge s.body.turns.val)*unit

theorem flight (valid : 0 ≤ s.gravity.units) (now : here s = here root+t)
    (same : s.gravity = rate root t) (one : 1 ≤ minimum s.gravity s.body.turns.val)
    (open' : minimum s.gravity 63 < GateLoss.skip) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false)
    (fly : Flight w s.body q.body (distance w s d)) : FlightCost root t (d.val+1) s q := by
  have small := cool open'
  have speed : CoastLine.Speed s.gravity := ⟨valid,Int.lt_trans small (by decide)⟩
  have charged : 30 ≤ s.body.turns.val := by
    have lo := CoastLine.natural_min speed one
    have hi := CoastLine.prices speed
    unfold CoastLine.boost at lo;omega
  have bounds := CoastLine.physical speed one aligned legal plain fly
  have min := bounds.down
  have max := bounds.stop small
  have start := cell_range s.body
  have finish := cell_range q.body
  unfold CoastLine.displacement at min max
  have frame : (here root+t)%10+(d.val+1) ≤ 10 := by
    rw [←now]
    have le := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
    unfold endTick at le;unfold here;omega
  have due := payment valid small aligned legal plain charged fly
  refine ⟨by omega,by omega,?_⟩
  rw [interval frame,←same,Int.ofNat_succ]
  simp only [CoastLine.displacement,unit,scale,Nat.reducePow] at due ⊢;omega

-- At an airborne one-row door the whole elapsed interval is exactly
-- one beat. This also makes the first closed departure an exact cap.
theorem FlightCost.single (h : FlightCost root t n s q) (gate : Door w s q n) :
    n = 1 ∧ (cell s.body+1000000)*unit+spent root t ≤
      cell q.body*unit+spent root (t+n)+charge s.body.turns.val*unit := by
  have down := h.down
  have span := gate.1.1
  have row : rows s.body q.body = 1 := gate.1.2.1
  have exact : n = 1 := by omega
  have cost := h.bill
  rw [exact,row,Int.ofNat_one,Int.one_mul,Int.one_mul] at cost
  rw [exact];exact ⟨rfl,cost⟩

def Credit (root : State) (end' t : Nat) (floor : Int) (b : Body) :=
  spent root end'+left floor b*unit < cell b*unit+spent root t

theorem enter (h : FlightCost root t n s q) (gate : Door w s q n)
    (above : floor ≤ signed q.body.pose.y) (kept : s.body.turns.val ≤ q.body.turns.val)
    (accepted : spent root end'+left floor s.body*unit < 1000000*unit) :
    Credit root end' (t+n) floor q.body := by
  have cost := (h.single gate).2
  have space := paid_rows (n:=1) (y:=signed s.body.pose.y) above (by rw [gate.1.2.1];decide) kept (by omega)
  change left floor q.body+_ ≤ left floor s.body at space
  have before := mono root (Nat.zero_le t)
  have := cell_range s.body
  simp only [Credit,spent,unit,scale,Int.ofNat_one,Int.one_mul,Nat.reducePow] at before accepted cost space ⊢;omega

theorem Credit.fly (h : Credit root end' t floor s.body) (cost : FlightCost root t n s q)
    (above : floor ≤ signed q.body.pose.y) (kept : s.body.turns.val ≤ q.body.turns.val) :
    Credit root end' (t+n) floor q.body := by
  have space := paid_rows above cost.down kept (by omega)
  change left floor q.body+_ ≤ left floor s.body at space
  have actual := cost.bill
  have high := cost.high
  simp only [Credit,unit,scale,Nat.reducePow] at actual h ⊢;omega

theorem Credit.slide (h : Credit root end' t floor s.body) (same : cell q.body = cell s.body)
    (room : left floor q.body ≤ left floor s.body) (n : Nat) : Credit root end' (t+n) floor q.body := by
  have := mono root (show t ≤ t+n by omega)
  unfold Credit;rw [same]
  simp only [Credit,unit,scale,Nat.reducePow] at h ⊢;omega

theorem Credit.finish (h : Credit root end' t floor s.body) (price : FlightCost root t n s q)
    (gate : Door w s q n) (full : s.body.turns.val = 63) (before : t < end') : False := by
  obtain ⟨time,actual⟩ := price.single gate
  have stop := mono root (show t+n ≤ end' by omega)
  have zero : left floor s.body = 0 := by
    unfold left reserve;rw [full,show charge 63 = 0 by decide,Int.mul_zero]
  have := cell_range q.body
  unfold Credit at h
  rw [zero] at h
  rw [full,show charge 63 = 0 by decide] at actual
  simp only [unit,scale,Nat.reducePow] at h actual;omega

end FirstLock.GateStep
