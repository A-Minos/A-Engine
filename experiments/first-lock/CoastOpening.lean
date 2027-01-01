import CoastSplit

/- Opening correction in coast_entry. A long wait is priced by its
   *total* surplus. For an actual one-beat interval use the launch
   row, including both possible origins of normalized cell one. -/
namespace FirstLock.CoastOpening
open Scalar CoastLine Aperture
open CoastPrefix (debit quote)
open BoundaryFlight.Stride (cell cell_range Grid)

variable {root s : State} {w : World} {d : Fin 10} {x y : Scalar} {t : Nat}
  {a l : Label} {m h : Int}

private def step (root : State) (extra : Nat) :=
  let dt := duration root 0
  root.gravity*dt + frac 1 2*dt*int extra

def wins (row phase : Int) (speed : Scalar) (sum : Int) :=
  decide (int sum+frac 1 2 < OrbitSchedule.lower_sample row phase speed*1000000)

def bonus (root : State) (t : Nat) (z : Target) (l : Label) : Int :=
  if t = 0 ∧ quarter root.gravity (debit root t) ∧
      wins z.pose.row l.phase (step root (l.turns-30)) (l.phase+debit root t+boost l.turns)
  then 1 else 0

def charge (root : State) (t : Nat) (z : Target) (l : Label) :=
  {l with phase:=l.phase+bonus root t z l}

-- No monotonicity of tie decisions is needed. A strict decrease in
-- starting cell or boost pays for the entire possible correction.
theorem ordered (order : a.covers l) (root : State) (t : Nat) (z : Target) (g : Scalar)
    (r : CoastLine.Band) (j : Nat) :
    ((charge root t z a).fall g (debit root t) r j).covers
      ((charge root t z l).fall g (debit root t) r j) := by
  by_cases same : a.phase = l.phase ∧ a.turns-30 = l.turns-30
  · have eq : bonus root t z a = bonus root t z l := by simp only [bonus,boost,same.1,same.2]
    apply Label.covers.fall
    dsimp only [charge,Label.covers] at order ⊢;omega
  have cap (l : Label) : 0 ≤ bonus root t z l ∧ bonus root t z l ≤ 1 := by unfold bonus;split <;> omega
  have low := cap l
  have high := cap a
  dsimp only [charge,Label.fall,Label.covers,boost] at order ⊢;omega

-- Compare the sampled relative binary height with the actual integer
-- microcell count. All multiplications and the half-cell addition are
-- separate binary operations, not real arithmetic or a fused test.
private theorem measured (near : Micro.Near y m) (range : -400000000 ≤ m ∧ m ≤ 400000000)
    (cost : 0 ≤ h ∧ h ≤ 4000000) (below : x ≤ y) (hit : int h+frac 1 2 < x*1000000) : h < m := by
  have tight := near.tight
  have up : (x*1000000).units ≤ (y*1000000).units :=
    TurnTravel.ordered (Int.mul_le_mul_of_nonneg_right below (by decide)) (by decide)
  have test : (int h+frac 1 2).units < (y*1000000).units := Int.lt_of_lt_of_le hit up
  have half : 2*(frac 1 2).units = (scale:Int) := by decide
  have plus := precision ((int h).units+(frac 1 2).units) 1 (by decide)
    (by rw [integral _ (by omega) (by omega)];simp only [scale,Nat.reducePow] at half ⊢;omega)
  change _ ≤ (int h+frac 1 2).units*1 ∧ (int h+frac 1 2).units*1 ≤ _ at plus
  rw [integral _ (by omega) (by omega)] at plus
  have prod := precision (y.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [Micro.pad,Micro.fine,scale,Nat.reducePow] at tight ⊢;omega)
  change _ ≤ (y*1000000).units*scale ∧ (y*1000000).units*scale ≤ _ at prod
  rw [million] at prod
  simp only [Micro.pad,Micro.fine,scale,quantum,Nat.reducePow] at prod tight plus half;omega

theorem single (valid : Reach.Valid w s.body) (aligned : OrbitEntry.Aligned w s.body)
    (live : s.done = false) (cut : legalCut s d) (one : 1 ≤ distance w s d)
    (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (grid : Grid (gravity w s d).body) (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (cost : 0 ≤ h ∧ h ≤ 4000000) (hit : wins s.body.pose.row (cell s.body) (distance w s d) h) :
    h < cell s.body+displacement s.body (gravity w s d).body := by
  let b := (gravity w s d).body
  have start := row_range s.body.pose
  have finish := row_range b.pose
  have range := cell_range b
  have near := grid.exact.translate (by change -300000000 ≤ (b.pose.row-1)*1000000+cell b;omega)
    (by change (b.pose.row-1)*1000000+cell b ≤ 300000000;omega) (-(s.body.pose.row-1)) (by omega) (by omega)
  have moved : b.y+int (-(s.body.pose.row-1)) = b.y-int (s.body.pose.row-1) := by
    change round (b.y.units+(int _).units) 1 = round (b.y.units-(int _).units) 1
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega),Int.neg_mul,←Int.sub_eq_add_neg]
  let m := (b.pose.row-1)*1000000+cell b + -(s.body.pose.row-1)*1000000
  have accurate : Micro.Near (b.y-int (s.body.pose.row-1)) m := by rw [←moved];exact near
  have low := OrbitSchedule.lower_sample_le valid aligned live cut one fit
  have paid := measured accurate (by dsimp only [m];omega) cost low (of_decide_eq_true hit)
  change h < cell s.body+displacement s.body b
  change b.pose.piece = s.body.pose.piece at kind
  simp only [displacement,OrbitEntry.rows,m,Pose.row,kind] at paid ⊢;omega

-- A real opening is either one measured beat or at least two beats at
-- the same departure gravity. In the second case the extra cell is
-- present even on a row that lost the one-beat tie.
theorem opening_price (valid : Reach.Valid w s.body) (aligned : OrbitEntry.Aligned w s.body)
    (live : s.done = false) (grid : s.now.val%5 = 0) (plain : s.soft = false)
    (speed : Speed s.gravity) (cut : legalCut s d) (one : 1 ≤ distance w s d)
    (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (fly : OrbitEntry.Flight w s.body (gravity w s d).body (distance w s d))
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (clock : t = 0 → root.now = s.now ∧ root.gravity = s.gravity)
    (plan : CoastSplit.Budget root t s.body (gravity w s d).body (d.val+1)) :
    debit root t+boost s.body.turns.val+bonus root t s.target ⟨cell s.body,s.body.turns.val⟩ ≤
      CoastSplit.cut root t s.body (gravity w s d).body (d.val+1) 1-cell s.body := by
  unfold bonus;split
  · rename_i decision
    obtain ⟨first,test,hit⟩ := decision
    obtain ⟨same,rate⟩ := clock first
    rw [rate] at test
    have price := CoastPrefix.width plan.speed
    have size : 0 ≤ debit root t ∧ debit root t ≤ 400000 := ⟨price.1,price.2.1⟩
    suffices (d.val+1:Int)*(debit root t+boost s.body.turns.val) <
        displacement s.body (gravity w s d).body by
      have initial : debit root t = quote (CoastWave.rate root t) 1 := by
        rw [first,CoastPrefix.initial]
      have paid := CoastSplit.opening_surplus plan (by omega)
        (by rw [←initial,Int.ofNat_succ];exact this)
      omega
    by_cases long : 2 ≤ d.val+1
    · exact extra speed size test grid cut plain long fly
    have zero : d = 0 := Fin.ext (by change d.val = 0;omega)
    subst d
    have exact : step root (s.body.turns.val-30) = distance w s 0 := by
      have dt : duration root 0 = duration s 0 := by simp only [duration,endTick,same]
      simp [step,dt,rate,distance,fallDistance,plain]
    dsimp only at hit
    rw [exact] at hit
    have := cell_range s.body
    have actual := single valid aligned live cut one fit fly.1 kind (by dsimp only [boost];omega) hit
    change (0+1:Int)*_ < _
    rw [Int.zero_add,Int.one_mul];omega
  · have cost := (CoastSplit.interpolate plan (show 0 < d.val+1 by omega)).2
    rw [(CoastSplit.endpoints plan).1,Nat.add_zero] at cost
    rw [Int.add_zero];exact cost

-- Same charge and fractional launch, consecutive absolute rows. The
-- single-beat half tie goes opposite ways, but both two-beat waits
-- have a surplus, spent on beat one after reserving beat two.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem calibration :
    let w : World := ⟨[1048576,0,0,0,0,0,0,0,0,0],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let a : State := ⟨⟨Pose.make .i 3 22,frac 14000002 1000000,coord (-1),.plain,15,55,31,0⟩,
      0,frac 2500005 1000000,false,true,0,false,false⟩
    let b := {a with body:={a.body with pose:=Pose.make .i 3 21,y:=frac 15000002 1000000}}
    let c := {a with gravity:=frac 2499999502 1000000000}
    bonus a 0 a.target ⟨2,55⟩ = 1 ∧ bonus b 0 b.target ⟨2,55⟩ = 0 ∧
      cell (gravity w a 0).body = 500003 ∧ cell (gravity w b 0).body = 500002 ∧
      CoastSplit.cut a 0 a.body (gravity w a 1).body 2 1 = 1500003 ∧
      CoastSplit.cut b 0 b.body (gravity w b 1).body 2 1 = 1500003 ∧
      natural c.gravity = 250000 ∧ displacement c.body (gravity w c 9).body = 15000000 := by
  dsimp only;decide

end FirstLock.CoastOpening
