import DeclinePrice

/- Effective unsaturated age in Graph::decline. At each charge the
   relaxed scan spends as many full beats as possible at the cheaper
   price before accepting the lift into the next charge. A stall or a
   whole-row slam can consume height but never adds an effective beat. -/
namespace FirstLock.LeakageYoung
open Scalar Aperture
open OrbitEntry (minimum Flight)
open BoundaryFlight.Stride (cell cell_range sharp)
open DeclinePrice (Enabled)

variable {w : World} {s : State} {d : Fin 10} {g : Scalar} {b : Body}
  {i j n t e : Nat} {a x y : Int}

def price (g : Scalar) (i : Nat) := (minimum g i*1000000-frac 5001 10000).floor

theorem price_mono (active : Enabled g) (le : i ≤ j) (cap : j ≤ 63) : price g i ≤ price g j := by
  have m := RowBudget.probe_mono active.1.1 (Int.le_refl g.units) le cap
  have prod : (minimum g i*1000000).units ≤ (minimum g j*1000000).units :=
    TurnTravel.ordered (Int.mul_le_mul_of_nonneg_right m (by decide)) (by decide)
  have sub : (minimum g i*1000000-frac 5001 10000).units ≤ (minimum g j*1000000-frac 5001 10000).units :=
    TurnTravel.ordered (Int.sub_le_sub_right prod _) (by decide)
  change _/(scale:Int) ≤ _/(scale:Int);simp only [scale,Nat.reducePow];omega

private theorem price_bound (active : Enabled g) (cap : i ≤ 63) (whole : 1 ≤ minimum g i) :
    0 < price g i ∧ 100000*(price g i*scale-1000000*(minimum g i).units) ≤ -50009*(scale:Int) := by
  let v := minimum g i
  have low : (scale:Int) ≤ v.units := by rw [←unit_one];exact whole
  have high : v.units ≤ 3*(scale:Int) := by
    have test := RowBudget.probe_mono (g:=g) (h:=frac 7 2) active.1.1
      (Int.le_of_lt active.1.2) cap (Nat.le_refl _)
    exact Int.le_trans test (by decide)
  have prod := precision (v.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at low high ⊢;omega)
  change _ ≤ (v*1000000).units*scale ∧ (v*1000000).units*scale ≤ _ at prod
  rw [million] at prod
  have pad : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      1000000*(frac 5001 10000).units ≤ 500101*(scale:Int) := by decide
  have sub := precision ((v*1000000).units-(frac 5001 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at low high prod pad ⊢;omega)
  change _ ≤ (v*1000000-frac 5001 10000).units*1 ∧ (v*1000000-frac 5001 10000).units*1 ≤ _ at sub
  rw [show price g i = (v*1000000-frac 5001 10000).units/(scale:Int) by rfl]
  simp only [v,scale,quantum,Nat.reducePow] at low high prod pad sub ⊢;omega

-- An n-beat interval pays the price n times even though there was
-- only one actual fractional addition, possibly with a nudge.
theorem movement (active : Enabled s.gravity) (whole : 1 ≤ minimum s.gravity s.body.turns.val)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : Flight w s.body b (distance w s d)) :
    (d.val+1:Int)*price s.gravity s.body.turns.val ≤ CoastLine.displacement s.body b := by
  have bound : s.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt active.1.2) (by decide)
  have sample := OrbitEntry.travel_error (w:=w) aligned legal plain ⟨active.1.1,bound⟩
  let i := s.body.turns.val
  let n := (d.val+1:Int)
  have err := OrbitEntry.probe_error (i:=i) (g:=s.gravity) (by dsimp only [i];omega) ⟨active.1.1,bound⟩
  have approx : 100000000000*(20*(minimum s.gravity i).units-BoundaryFlight.Stride.rate s) ≤ 3*(scale:Int) := by
    unfold BoundaryFlight.Stride.rate;rw [Int.min_eq_left bound];dsimp only [i] at err ⊢;omega
  have positive : 0 ≤ n := by dsimp only [n];omega
  have total := Int.mul_le_mul_of_nonneg_left approx positive
  rw [Int.mul_left_comm n 100000000000,Int.mul_sub,Int.mul_left_comm n 20] at total
  have cost := Int.mul_le_mul_of_nonneg_left (price_bound active (by omega) whole).2 positive
  rw [Int.mul_left_comm n 100000,Int.mul_sub,←Int.mul_assoc n _ (scale:Int),Int.mul_left_comm n 1000000] at cost
  apply Int.le_trans _ (CoastLine.rounded fly).1
  simp only [n,i,sharp,scale,Nat.reducePow] at cost total sample ⊢;omega

-- Height is relative to the lowest useful row. The minus one is
-- essential: a surviving cell may equal 999999, but not 1000000.
def space (floor : Int) (b : Body) := (signed b.pose.y-floor+1)*1000000-cell b-1

structure Plan where
  gravity : Scalar
  initial : Nat
  room : Int
  lift : Int
  active : Enabled gravity
  whole : 1 ≤ minimum gravity initial
  cap : initial ≤ 63
  nonneg : 0 ≤ room
  up : 0 ≤ lift

variable {p : Plan}

structure Slot where
  age : Int
  left : Int

def Plan.next (p : Plan) (i : Nat) (s : Slot) : Slot :=
  let v := price p.gravity i
  ⟨s.age+s.left/v,s.left%v+(if i = p.initial then p.lift else 2)*1000000⟩

def Plan.slot (p : Plan) : Nat → Slot
  | 0 => ⟨0,p.room⟩
  | j+1 => p.next (p.initial+j) (p.slot j)

def Plan.young (p : Plan) := (p.slot (63-p.initial)).age

private theorem Plan.positive (p : Plan) (cap : p.initial+j ≤ 63) : 0 < price p.gravity (p.initial+j) := by
  have whole := Int.le_trans p.whole (RowBudget.probe_mono p.active.1.1
    (h:=p.gravity) (Int.le_refl _) (Nat.le_add_right _ j) cap)
  exact (price_bound p.active cap whole).1

private theorem Plan.nonnegative (p : Plan) (cap : p.initial+j ≤ 63) : 0 ≤ (p.slot j).left := by
  cases j with
  | zero => exact p.nonneg
  | succ j =>
    have pos := p.positive (j:=j) (by omega)
    have rem := Int.emod_nonneg (p.slot j).left (Int.ne_of_gt pos)
    have up := p.up
    rw [slot];dsimp only [next];split <;> omega

private theorem Plan.mono (p : Plan) (le : i ≤ j) (cap : p.initial+j ≤ 63) :
    (p.slot i).age ≤ (p.slot j).age := by
  induction le with
  | refl => exact Int.le_refl _
  | @step k _ ih =>
    have old := ih (by omega)
    have pos := p.positive (j:=k) (by omega)
    have earned := Int.ediv_nonneg (p.nonnegative (j:=k) (by omega)) (Int.le_of_lt pos)
    rw [slot];dsimp only [next];omega

-- At price i, a path which used fewer cheap beats can still have
-- more height than the greedy scan. Credit its unspent beat count at
-- the *current* price. This makes the inequality survive the next lift.
def Fits (p : Plan) (j e : Nat) (x : Int) :=
  x+(e:Int)*price p.gravity (p.initial+j) ≤
    (p.slot j).left+(p.slot j).age*price p.gravity (p.initial+j)

theorem start (p : Plan) : Fits p 0 0 p.room := by simp [Fits,Plan.slot]

theorem Fits.pay (h : Fits p j e x) (cost : y+(n:Int)*price p.gravity (p.initial+j) ≤ x) :
    Fits p j (e+n) y := by
  unfold Fits at h ⊢;rw [Int.ofNat_add,Int.add_mul];omega

private theorem Fits.quotient (h : Fits p j e x) (room : 0 ≤ x) (cap : p.initial+j ≤ 63) :
    (e:Int) ≤ (p.slot j).age+(p.slot j).left/price p.gravity (p.initial+j) := by
  let v := price p.gravity (p.initial+j)
  have paid : ((e:Int)-(p.slot j).age)*v ≤ (p.slot j).left := by
    rw [Int.sub_mul];unfold Fits at h;dsimp only [v];omega
  have := (Int.le_ediv_iff_mul_le (p.positive cap)).mpr paid;omega

theorem Fits.bound (h : Fits p j e x) (room : 0 ≤ x) (cool : p.initial+j < 63) :
    (e:Int) ≤ p.young := by
  have age : (e:Int) ≤ (p.slot (j+1)).age := h.quotient room (by omega)
  exact Int.le_trans age (p.mono (by omega) (by omega))

theorem Fits.turn (h : Fits p j e x) (room : 0 ≤ x) (cool : p.initial+j < 63)
    (lift : y ≤ x+(if j = 0 then p.lift else 2)*1000000) : Fits p (j+1) e y := by
  let v := price p.gravity (p.initial+j)
  let q := (p.slot j).left/v
  have age : (e:Int) ≤ (p.slot j).age+q := h.quotient room (by omega)
  have rising : v ≤ price p.gravity (p.initial+(j+1)) := price_mono p.active (by omega) (by omega)
  have increase := Int.mul_le_mul_of_nonneg_left rising (Int.sub_nonneg_of_le age)
  rw [Int.sub_mul,Int.sub_mul] at increase
  have eq : (p.slot j).left%v+q*v = (p.slot j).left := by
    dsimp only [q];rw [Int.emod_def,Int.mul_comm v];omega
  have finish : p.initial+j = p.initial ↔ j = 0 := by omega
  unfold Fits at h ⊢
  rw [Plan.slot];simp only [Plan.next,finish]
  change x+(e:Int)*v ≤ (p.slot j).left+(p.slot j).age*v at h
  rw [Int.add_mul] at increase
  dsimp only [q,v] at h eq increase;omega

-- Bridge the numerical schedule to the actual available column. A
-- floor label is needed only for the useful endpoint of this flight.
theorem Fits.flight {floor : Int} (h : Fits p j e (space floor s.body))
    (same : s.gravity = p.gravity) (stage : s.body.turns.val = p.initial+j)
    (cool : s.body.turns.val < 63) (above : floor ≤ signed b.pose.y)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : Flight w s.body b (distance w s d)) :
    Fits p j (e+(d.val+1)) (space floor b) ∧ (↑(e+(d.val+1):Nat):Int) ≤ p.young := by
  have active : Enabled s.gravity := by rw [same];exact p.active
  have whole : 1 ≤ minimum s.gravity s.body.turns.val := by
    rw [same];exact Int.le_trans p.whole (RowBudget.probe_mono p.active.1.1
      (h:=p.gravity) (Int.le_refl _) (by omega) (by omega))
  have bill := movement active whole aligned legal plain fly
  rw [same,stage] at bill
  have taken : Fits p j (e+(d.val+1)) (space floor b) := by
    apply h.pay
    rw [Int.ofNat_succ]
    unfold CoastLine.displacement OrbitEntry.rows at bill;unfold space;omega
  have left : 0 ≤ space floor b := by have := cell_range b;unfold space;omega
  exact ⟨taken,taken.bound left (by omega)⟩

end FirstLock.LeakageYoung
