import DeclinePath

/- One stable full-charge step in Graph::leakage. The binary distance
   is the difference-of-frame-endpoints flight, not n times either the
   one-beat minimum or an exact real rate. Preserve the absolute row
   of the last fractional probe, including its half-cell ties. -/
namespace FirstLock.LeakageStep
open Scalar Dominance Aperture
open DeclinePrice (Enabled full_span)
open BoundaryFlight.Stride (cell cell_range Grid sharp)
open OrbitEntry (rows Flight)

variable {w : World} {s : State} {b : Body} {d : Fin 10} {x : Scalar}
  {p r : Int} {n i : Nat}

def amount (n : Nat) (x : Scalar) := (int (2*(n:Int))-x)*1000000

def low (n : Nat) (x : Scalar) := (amount n x+frac 4999 10000).floor

def high (n : Nat) (x : Scalar) := (amount n x+frac 5001 10000).floor

-- r is origin minus pose.y. The row mask stores pose.y+3; the base
-- in Rust is (origin+1+2n-(pose.y+3))*ROW+p, exactly this integer.
def base (r p : Int) (n : Nat) := (r-2+2*(n:Int))*1000000+p

def wins (r p : Int) (n : Nat) (x : Scalar) :=
  let v := base r p n
  let fraction := x-int (2*(n:Int)-1)
  decide (v+1000000-high n x+1 ≤ Phase.digits (int v/1000000+fraction))

def loss (r p : Int) (n : Nat) (x : Scalar) :=
  if low n x ≠ high n x ∧ wins r p n x then low n x else high n x

def Span (n : Nat) (x : Scalar) :=
  1 ≤ n ∧ n ≤ 10 ∧ (2*(n:Int)-1)*scale < x.units ∧ x.units < 2*(n:Int)*scale

-- The actual loss, before the endpoint nudge, lies in the padded
-- interval. Either the prices agree or their difference is one.
theorem prices (span : Span n x) :
    0 ≤ low n x ∧ low n x ≤ high n x ∧ high n x ≤ low n x+1 ∧
    low n x ≤ 2*(n:Int)*1000000+sharp (-x.units) ∧
    2*(n:Int)*1000000-sharp x.units ≤ high n x := by
  let y := int (2*(n:Int))-x
  let diff := (int (2*(n:Int))).units-x.units
  let u := diff/(↑(2^1032:Nat):Int)
  have raw := round_lattice 1032 (by decide) diff 1 u (u+1) (by decide)
    (by dsimp only [diff];rw [integral _ (by unfold Span at span;omega) (by unfold Span at span;omega)]
        simp only [Span,scale,Nat.reducePow] at span ⊢;omega)
    (by simp only [u,Nat.reducePow];omega) (by simp only [u,Nat.reducePow];omega)
  change u*↑(2^1032:Nat) ≤ y.units ∧ y.units ≤ (u+1)*↑(2^1032:Nat) at raw
  dsimp only [u,diff] at raw
  rw [integral _ (by unfold Span at span;omega) (by unfold Span at span;omega)] at raw
  have prod := precision (y.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [Span,scale,Nat.reducePow] at raw span ⊢;omega)
  change _ ≤ (amount n x).units*scale ∧ (amount n x).units*scale ≤ _ at prod
  rw [million] at prod
  have left : 499899*(scale:Int) ≤ 1000000*(frac 4999 10000).units ∧
      1000000*(frac 4999 10000).units ≤ 499901*(scale:Int) := by decide
  have right : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      1000000*(frac 5001 10000).units ≤ 500101*(scale:Int) := by decide
  have a := precision ((amount n x).units+(frac 4999 10000).units) 1 (by decide)
    (by simp only [Span,scale,quantum,Nat.reducePow] at left span raw prod ⊢;omega)
  have z := precision ((amount n x).units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [Span,scale,quantum,Nat.reducePow] at right span raw prod ⊢;omega)
  change _ ≤ (amount n x+frac 4999 10000).units*1 ∧ (amount n x+frac 4999 10000).units*1 ≤ _ at a
  change _ ≤ (amount n x+frac 5001 10000).units*1 ∧ (amount n x+frac 5001 10000).units*1 ≤ _ at z
  rw [show low n x = (amount n x+frac 4999 10000).units/(scale:Int) by rfl,
    show high n x = (amount n x+frac 5001 10000).units/(scale:Int) by rfl]
  simp only [Span,sharp,scale,quantum,Nat.reducePow] at span raw prod left right a z ⊢;omega

-- The Rust comparison is made before flooring. Since the threshold
-- is an exactly representable integer it agrees with the digit test.
theorem wins_iff (span : Span n x) (row : -2 ≤ r ∧ r ≤ 41) (phase : 1 ≤ p ∧ p < 1000000) :
    let v := base r p n
    let moved := int v/1000000+(x-int (2*(n:Int)-1))
    wins r p n x ↔ int (v+1000000-high n x+1) ≤ moved*1000000+frac 1 2 := by
  have size := prices span
  have bound : 0 ≤ high n x ∧ high n x ≤ 1000001 := by
    simp only [Span,sharp,scale,Nat.reducePow] at span size;omega
  have n' := span.2.1
  unfold wins;dsimp only;rw [decide_eq_true_eq]
  let v := base r p n
  let y := (int v/1000000+(x-int (2*(n:Int)-1)))*1000000+frac 1 2
  change v+1000000-high n x+1 ≤ y.units/(scale:Int) ↔ (int (v+1000000-high n x+1)).units ≤ y.units
  rw [integral _ (by dsimp only [v,base];omega) (by dsimp only [v,base];omega)]
  exact Int.le_ediv_iff_mul_le (by decide)

-- A flight strictly between two integers has the same last fraction
-- as the Rust probe. 'wins' here means the rounded height is high,
-- hence the loss is the smaller of the two prices.
theorem win (span : Span n x) (upper : wins r p n x) :
    (r-1+2*(n:Int))*1000000+p-high n x+1 ≤ OrbitSchedule.projected r p x := by
  have height : x.floor = 2*(n:Int)-1 := by
    change x.units/(scale:Int) = _
    simp only [Span,scale,Nat.reducePow] at span ⊢;omega
  have cast : (x.floor.toNat:Int) = 2*(n:Int)-1 := by
    rw [Int.toNat_of_nonneg (by unfold Span at span;omega),height]
  have rem : 0 < (x-int (2*(n:Int)-1)).units := by
    change 0 < (round (x.units-(int _).units) 1).units
    apply Int.lt_of_lt_of_le (by decide : 0 < (round 1 1).units)
    apply TurnTravel.ordered _ (by decide)
    rw [integral _ (by unfold Span at span;omega) (by unfold Span at span;omega)]
    exact Int.sub_pos_of_lt span.2.2.1
  let v := base r p n
  let digit := Phase.digits (int v/1000000+(x-int (2*(n:Int)-1)))
  have test : v+1000000-high n x+1 ≤ digit := of_decide_eq_true upper
  unfold OrbitSchedule.projected;dsimp only
  rw [cast,if_pos rem,show r-1+(2*(n:Int)-1) = r-2+2*(n:Int) by omega]
  change _ ≤ digit/1000000*1000000+max 1 (digit%1000000)
  dsimp only [v,base] at test;omega

theorem span (active : Enabled s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (full : s.body.turns.val = 63) :
    Span (d.val+1) (distance w s d) := by
  have range := full_span (w:=w) active aligned legal plain full
  refine ⟨by omega,by omega,?_⟩;rw [Int.ofNat_succ];exact range

theorem clearance (range : Span n x) (fit : x.units ≤ (i:Int)*scale) : 2*n ≤ i := by
  simp only [Span,scale,Nat.reducePow] at range fit;omega

-- The smaller phase dominates on the *same* eligible row. If the
-- phases differ, a one-cell price uncertainty is already covered.
-- At equality use the actual absolute-row test. Its endpoint includes
-- the integer nudge but its comparison with a row boundary is strict.
theorem dominate (range : Span n x) (fly : Flight w s.body b x)
    (smaller : p ≤ cell s.body)
    (exact : p = cell s.body → (s.body.pose.row-1+rows s.body b)*1000000+cell b =
      OrbitSchedule.projected s.body.pose.row p x) :
    let movement := loss s.body.pose.row p n x
    max 1 (p-movement) ≤ cell b ∧
      (rows s.body b < 2*(n:Int) → p < movement) := by
  obtain ⟨_,_,k,lo,hi,rem⟩ := fly
  dsimp only at rem
  obtain ⟨_,order,adjacent,lower,upper⟩ := prices range
  have limits := cell_range s.body
  have end' := cell_range b
  have rowsMax : rows s.body b ≤ 2*(n:Int) := by omega
  dsimp only [loss];split
  · rename_i tie
    by_cases same : p = cell s.body
    · have tested := win range tie.2
      rw [←exact same] at tested;omega
    · omega
  · omega

-- An odd target other than row one is ignored only on a ray with
-- fewer than four free rows. A full step of two beats already needs
-- four. With one beat the phase cannot carry the flight to row three.
theorem short_ray (range : Span n x) (fly : Flight w s.body b x) (room : i < 4)
    (fit : x.units ≤ (i:Int)*scale) (odd : rows s.body b%2 = 1) :
    n = 1 ∧ rows s.body b = 1 := by
  have space := clearance range fit
  have positive := range.1
  have one : n = 1 := by omega
  obtain ⟨_,_,k,lo,hi,rem⟩ := fly
  dsimp only at rem
  have span := range.2.2
  have := cell_range s.body
  simp only [sharp,scale,Nat.reducePow] at lo hi span;omega

-- The actual one-row port can sit on a longer ray. Its endpoint,
-- not the amount of free space beyond it, forces a one-beat cut.
theorem gate_duration (range : Span n x) (fly : Flight w s.body b x)
    (one : rows s.body b = 1) : n = 1 := by
  obtain ⟨_,_,k,lo,_,rem⟩ := fly
  have := cell_range s.body
  dsimp only at rem
  simp only [Span,sharp,scale,Nat.reducePow] at range lo;omega

theorem physical (active : Enabled s.gravity) (aligned : s.now.val%5 = 0)
    (legal : legalCut s d) (plain : s.soft = false) (full : s.body.turns.val = 63)
    (valid : p = cell s.body → TurnTravel.Active w s.body) (live : s.done = false)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (fly : Flight w s.body (gravity w s d).body (distance w s d))
    (smaller : p ≤ cell s.body) :
    let q := gravity w s d
    let paid := loss s.body.pose.row p (d.val+1) (distance w s d)
    max 1 (p-paid) ≤ cell q.body ∧ (rows s.body q.body < 2*↑(d.val+1:Nat) → p < paid) := by
  have range := span (w:=w) active aligned legal plain full
  have one : 1 ≤ distance w s d := by
    change (1:Scalar).units ≤ _
    rw [unit_one]
    have down := range.2.2.1
    simp only [scale,Nat.reducePow] at down ⊢;omega
  exact dominate range fly smaller (fun same => by
    rw [same];exact OrbitSchedule.exact_height (valid same) live legal one fits fly.1 kind)

end FirstLock.LeakageStep
