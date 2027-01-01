import Spatial
import Drift

/- An exact integer index for normalized heights. The actual binary64
   value lies between the two adjacent multiples of 2^-36 around that
   millionth. Integer kicks cannot widen this interval. -/
namespace FirstLock.Micro
open Scalar

def fine : Nat := 2^1038

-- Imported heights can be off the millionth grid. Reserve just under
-- half a microcell on the same binary lattice, leaving a smaller rounding
-- margin for travel. More distant inputs still use the exact prefix.
def pad (wide : Bool) : Int := if wide then 34000 else 0
def margin (wide : Bool) : Int := if wide then 50 else 4999

def Near (y : Scalar) (m : Int) (wide : Bool := false) :=
  (m*68719476736/1000000-pad wide)*fine ≤ y.units ∧
    y.units ≤ (pad wide-(-m*68719476736/1000000))*fine

instance (y : Scalar) (m : Int) (wide : Bool) : Decidable (Near y m wide) := by unfold Near;infer_instance

variable {wide : Bool}

theorem Near.widen {y : Scalar} {m : Int} {v : Bool} (h : Near y m v)
    (ok : v → wide) : Near y m wide := by
  cases v <;> cases wide <;> simp [Near,pad,fine] at * <;> omega

theorem Near.tight {y : Scalar} {m : Int} (h : Near y m wide) :
    m*scale-1000000*(pad wide+1)*fine ≤ 1000000*y.units ∧
    1000000*y.units ≤ m*scale+1000000*(pad wide+1)*fine := by
  simp only [Near,fine,scale,Nat.reducePow] at *;omega

theorem Near.translate {y : Scalar} {m : Int} (h : Near y m wide)
    (l : -300000000 ≤ m) (u : m ≤ 300000000) (k : Int) (a : -300 ≤ k) (b : k ≤ 300) :
    Near (y + int k) (m + k*1000000) wide := by
  change Near (round (y.units+(int k).units) 1) _ wide
  rw [integral _ (by omega) (by omega)]
  have t := h.tight
  have lshift : (m+k*1000000)*68719476736/1000000 =
      m*68719476736/1000000+k*68719476736 := by omega
  have hshift : -(m+k*1000000)*68719476736/1000000 =
      -m*68719476736/1000000-k*68719476736 := by omega
  unfold Near at *
  apply round_lattice 1038 (by decide) _ _ _ _ (by decide) <;>
    cases wide <;> simp only [pad,ite_true,ite_false,Bool.false_eq_true,fine,scale,Nat.reducePow] at * <;> omega

private theorem quotient (m : Int) (l : -300000000 ≤ m) (u : m ≤ 300000000) :
    Near (int m / 1000000) m := by
  change Near (round ((int m).units*scale) (1000000:Scalar).units.natAbs) m
  rw [integral _ (by omega) (by omega),million,
    show (1000000*(scale:Int)).natAbs = 1000000*scale by decide]
  unfold Near
  apply round_lattice 1038 (by decide) _ _ _ _ (by decide) <;>
    simp [pad,fine,scale] at * <;> omega

-- The duration calculation may end close to a half-millionth. Check the
-- margin on the exact bits before using the integer transition.
def Step (d : Scalar) (a b : Int) (limit : Int := 1000000) (wide : Bool := false) :=
  0 ≤ a ∧ b ≤ limit ∧ -margin wide*scale ≤ (1000000*d.units-a*scale)*10000 ∧
  (1000000*d.units-b*scale)*10000 ≤ margin wide*scale

instance (d : Scalar) (a b limit : Int) (wide : Bool) : Decidable (Step d a b limit wide) := by
  unfold Step;infer_instance

private theorem summed (n : Int) (lo : -500*(scale:Int) ≤ n) (hi : n ≤ 500*(scale:Int)) :
    n-fine ≤ (round n 1).units ∧ (round n 1).units ≤ n+fine := by
  let a := n / (fine:Int)
  have q := round_lattice 1038 (by decide) n 1 a (a+1) (by decide)
  have p := q (by simp only [scale,Nat.reducePow] at *;omega)
    (by simp only [a,fine,Nat.reducePow];omega) (by simp only [a,fine,Nat.reducePow];omega)
  simp only [a,fine,Nat.reducePow] at p ⊢;omega

theorem Near.quantize {y d : Scalar} {m a b : Int} (h : Near y m wide)
    (l : -250000000 ≤ m) (u : m ≤ 250000000) (ok : Step d a b 41000000 wide) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ ((y+d)*1000000 + frac 1 2).floor = m+k := by
  have z := h.tight
  have reserve : margin wide ≤ 4999 ∧ pad wide ≤ 34000 := by cases wide <;> decide
  have raw := summed (y.units+d.units)
    (by simp only [Step,fine,scale,Nat.reducePow] at *;omega)
    (by simp only [Step,fine,scale,Nat.reducePow] at *;omega)
  change y.units+d.units-fine ≤ (y+d).units ∧ (y+d).units ≤ y.units+d.units+fine at raw
  have mul := precision ((y+d).units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [Step,scale,fine,Nat.reducePow] at *;omega)
  change _ ≤ ((y+d)*1000000).units * _ ∧ ((y+d)*1000000).units * _ ≤ _ at mul
  rw [million] at mul
  have half : (frac 1 2).units = (↑(2^1073:Nat):Int) := by decide
  have plus := precision (((y+d)*1000000).units + (frac 1 2).units) 1 (by decide)
    (by simp only [Step,quantum,scale,fine,Nat.reducePow] at *;omega)
  change _ ≤ ((y+d)*1000000 + frac 1 2).units * _ ∧
    ((y+d)*1000000 + frac 1 2).units * _ ≤ _ at plus
  refine ⟨((y+d)*1000000 + frac 1 2).units / (scale:Int) - m, ?_⟩
  change _ ∧ _ ∧ ((y+d)*1000000 + frac 1 2).units / (scale:Int) = _
  cases wide <;> simp [Step,margin,pad,quantum,scale,fine] at * <;> omega

theorem Near.inside {y : Scalar} {r i : Int} (h : Near y ((r-1)*1000000+i))
    (l : 1 ≤ i) (u : i < 1000000) : Inside y r := by
  have t := h.tight
  constructor <;> simp [pad,scale,quantum,fine] at t ⊢ <;> omega

theorem Near.unscale (r i : Int) (l : -200 ≤ r) (u : r ≤ 201)
    (lo : 0 ≤ i) (hi : i < 1000000) :
    let q := int ((r-1)*1000000+i) / 1000000
    Near (if q.isInt then q+frac 1 1000000 else q) ((r-1)*1000000+max 1 i) := by
  let q := int ((r-1)*1000000+i) / 1000000
  have fit : Near q ((r-1)*1000000+i) := quotient _ (by omega) (by omega)
  by_cases he : i = 0
  · have whole : q.units = (r-1)*scale := by
      have e : ∀ x : Int, x*1000000*68719476736/1000000 = x*68719476736 := by intro x; omega
      rw [he,Int.add_zero] at fit
      simp only [Near,pad,if_false,Bool.false_eq_true,← Int.neg_mul,e] at fit
      simp only [scale,fine,Nat.reducePow] at fit ⊢
      omega
    have yes : q.isInt = true := by
      change (q.units % (scale:Int) == 0) = true
      rw [whole];simp
    have bump : Near (frac 1 1000000) 1 := by decide
    have shift := bump.translate (by decide) (by decide) (r-1) (by omega) (by omega)
    have eq : q + frac 1 1000000 = frac 1 1000000 + int (r-1) := by
      change round (q.units+_) 1 = round (_+(int (r-1)).units) 1
      rw [whole,integral _ (by omega) (by omega),Int.add_comm]
    change Near (if q.isInt then q+frac 1 1000000 else q) _
    rw [yes,if_pos rfl,eq,show max 1 i = 1 by omega, Int.add_comm]
    exact shift
  · have clear := (fit.inside (by omega) hi).cell.2.2
    change Near (if q.isInt then q+frac 1 1000000 else q) _
    rw [clear,if_neg (by decide),show max 1 i = i by omega]; exact fit

-- The first whole step normalizes even a height imported between
-- millionths. The range covers the whole active field and spawn lifts.
private theorem normalized (y : Scalar) (low : -64*(scale:Int) ≤ y.units)
    (high : y.units ≤ 64*(scale:Int)) :
    ∃ r i : Int, -80 ≤ r ∧ r ≤ 80 ∧ 1 ≤ i ∧ i < 1000000 ∧
      Near (advanceY y 1) ((r-1)*1000000+i) := by
  have z := summed (y.units+(1:Scalar).units) (by rw [unit_one];omega) (by rw [unit_one];omega)
  change _ ≤ (y+1).units ∧ (y+1).units ≤ _ at z
  rw [unit_one] at z
  have span := scaled (y+1) (-70) 70 (by decide) (by decide)
    (by simp only [scale,fine,quantum,Nat.reducePow] at *;omega)
    (by simp only [scale,fine,quantum,Nat.reducePow] at *;omega)
  dsimp only [advanceY]
  generalize ((y+1)*1000000 + frac 1 2).floor = m at span ⊢
  let r := m/1000000+1
  let i := m%1000000
  have l : -80 ≤ r ∧ r ≤ 80 := by dsimp only [r];omega
  have k : 0 ≤ i ∧ i < 1000000 := by dsimp only [i];omega
  refine ⟨r,max 1 i,l.1,l.2,by omega,by omega,?_⟩
  have step := Near.unscale r i (by omega) (by omega) k.1 k.2
  rw [show (r-1)*1000000+i = m by dsimp only [r,i];omega] at step
  exact step

private theorem whole {y : Scalar} {r i : Int} (h : Near y ((r-1)*1000000+i))
    (l : -100 ≤ r) (u : r ≤ 150) (lo : 1 ≤ i) (hi : i < 1000000)
    (k : Int) (a : 0 ≤ k) (b : k ≤ 41) :
    advanceY y (int k) = int ((r+k-1)*1000000+i) / 1000000 := by
  have jump : Step (int k) (k*1000000) (k*1000000) 41000000 := by
    unfold Step
    rw [integral _ (by omega) (by omega)]
    simp [margin,scale];omega
  obtain ⟨d,left,right,eq⟩ := h.quantize (by omega) (by omega) jump
  have fit := quotient ((r+k-1)*1000000+i) (by omega) (by omega)
  have clear := (fit.inside lo hi).cell.2.2
  dsimp only [advanceY]
  rw [eq,show (r-1)*1000000+i+d = (r+k-1)*1000000+i by omega,clear,if_neg (by decide)]

def stepRows : Nat → Scalar → Scalar
  | 0, y => y
  | n+1, y => advanceY (stepRows n y) 1

-- The unrounded input and the last fractional step stay separate.
-- All intermediate whole steps give exactly the same binary64 result
-- as adding their distance once (the shortcut used by free_fall_y).
theorem batch_rows (y : Scalar) (low : -64*(scale:Int) ≤ y.units)
    (high : y.units ≤ 64*(scale:Int)) (n : Nat) (hn : n ≤ 40) :
    stepRows (n+1) (advanceY y 1) = advanceY (advanceY y 1) (int (n+1:Int)) := by
  obtain ⟨r,i,l,u,lo,hi,start⟩ := normalized y low high
  have prefixGrid (j : Nat) (bound : j ≤ 40) :
      Near (stepRows j (advanceY y 1)) ((r+j-1)*1000000+i) := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have z := whole (ih (by omega)) (by omega) (by omega) lo hi 1 (by decide) (by decide)
      rw [show int 1 = (1:Scalar) from rfl] at z
      rw [stepRows,z]
      rw [show r+(j:Int)+1 = r+(↑(j+1:Nat):Int) by omega]
      exact quotient _ (by omega) (by omega)
  have last := whole (prefixGrid n hn) (by omega) (by omega) lo hi 1 (by decide) (by decide)
  have bulk := whole start (by omega) (by omega) lo hi (n+1) (by omega) (by omega)
  rw [bulk,stepRows]
  rw [show r+(n:Int)+1 = r+(n+1:Int) by omega] at last
  exact last

-- Low-gravity branch of Start::air_entry. Each beat grants the soft
-- minimum and full boost; landing exactly on an integer adds one microcell.
def airBound (phase step : Nat) : Nat → Nat
  | 0 => phase
  | n+1 =>
    let y := airBound phase step n + step
    if y % 1000000 = 0 then y+1 else y

-- Off the .05 lattice the integer nudge never fires. The quotient gives
-- the first strict crossing, including the budget left at that cut.
theorem air_jump (phase sdf rows : Nat) (off : phase % 50000 ≠ 0)
    (gap : phase < rows*1000000) :
    let step := (33+sdf)*50000
    let arrive := (rows*1000000-phase)/step + 1
    (∀ n, airBound phase step n ≤ rows*1000000 ↔ n < arrive) ∧
      airBound phase step arrive = phase + arrive*step := by
  let step := (33+sdf)*50000
  have linear (n : Nat) : airBound phase step n = phase+n*step := by
    induction n with
    | zero => simp [airBound]
    | succ n ih =>
      have never : (phase+(n+1)*step)%1000000 ≠ 0 := by
        intro eq
        have d := Nat.dvd_trans (by decide : 50000 ∣ 1000000) (Nat.dvd_of_mod_eq_zero eq)
        have h := Nat.mod_eq_zero_of_dvd d
        rw [show (n+1)*step = ((n+1)*(33+sdf))*50000 from (Nat.mul_assoc ..).symm,
          Nat.add_mul_mod_self_right] at h
        exact off h
      rw [airBound,ih,Nat.add_assoc,← Nat.succ_mul,if_neg never]
  refine ⟨?_,linear _⟩
  intro n
  have pos : 0 < step := by dsimp only [step];omega
  rw [linear,Nat.lt_succ_iff,Nat.le_div_iff_mul_le pos]
  omega

structure Phase (b : Body) (i : Int) (wide : Bool) : Prop where
  lo : 1 ≤ i
  hi : i < 1000000
  inside : Interior b
  exact : Near b.y ((b.pose.row-1)*1000000+i) wide

instance (b : Body) (i : Int) (wide : Bool) : Decidable (Phase b i wide) :=
  decidable_of_iff (1 ≤ i ∧ i < 1000000 ∧ Interior b ∧ Near b.y ((b.pose.row-1)*1000000+i) wide)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.lo,h.hi,h.inside,h.exact⟩⟩

def next (i k : Int) := if i+k < 1000000 then i+k else max 1 (i+k-1000000)

theorem Phase.step {b : Body} {i k : Int} {d : Scalar} (h : Phase b i wide)
    (a : 0 ≤ k) (u : k ≤ 1000000)
    (eq : ((b.y+d)*1000000 + frac 1 2).floor = (b.pose.row-1)*1000000+i+k) :
    let r := if i+k < 1000000 then b.pose.row else b.pose.row+1
    Near (advanceY b.y d) ((r-1)*1000000+next i k) := by
  obtain ⟨l,bound⟩ := row_range b.pose
  obtain ⟨lo,hi,_⟩ := h
  dsimp only [advanceY]
  rw [eq]
  unfold next
  by_cases small : i+k < 1000000
  · simp only [small, if_true]
    have z := Near.unscale b.pose.row (i+k) (by omega) (by omega) (by omega) small
    rw [show max 1 (i+k) = i+k by omega] at z
    rw [Int.add_assoc]
    exact z
  · simp only [small, if_false]
    rw [show (b.pose.row-1)*1000000+i+k = (b.pose.row+1-1)*1000000+(i+k-1000000) by omega]
    exact Near.unscale (b.pose.row+1) (i+k-1000000) (by omega) (by omega) (by omega) (by omega)

theorem Phase.fall {b c : Body} {i a z : Int} {d : Scalar} (h : Phase b i wide)
    (w : World) (height : -3 ≤ signed b.pose.y) (l : 0 < d) (u : d ≤ 1)
    (dist : Step d a z 1000000 wide) (fall : fallStep w b d = some c) :
    ∃ k, a ≤ k ∧ k ≤ z ∧ c.pose = (if i+k < 1000000 then b.pose else b.pose.move 0 (-1)) ∧
      Phase c (next i k) false ∧ c.spin = b.spin := by
  obtain ⟨hc,sp,whereTo⟩ := interior_fall w b c h.inside height d l u fall
  have y := fall_height w b c d h.inside fall
  obtain ⟨hl,hu⟩ := row_range b.pose
  have j := h.lo
  have j' := h.hi
  have bound : Step d a z 41000000 wide := ⟨dist.1,by have := dist.2.1;omega,dist.2.2⟩
  obtain ⟨k,x,x',eq⟩ := h.exact.quantize (by omega) (by omega) bound
  refine ⟨k,x,x',?_⟩
  have pos := Int.le_trans dist.1 x
  have lim := Int.le_trans x' dist.2.1
  have moved := h.step pos lim eq
  rw [← y] at moved
  have lo : 1 ≤ next i k := by have := h.lo;unfold next;split <;> omega
  have hi : next i k < 1000000 := by have := h.hi;unfold next;split <;> omega
  have row := hc.cell.2.1.symm.trans (moved.inside lo hi).cell.2.1
  refine ⟨?_,⟨lo,hi,hc,by rw [row];exact moved⟩,sp⟩
  have below := (row_below b.pose height).1
  rcases whereTo with same|⟨_,lower,_⟩
  · rw [same] at row ⊢
    split at row <;> rename_i eq
    · rw [if_pos eq]
    · omega
  · rw [lower,below] at row
    split at row <;> rename_i eq
    · omega
    · rw [if_neg eq,lower]

-- phase_floor includes one cell for each possible integer nudge.
-- Compare the final unnudged interval [lo, hi) in .05 bands. Boost
-- and whole-row translations contribute only multiples of a band.
theorem Phase.residue_floor {b c : Body} {i a z : Int} {d : Scalar} (h : Phase b i wide)
    (w : World) (height : -3 ≤ signed b.pose.y) (l : 0 < d) (u : d ≤ 1)
    (dist : Step d a z 1000000 wide) (fall : fallStep w b d = some c)
    (lo hi shift : Int) (lower : lo+shift*50000 ≤ i+a) (upper : i+z < hi+shift*50000)
    (band : lo/50000 = (hi-1)/50000) :
    ∃ j, Phase c j false ∧ lo%50000 ≤ j := by
  obtain ⟨k,small,large,_,phase,_⟩ := h.fall w height l u dist fall
  refine ⟨_,phase,?_⟩
  have pos := phase.lo
  unfold next at pos ⊢
  split at pos <;> split <;> omega

-- Whole probes preserve the microcell. At the final fractional
-- probe, subtract the actual crossing for a per-pose lower bound
-- and the compulsory crossing for a bound shared across poses.
theorem Phase.carry_bounds {b c : Body} {i a z : Int} {d : Scalar} (h : Phase b i wide)
    (w : World) (height : -3 ≤ signed b.pose.y) (l : 0 < d) (u : d ≤ 1)
    (dist : Step d a z 1000000 wide) (fall : fallStep w b d = some c)
    (lo hi : Int) (lower : lo ≤ i) (upper : i ≤ hi) :
    let paid := (lo+a)/1000000
    let rows := c.pose.row-b.pose.row
    ∃ j, Phase c j false ∧ paid ≤ rows ∧ rows ≤ (hi+z)/1000000 ∧
      max 1 (lo+a-rows*1000000) ≤ j ∧ j ≤ min 1000000 (hi+max 0 (z-paid*1000000)) := by
  obtain ⟨k,small,large,whereTo,phase,_⟩ := h.fall w height l u dist fall
  dsimp only
  refine ⟨_,phase,?_⟩
  have := h.lo
  have := h.hi
  have := dist.1
  have := dist.2.1
  rw [whereTo]
  unfold next
  split
  · omega
  · rw [(row_below b.pose height).1]
    omega

-- A whole probe leaves at least one millionth. Even the smallest
-- such phase crosses the next row on a 999999-millionth remainder.
theorem Phase.last_cell {b c : Body} {i a z : Int} {d : Scalar} (h : Phase b i false)
    (w : World) (height : -3 ≤ signed b.pose.y) (l : 0 < d) (u : d ≤ 1)
    (dist : Step d a z) (reach : 999999 ≤ a) (fall : fallStep w b d = some c) :
    c.pose = b.pose.move 0 (-1) := by
  obtain ⟨k,lo,_,pose,_⟩ := h.fall w height l u dist fall
  have := h.lo
  rwa [if_neg (by omega)] at pose

-- Each boost admits a closed interval of rounding outcomes. Before
-- the first wrap the lowest endpoint wins. At a wrap the residue
-- wins unless an interval covers the integer itself.
def shaftPhase (p g lo hi spread : Nat) :=
  let first := (p+g+lo*50000)%1000000
  max 1 (if first+(hi-lo)*50000+spread < 1000000 then first
    else if first%50000+spread < 50000 then first%50000 else 0)

theorem shaft_minimum (p g lo hi spread : Nat) (order : lo ≤ hi) :
    let arrive := fun k d => max 1 ((p+g+k*50000+d)%1000000)
    (∃ k d, lo ≤ k ∧ k ≤ hi ∧ d ≤ spread ∧ arrive k d = shaftPhase p g lo hi spread) ∧
    ∀ k d, lo ≤ k → k ≤ hi → d ≤ spread → shaftPhase p g lo hi spread ≤ arrive k d := by
  let first := (p+g+lo*50000)%1000000
  dsimp only [shaftPhase]
  split
  · refine ⟨⟨lo,0,Nat.le_refl _,order,Nat.zero_le _,rfl⟩,?_⟩
    intro k d _ _ _
    omega
  split
  · constructor
    · refine ⟨lo+(20-first/50000),0,?_,?_,Nat.zero_le _,?_⟩ <;> dsimp only [first] <;> omega
    · intro k d _ _ _
      omega
  · let n := min (hi-lo) (19-first/50000)
    refine ⟨⟨lo+n,1000000-(first+n*50000),?_,?_,?_,?_⟩,?_⟩
    all_goals dsimp only [n,first]; omega

theorem Phase.turn {b : Body} {i : Int} (h : Phase b i wide) (w : World) (r : Rotation)
    (q : Pose) (n : Nat) (ok : FirstLock.turn w.board b.pose r = some (q,n)) :
    Phase (b.turn w q n) (if n > 1 && b.total.val ≤ 30 then 100000 else i) wide := by
  let dy := signed b.pose.y - signed q.y
  let raw := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  let j : Int := if n > 1 && b.total.val ≤ 30 then 100000 else i
  have h0 := h.lo
  have h1 := h.hi
  obtain ⟨l,u⟩ := row_range b.pose
  have lo : 1 ≤ j := by dsimp only [j];split <;> omega
  have hi : j < 1000000 := by dsimp only [j];split <;> omega
  have before : Near raw ((b.pose.row-1)*1000000+j) wide := by
    dsimp only [raw,j];split
    · have a : Near (frac 1 10) 100000 := by decide
      have z := a.translate (by decide) (by decide) (b.pose.row-1) (by omega) (by omega)
      rw [h.inside.cell.1,Int.add_comm]
      have eq : int (b.pose.row-1)+frac 1 10 = frac 1 10+int (b.pose.row-1) := by
        change round (_+_) 1 = round (_+_) 1;rw [Int.add_comm]
      rw [eq]
      exact z.widen (by simp)
    · exact h.exact
  have row : (q.row-1)*1000000+j = (b.pose.row-1)*1000000+j+dy*1000000 := by
    simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok];omega
  have span : -300 ≤ dy ∧ dy ≤ 300 := by
    have coordVal (x : Coord) : signed x = (x.val:Int)-128 := rfl
    simp only [dy,coordVal];omega
  have after := before.translate (by omega) (by omega) dy span.1 span.2
  refine ⟨lo,hi,(interior_turn w b h.inside r q n ok).1,?_⟩
  simp only [Body.turn,(after_delay _).1,(after_delay _).2.2,h.inside.cell.2.2,
    Bool.and_false,Bool.false_eq_true,if_false]
  change Near (raw+int dy) ((q.row-1)*1000000+j) wide
  rwa [row]

theorem spawn (p : Pose) : Near (int p.row - frac 4 100) ((p.row-1)*1000000+960000) := by
  obtain ⟨l,u⟩ := row_range p
  change Near (round ((int p.row).units - (frac 4 100).units) 1) _
  rw [integral _ (by omega) (by omega)]
  have c : -(40000: Int)*68719476736/1000000*fine ≤ -(frac 4 100).units ∧
      -(frac 4 100).units ≤ -(40000*68719476736/1000000)*fine := by decide
  have ls : ((p.row-1)*1000000+960000)*68719476736/1000000 =
      p.row*68719476736+(-40000*68719476736/1000000) := by omega
  have us : -((p.row-1)*1000000+960000)*68719476736/1000000 =
      -p.row*68719476736+(40000*68719476736/1000000) := by omega
  unfold Near
  apply round_lattice 1038 (by decide) _ _ _ _ (by decide) <;>
    simp [pad,fine,scale] at * <;> omega

end FirstLock.Micro
