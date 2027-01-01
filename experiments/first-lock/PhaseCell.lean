import TurnRate

/- A cell is an interval with *binary* endpoints around a decimal
   millionth. Hence translating by an integer costs no part of the
   error allowance, even across zero or a change of binade. -/
namespace FirstLock.Phase
open Scalar Micro Dominance TurnTravel

-- Rust f64::round, nearest integer with halfway cases away from zero.
def nearest (x : Scalar) : Int :=
  let n := (2*x.units.natAbs+scale)/(2*scale)
  if x.units < 0 then -(n:Int) else (n:Int)

def nearHeight (x : Scalar) :=
  let raw := x * 1000000
  (raw-int (nearest raw)).units.natAbs < (frac 1 4).units.natAbs

private def center (m : Int) := m*68719476736/1000000

def Cell (x : Scalar) (m : Int) :=
  (center m - 17250)*fine ≤ x.units ∧ x.units ≤ (center m + 17250)*fine

def Close (x : Scalar) (m : Int) (percent : Nat) :=
  (100*m-percent)*scale ≤ 100000000*x.units ∧ 100000000*x.units ≤ (100*m+percent)*scale

variable {x y : Scalar} {m : Int}

theorem Cell.close (h : Cell x m) : Close x m 26 := by
  simp only [Cell,center,Close,fine,scale,Nat.reducePow] at h ⊢;omega

-- The test uses the actual rounded product and difference. Pull the
-- tolerance back through the subtraction (even if the operands differ
-- in sign). This lemma is shared with the constant-gravity gate.
theorem residual (z : Scalar) (bound : z.units.natAbs < 250000000*scale) :
    let m := nearest z
    let error := (z-int m).units.natAbs
    m*scale-error-quantum ≤ z.units ∧ z.units ≤ m*scale+error+quantum := by
  let k := nearest z
  have size : -250000001 ≤ k ∧ k ≤ 250000001 := by
    simp only [k,nearest,scale,Nat.reducePow] at bound ⊢;split <;> omega
  let n := z.units-k*scale
  have fit := round_interval n 1 (n/quantum) (n/quantum+1) (by decide)
  have eq : z-int k = round n 1 := by
    change round (z.units-(int k).units) 1 = _;rw [integral _ (by omega) (by omega)]
  dsimp only;rw [eq]
  change k*scale- _ - _ ≤ _ ∧ _ ≤ k*scale+ _ + _
  simp only [n,scale,quantum,Nat.reducePow] at bound fit ⊢;omega

private theorem scaledError (x : Scalar) (bound : x.units.natAbs ≤ 201*scale) :
    1000000*x.units-(quantum:Int) ≤ (x*1000000).units ∧
    (x*1000000).units ≤ 1000000*x.units+quantum := by
  let n := 1000000*x.units
  have fit := round_interval (n*scale) scale (n/quantum) (n/quantum+1) (by decide)
  have eq : x*1000000 = round (n*scale) scale := by
    change round (x.units*(1000000:Scalar).units) _ = _
    rw [million,← Int.mul_assoc,Int.mul_comm x.units]
  rw [eq];simp only [n,scale,quantum,Nat.reducePow] at bound fit ⊢;omega

theorem enter (x : Scalar) (bound : x.units.natAbs ≤ 200*scale) (h : nearHeight x) :
    Cell x (nearest (x*1000000)) := by
  have a := scaledError x (by omega)
  have b := residual (x*1000000) (by simp only [scale,quantum,Nat.reducePow] at a bound ⊢;omega)
  dsimp only [nearHeight] at h
  rw [show (frac 1 4).units.natAbs = 2^1072 by decide] at h
  simp only [Cell,center,fine,scale,quantum,Nat.reducePow] at a b h ⊢;omega

theorem Cell.translate (h : Cell x m) (i : Int) (lo : -300 ≤ i) (hi : i ≤ 300)
    (bound : x.units.natAbs ≤ 200*scale) : Cell (x+int i) (m+1000000*i) := by
  change Cell (round (x.units+(int i).units) 1) _
  rw [integral _ (by omega) (by omega)]
  have fit := round_lattice 1038 (by decide) (x.units+i*scale) 1
    (center (m+1000000*i)-17250) (center (m+1000000*i)+17250) (by decide)
  simp only [Cell,center,fine,scale,Nat.reducePow] at bound h fit ⊢;omega

private theorem recenter (m : Int) (lo : -201000000 < m) (hi : m < 200000000) :
    let z := int m / 1000000
    ∃ k, Cell (if z.isInt then z+frac 1 1000000 else z) k := by
  let z := int m / 1000000
  have good : Cell z m := by
    have fit := accurate (m*(scale:Int)*scale) (1000000*scale) (by decide)
      (by simp only [scale,Nat.reducePow];omega)
    change Cell (round ((int m).units*scale) (1000000:Scalar).units.natAbs) m
    rw [integral _ (by omega) (by omega),million,
      show ((1000000:Int)*scale).natAbs = 1000000*scale by decide]
    simp only [Cell,center,fine,scale,Nat.reducePow] at fit ⊢;omega
  change ∃ k, Cell (if z.isInt then z+frac 1 1000000 else z) k
  split
  · rename_i whole
    change (z.units%(scale:Int) == (0:Int)) = true at whole
    have exactRow : z.units = z.floor * scale ∧ -201 ≤ z.floor ∧ z.floor ≤ 200 := by
      rw [show z.floor = z.units/(scale:Int) from rfl]
      simp only [Cell,center,beq_iff_eq,fine,scale,Nat.reducePow] at whole good ⊢;omega
    have nudge : Cell (frac 1 1000000) 1 := by unfold Cell center;decide
    have hit := nudge.translate z.floor (by omega) (by omega) (by decide)
    have eq : z+frac 1 1000000 = frac 1 1000000 + int z.floor := by
      change round (z.units+_) 1 = round (_+(int z.floor).units) 1
      rw [exactRow.1,integral _ (by omega) (by omega),Int.add_comm]
    exact ⟨_,eq.symm ▸ hit⟩
  · exact ⟨m,good⟩

theorem window_bound {r : Int} (w : Window x r) (range : -199 ≤ r ∧ r < 200) :
    x.units.natAbs ≤ 200*scale := by
  simp only [Window,scale,Nat.reducePow] at w ⊢;omega

theorem advance {r : Int} (h : Window x r) (range : -199 ≤ r ∧ r < 199)
    (p : 0 < y) (u : y ≤ 1) : ∃ k, Cell (advanceY x y) k := by
  change (0:Scalar).units < y.units at p
  change y.units ≤ (1:Scalar).units at u
  rw [unit_zero] at p;rw [unit_one] at u
  obtain ⟨lo,hi⟩ := range
  have band := round_interval (x.units+y.units) 1 (-201*1048576+1) (200*1048576-1) (by decide)
  have sum : (-201:Int)*scale+quantum ≤ (x+y).units ∧ (x+y).units ≤ 200*scale-quantum := by
    change _ ≤ (round (x.units+y.units) 1).units ∧ (round (x.units+y.units) 1).units ≤ _
    simp only [Window,scale,quantum,Nat.reducePow] at h band u ⊢;omega
  have digits := scaled (x+y) (-200) 200 (by decide) (by decide)
    (by rw [show (-200:Int)-1 = -201 by decide];exact sum.1) sum.2
  exact recenter _ digits.1 digits.2

def digits (x : Scalar) := (x*1000000+frac 1 2).floor

theorem coalesce {n : Int} (h : Cell x m) (bound : x.units.natAbs ≤ 200*scale)
    (step : Close y n 15) (size : y.units.natAbs ≤ scale) : digits (x+y) = m+n := by
  have sum := accurate (x.units+y.units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at bound size ⊢;omega)
  change _ ≤ (x+y).units*1 ∧ (x+y).units*1 ≤ _ at sum
  have product : (x+y).units.natAbs ≤ 201*scale := by
    have fit := round_lattice 1038 (by decide) (x.units+y.units) 1 (-201*68719476736)
      (201*68719476736) (by decide)
    change (round (x.units+y.units) 1).units.natAbs ≤ _
    simp only [scale,fine,Nat.reducePow] at bound size fit ⊢;omega
  have mul := scaledError (x+y) product
  let z := (x+y)*1000000
  let r := z.units+(frac 1 2).units
  have fit := round_interval r 1 ((m+n)*1048576) ((m+n+1)*1048576-1) (by decide)
  change (round r 1).units/(scale:Int) = m+n
  have near := h.close
  simp only [r,z,show (frac 1 2).units = (↑(2^1073:Nat):Int) by decide,Close,
    scale,quantum,fine,Nat.reducePow] at product step sum mul fit near ⊢;omega

-- Comparing keys after clearing the low 24 bits is equivalent to
-- comparing the upper 40. The bound below even allows |y| up to 200:
-- a bucket is at most 2^-21 wide there, and 2*0.26+0.477 < 1.
def bucket (x : Scalar) := x.bits.val >>> 24

def masked (x : Scalar) := x.bits.val &&& (((2^64-1) <<< 24) % 2^64)

theorem mask_eq : masked x = masked y ↔ bucket x = bucket y := by
  have shift (z : Scalar) : masked z = bucket z <<< 24 := by
    apply Nat.eq_of_testBit_eq;intro i
    rw [masked,show ((2^64-1) <<< 24) % 2^64 = (2^40-1) <<< 24 by decide,
      Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      bucket,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    by_cases high : 24 ≤ i
    · rw [Nat.add_sub_of_le high]
      by_cases small : i < 64
      · simp [high,show i-24 < 40 by omega]
      · have outside := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z.bits.isLt
          (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))
        simp [outside]
    · simp [show ¬i ≥ 24 from high]
  rw [shift,shift,Nat.shiftLeft_eq,Nat.shiftLeft_eq];omega

private theorem nearby (eq : bucket x = bucket y) (size : x.units.natAbs ≤ 200*scale) :
    x.units ≤ y.units+↑(2^1053:Nat) ∧ y.units ≤ x.units+↑(2^1053:Nat) := by
  have signEq : x.bits.val < sign ↔ y.bits.val < sign := by
    simp only [bucket,Nat.shiftRight_eq_div_pow,sign,Nat.reducePow] at eq ⊢;omega
  have expEq : y.bits.val % sign / hidden = x.bits.val % sign / hidden := by
    simp only [bucket,Nat.shiftRight_eq_div_pow,sign,hidden,Nat.reducePow] at eq ⊢;omega
  have close : x.bits.val%hidden ≤ y.bits.val%hidden+2^24 ∧
      y.bits.val%hidden ≤ x.bits.val%hidden+2^24 := by
    simp only [bucket,Nat.shiftRight_eq_div_pow,hidden,Nat.reducePow] at eq ⊢;omega
  have cast (n : Nat) : Int.ofNat n = (n:Int) := rfl
  simp only [units,cast,expEq,Nat.shiftLeft_eq,← signEq] at size ⊢
  generalize x.bits.val%sign/hidden = e at size ⊢
  by_cases zero : e == 0
  · simp only [zero,if_true,Nat.reducePow] at close ⊢;split <;> omega
  simp only [zero,if_false] at size ⊢
  have bound : e ≤ 1030 := by
    apply Nat.le_of_not_gt;intro above
    have huge := Nat.mul_le_mul (Nat.le_add_right hidden (x.bits.val%hidden))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1030 ≤ e-1))
    split at size <;> simp only [scale,hidden,Nat.reducePow] at huge size <;> omega
  let mul := 2^(e-1)
  have small : 2^24*mul ≤ 2^1053 := by
    dsimp only [mul];rw [← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := Nat.mul_le_mul_right mul (Nat.add_le_add_left close.1 hidden)
  have b := Nat.mul_le_mul_right mul (Nat.add_le_add_left close.2 hidden)
  rw [← Nat.add_assoc,Nat.add_mul (hidden+y.bits.val%hidden)] at a
  rw [← Nat.add_assoc,Nat.add_mul (hidden+x.bits.val%hidden)] at b
  dsimp only [mul] at a b small
  split <;> omega

theorem unique {n : Int} (a : Cell x m) (b : Cell y n) (bound : x.units.natAbs ≤ 200*scale)
    (eq : bucket x = bucket y) : m = n := by
  have gap := nearby eq bound
  have left := a.close
  have right := b.close
  simp only [Close,scale,Nat.reducePow] at left right gap;omega

end FirstLock.Phase
