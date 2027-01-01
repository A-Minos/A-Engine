import Height

-- Bounds for a whole gravity segment. Each operation is rounded to
-- binary64 before the next one, just as in the executable model.
namespace FirstLock.Scalar

theorem precision (n : Int) (d : Nat) (hd : 0 < d) (bound : n.natAbs < 2^1106*d) :
    n - (quantum:Int)*d ≤ (round n d).units*d ∧
    (round n d).units*d ≤ n + (quantum:Int)*d := by
  let a := n / ((quantum:Int)*d)
  have dp : (0:Int) < (quantum:Int)*d := Int.mul_pos (by decide) (by omega)
  have l : a*((quantum:Int)*d) ≤ n := (Int.le_ediv_iff_mul_le dp).mp (Int.le_refl _)
  have u : n < (a+1)*((quantum:Int)*d) := (Int.ediv_lt_iff_lt_mul dp).mp (by dsimp only [a];omega)
  rw [← Int.mul_assoc] at l u
  have fit := round_interval n d a (a+1) hd bound l (Int.le_of_lt u)
  have d0 : (0:Int) ≤ d := by omega
  have low := Int.mul_le_mul_of_nonneg_right fit.1 d0
  have high := Int.mul_le_mul_of_nonneg_right fit.2 d0
  rw [Int.add_mul,Int.one_mul,Int.add_mul] at u high
  omega

private theorem added (x y : Scalar) (l : -305*(scale:Int) ≤ x.units + y.units)
    (u : x.units + y.units ≤ 305*(scale:Int)) :
    x.units + y.units - quantum ≤ (x+y).units ∧ (x+y).units ≤ x.units + y.units + quantum := by
  have h := precision (x.units+y.units) 1 (by decide) (by simp only [scale,Nat.reducePow] at *;omega)
  simp only [show ((1:Nat):Int) = 1 from rfl,Int.mul_one] at h
  exact h

private theorem quantized (x : Scalar) (lo : -210*(scale:Int) ≤ x.units)
    (hi : x.units ≤ 210*(scale:Int)) :
    let m := (x*1000000 + frac 1 2).floor
    (-300000000 ≤ m ∧ m ≤ 300000000) ∧ m*scale ≤ 1000000*x.units + 1000000*quantum := by
  have hx : 1000000*x.units-quantum ≤ (x*1000000).units ∧
      (x*1000000).units ≤ 1000000*x.units+quantum := by
    change 1000000*x.units-quantum ≤ (round (x.units*(1000000:Scalar).units) scale).units ∧
      (round (x.units*(1000000:Scalar).units) scale).units ≤ 1000000*x.units+quantum
    rw [million]
    have t := precision (x.units*(1000000*(scale:Int))) scale (by decide)
      (by simp only [scale,Nat.reducePow] at *;omega)
    simp only [quantum,scale,Nat.reducePow] at *;omega
  have h2 : (frac 1 2).units = (↑(2^1073:Nat):Int) := by decide
  have h := precision ((x*1000000).units+(frac 1 2).units) 1 (by decide)
    (by simp only [quantum,scale,Nat.reducePow] at *;omega)
  let y := x*1000000 + frac 1 2
  change _ ≤ y.units*↑(1:Nat) ∧ y.units*↑(1:Nat) ≤ _ at h
  change (-300000000 ≤ y.units/(scale:Int) ∧ y.units/(scale:Int) ≤ 300000000) ∧
    y.units/(scale:Int)*scale ≤ 1000000*x.units + ↑(1000000*quantum:Nat)
  simp only [quantum,scale,Nat.reducePow] at *;omega

private theorem unscaled (m : Int) (l : -300000000 ≤ m) (u : m ≤ 300000000) :
    let q := int m / 1000000;
    -302*(scale:Int) ≤ q.units ∧ q.units ≤ 302*(scale:Int) ∧
      1000000*q.units ≤ m*scale + 1000000*quantum := by
  let y := round (m*(scale:Int)*scale) (1000000*scale)
  have eq : int m / 1000000 = y := by
    change round ((int m).units*scale) (1000000:Scalar).units.natAbs = y
    rw [integral m (by omega) (by omega),million];rfl
  rw [eq]
  have h := precision (m*(scale:Int)*scale) (1000000*scale) (by decide)
    (by simp only [scale,Nat.reducePow] at *;omega)
  dsimp only [y];simp only [scale,quantum,Nat.reducePow] at *;omega

theorem Inside.error {y : Scalar} {r : Int} (h : Inside y r) (hr : -199 ≤ r) (hs : r < 200)
    (d : Scalar) (l : 0 < d) (u : d ≤ 1) :
    (advanceY y d).units ≤ y.units+d.units+6*quantum := by
  obtain ⟨a,b⟩ := h
  change (0:Scalar).units < d.units at l
  change d.units ≤ (1:Scalar).units at u
  rw [unit_one] at u
  rw [unit_zero] at l
  have span : -205*(scale:Int) ≤ y.units+d.units ∧ y.units+d.units ≤ 205*(scale:Int) := by
    simp only [scale,quantum,Nat.reducePow] at *;omega
  have hx := added y d (by omega) (by omega)
  have hq := quantized (y+d) (by simp only [scale,quantum,Nat.reducePow] at *;omega)
    (by simp only [scale,quantum,Nat.reducePow] at *;omega)
  let m := ((y+d)*1000000 + frac 1 2).floor
  have q := unscaled m hq.1.1 hq.1.2
  let next := int m / 1000000
  have bound : next.units ≤ y.units+d.units+3*quantum := by
    dsimp only at hq q
    have uq : 1000000*next.units ≤ m*scale + 1000000*quantum := q.2.2
    have mq : m*scale ≤ 1000000*(y+d).units + 1000000*quantum := hq.2
    omega
  change (if next.isInt then next+frac 1 1000000 else next).units ≤ _
  split
  · have nu : 0 < (frac 1 1000000).units ∧ (frac 1 1000000).units ≤ (2*quantum:Nat) := by decide
    have hat := added next (frac 1 1000000) (by have : -302*(scale:Int) ≤ next.units := q.1;omega)
      (by simp only [scale,quantum,Nat.reducePow] at *;omega)
    omega
  · omega

theorem leftover (d step : Scalar) (small : step.units ≤ d.units)
    (positive : 0 ≤ step.units) (bound : d.units ≤ 500*(scale:Int)) :
    max 0 (d-step).units ≤ d.units-step.units+quantum := by
  have t := precision (d.units-step.units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at bound ⊢;omega)
  change max 0 (round (d.units-step.units) 1).units ≤ _
  omega

end FirstLock.Scalar
