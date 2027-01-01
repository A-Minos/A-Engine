import Rounding

namespace FirstLock.Scalar

-- An origin has a clear subrow margin on both sides. Use a binary
-- margin just below the 10^-6 nudge so every endpoint is representable.
structure Inside (y : Scalar) (r : Int) : Prop where
  lo : (r-1)*scale + quantum ≤ y.units
  hi : y.units ≤ r*scale - quantum

theorem integral (i : Int) (lo : -500000000 ≤ i) (hi : i ≤ 500000000) :
    (int i).units = i*scale := by
  let a := i*1048576
  have hr := round_interval (i*scale) 1 a a (by decide)
  have res : (int i).units = a*quantum := by
    have eq : a*quantum = i*scale := by dsimp only [a]; rw [Int.mul_assoc];rfl
    have bd : (i*scale).natAbs < 2^1106*1 := by
      simp only [scale,Nat.reducePow];omega
    have h := hr bd (by rw [eq];simp) (by rw [eq];simp)
    exact Int.le_antisymm h.2 h.1
  rw [res]; dsimp only [a];rw [Int.mul_assoc];rfl

theorem unit_one : (1:Scalar).units = (scale:Int) := by decide

theorem unit_zero : (0:Scalar).units = 0 := by decide

theorem Inside.cell {y : Scalar} {r : Int} (h : Inside y r) :
    y.floor = r-1 ∧ y.ceil = r ∧ y.isInt = false := by
  obtain ⟨l,u⟩ := h
  change y.units/(scale:Int)=r-1 ∧ -((-y.units)/(scale:Int)) = r ∧
    (y.units%(scale:Int) == (0:Int)) = false
  simp only [beq_eq_false_iff_ne,scale,quantum,Nat.reducePow] at *
  omega

private theorem round_band (n : Int) (d : Nat) (r s : Int) (hd : 0 < d)
    (hr : -200 ≤ r) (hs : s ≤ 200) (lo : ((r-1)*scale + quantum)*d ≤ n)
    (hi : n ≤ (s*scale - quantum)*d) :
    (r-1)*scale + quantum ≤ (round n d).units ∧ (round n d).units ≤ s*scale - quantum := by
  let a := (r-1)*1048576+1
  let b := s*1048576-1
  have x : a*quantum = (r-1)*scale + quantum := by
    dsimp only [a]; rw [Int.add_mul,Int.one_mul,Int.mul_assoc]; rfl
  have y : b*quantum = s*scale - quantum := by
    dsimp only [b]; rw [Int.sub_mul,Int.one_mul,Int.mul_assoc]; rfl
  have l : -(↑(2^1106:Nat):Int) * (d:Int) < n := by
    have h := Int.mul_lt_mul_of_pos_right
      (show -(↑(2^1106:Nat):Int) < (r-1)*scale + quantum by
        simp only [scale,quantum,Nat.reducePow]; omega) (show (0:Int) < d by omega)
    exact Int.lt_of_lt_of_le h lo
  have u := Int.lt_of_le_of_lt hi (Int.mul_lt_mul_of_pos_right
    (show s*scale-quantum < (↑(2^1106:Nat):Int) by simp only [scale,quantum,Nat.reducePow]; omega)
    (show (0:Int)<d by omega))
  have bd : n.natAbs < 2^1106*d := by
    rw [Int.neg_mul] at l
    rw [← Int.ofNat_mul] at l u
    omega
  simp only [← x,← y] at lo hi ⊢
  exact round_interval n d a b hd bd lo hi

theorem Inside.translate {y : Scalar} {r : Int} (h : Inside y r) (i : Int)
    (hi : -300 ≤ i) (hj : i ≤ 300) (a : -200 ≤ r+i) (b : r+i ≤ 200) :
    Inside (y+int i) (r+i) := by
  obtain ⟨l,u⟩ := h
  change Inside (round (y.units+(int i).units) 1) (r+i)
  rw [integral i (by omega) (by omega)]
  have e := round_band (y.units+i*scale) 1 (r+i) (r+i) (by decide) a b
  have ok := e (by simp only [scale,Nat.reducePow,Int.mul_one] at *;omega)
    (by simp only [scale,Nat.reducePow,Int.mul_one] at *;omega)
  exact ⟨ok.1,ok.2⟩

theorem million : (1000000:Scalar).units = 1000000*(scale:Int) := by decide

theorem scaled (x : Scalar) (r s : Int) (hr : -200 ≤ r) (hs : s ≤ 200)
    (lo : (r-1)*scale + quantum ≤ x.units) (hi : x.units ≤ s*scale - quantum) :
    let m := (x*1000000 + frac 1 2).floor
    (r-1)*1000000 < m ∧ m < s*1000000 := by
  let a := (r-1)*1000000*1048576 + 786432
  let b := s*1000000*1048576 - 786432
  have hx : a*quantum ≤ (x*1000000).units ∧ (x*1000000).units ≤ b*quantum := by
    change a*quantum ≤ (round (x.units * (1000000:Scalar).units) scale).units ∧
      (round (x.units * (1000000:Scalar).units) scale).units ≤ b*quantum
    rw [million]
    apply round_interval _ _ _ _ (by decide) <;>
      simp only [a,b,scale,quantum,Nat.reducePow] at * <;> omega
  let c := ((r-1)*1000000 + 1)*1048576
  let d := s*1000000*1048576 - 1
  have hy : c*quantum ≤ (x*1000000+frac 1 2).units ∧ (x*1000000+frac 1 2).units ≤ d*quantum := by
    change c*quantum ≤ (round ((x*1000000).units + (frac 1 2).units) 1).units ∧
      (round ((x*1000000).units + (frac 1 2).units) 1).units ≤ d*quantum
    rw [show (frac 1 2).units = (↑(2^1073:Nat):Int) by decide]
    apply round_interval _ _ _ _ (by decide) <;>
      simp only [a,b,c,d,scale,quantum,Nat.reducePow] at * <;> omega
  dsimp only [floor]
  change (r-1)*1000000 < (x*1000000 + frac 1 2).units / (scale:Int) ∧
    (x*1000000 + frac 1 2).units / (scale:Int) < s*1000000
  simp only [c,d,scale,quantum,Nat.reducePow] at hy ⊢; omega

private theorem unscale (m : Int) (hm : -201000000 < m) (hm' : m < 200000000) :
    let next := int m / 1000000
    Inside (if next.isInt then next + frac 1 1000000 else next) (m / 1000000 + 1) := by
  let q := m / 1000000
  let n := m*(scale:Int)*scale
  let d := 1000000*scale
  have exactInput : int m / 1000000 = round n d := by
    change round ((int m).units*scale) (1000000:Scalar).units.natAbs = _
    rw [integral m (by omega) (by omega), million]; rfl
  rw [exactInput]
  by_cases whole : m%1000000 = 0
  · have h : (round n d).units = q*scale := by
      have e := round_interval n d (q*1048576) (q*1048576) (by decide)
      have z := e (by simp only [n,d,scale,Nat.reducePow];omega)
        (by simp only [q,n,d,scale,quantum,Nat.reducePow];omega)
        (by simp only [q,n,d,scale,quantum,Nat.reducePow];omega)
      simp only [scale,quantum,Nat.reducePow] at z ⊢; omega
    have is : (round n d).isInt = true := by
      change ((round n d).units%(scale:Int) == (0:Int)) = true
      rw [h];simp
    dsimp only
    rw [if_pos is]
    change Inside (round ((round n d).units + (frac 1 1000000).units) 1) (q+1)
    rw [h]
    have e := round_band (q*(scale:Int)+(frac 1 1000000).units) 1 (q+1) (q+1)
      (by decide) (by dsimp only [q];omega) (by dsimp only [q];omega)
    have hu : quantum ≤ (frac 1 1000000).units ∧
        (frac 1 1000000).units ≤ (scale:Int)-quantum := by decide
    have z := e (by simp only [scale,quantum,Nat.reducePow] at hu ⊢;omega)
      (by simp only [scale,quantum,Nat.reducePow] at hu ⊢;omega)
    exact ⟨z.1,z.2⟩
  · have e := round_band n d (q+1) (q+1) (by decide)
      (by dsimp only [q];omega) (by dsimp only [q];omega)
    have z := e (by simp only [q,n,d,scale,quantum,Nat.reducePow];omega)
      (by simp only [q,n,d,scale,quantum,Nat.reducePow];omega)
    have h : Inside (round n d) (q+1) := ⟨z.1,z.2⟩
    simp only [h.cell.2.2,Bool.false_eq_true, if_false]
    exact h

private theorem step_range (x : Scalar) (r s : Int) (hr : -200 ≤ r) (hs : s ≤ 200)
    (lo : (r-1)*scale + quantum ≤ x.units) (hi : x.units ≤ s*scale - quantum) :
    let t := int (x*1000000 + frac 1 2).floor / 1000000
    ∃ k, r ≤ k ∧ k ≤ s ∧ Inside (if t.isInt then t + frac 1 1000000 else t) k := by
  have h := scaled x r s hr hs lo hi
  dsimp only at h
  let m := (x*1000000 + frac 1 2).floor
  exact ⟨m/1000000+1, by dsimp only [m];omega, by dsimp only [m];omega,
    unscale m (by dsimp only [m];omega) (by dsimp only [m];omega)⟩

theorem Inside.full {y : Scalar} {r : Int} (h : Inside y r) (hr : -199 ≤ r) (hs : r < 200) :
    Inside (advanceY y 1) (r+1) := by
  have hx : Inside (y+1) (r+1) := h.translate 1 (by decide) (by decide) (by omega) (by omega)
  obtain ⟨k,a,b,hk⟩ := step_range (y+1) (r+1) (r+1) (by omega) (by omega) hx.lo hx.hi
  rw [← Int.le_antisymm b a]
  exact hk

theorem Inside.step {y : Scalar} {r : Int} (h : Inside y r) (hr : -199 ≤ r) (hs : r < 200)
    (step : Scalar) (hp : 0 < step) (hu : step ≤ 1) :
    Inside (advanceY y step) r ∨ Inside (advanceY y step) (r+1) := by
  change (0:Scalar).units < step.units at hp
  change step.units ≤ (1:Scalar).units at hu
  rw [unit_zero] at hp
  rw [unit_one] at hu
  have h1 := round_band (y.units+step.units) 1 r (r+1) (by decide) (by omega) (by omega)
  have hy := h1 (by have := h.lo; simp; omega)
    (by have := h.hi; simp only [Int.add_mul,Int.one_mul];omega)
  obtain ⟨k,a,b,hk⟩ := step_range (y+step) r (r+1) (by omega) (by omega) hy.1 hy.2
  rcases (show k=r ∨ k=r+1 by omega) with h|h
  · left; rwa [← h]
  · right; rwa [← h]

theorem kick_inside (r : Int) (hr : -200 ≤ r) (hs : r ≤ 200) :
    Inside (int (r-1) + frac 1 10) r := by
  change Inside (round ((int (r-1)).units + (frac 1 10).units) 1) r
  rw [integral (r-1) (by omega) (by omega)]
  have hp : quantum ≤ (frac 1 10).units ∧ (frac 1 10).units ≤ (scale:Int)-quantum := by decide
  have h := round_band ((r-1)*(scale:Int)+(frac 1 10).units) 1 r r (by decide) hr hs
  have t := h (by simp;omega) (by simp only [Int.sub_mul,Int.one_mul];omega)
  exact ⟨t.1,t.2⟩

theorem spawn_inside (r : Int) (hr : -200 ≤ r) (hs : r ≤ 200) :
    Inside (int r - frac 4 100) r := by
  change Inside (round ((int r).units - (frac 4 100).units) 1) r
  rw [integral r (by omega) (by omega)]
  have hp : quantum ≤ (frac 4 100).units ∧ (frac 4 100).units ≤ (scale:Int)-quantum := by decide
  have h := round_band (r*(scale:Int)-(frac 4 100).units) 1 r r (by decide) hr hs
  have t := h (by simp only [Int.sub_mul,Int.one_mul];omega) (by simp;omega)
  exact ⟨t.1,t.2⟩

end FirstLock.Scalar
