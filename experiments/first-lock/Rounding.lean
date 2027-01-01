import Binary

/- Height arithmetic stays inside a binary lattice. The endpoints used
   below are multiples of 2^-20, so rounding a sum or quotient that lies
   between them cannot move it outside, even after many integer kicks. -/
namespace FirstLock.Scalar

def quantum : Nat := 2^1054

private theorem significand (e k : Nat) (hk : k ≤ 2*hidden) (hn : e > 0 → hidden ≤ k) :
    (let x := e*hidden + k
     let a := x / hidden
     if a == 0 then x % hidden else (hidden + x % hidden) <<< (a-1)) = k * 2^e := by
  dsimp only
  by_cases h : k < hidden
  · have ee : e = 0 := by omega
    rw [ee,Nat.zero_mul,Nat.zero_add,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    simp
  · by_cases eq : k = 2*hidden
    · subst k
      have he : (e*hidden + 2*hidden) = (e+2)*hidden := by rw [Nat.add_mul]
      rw [he, Nat.mul_div_cancel _ (show hidden > 0 by decide), Nat.mul_mod_left]
      rw [if_neg (by simp), Nat.add_zero, show e+2-1=e+1 by omega, Nat.shiftLeft_eq, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · have he : e*hidden+k = hidden*(e+1)+(k-hidden) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm hidden e];omega
      have kl : k-hidden < hidden := by omega
      rw [he,Nat.mul_add_div (show hidden > 0 by decide),Nat.div_eq_of_lt kl,Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt kl]
      rw [if_neg (by simp), show hidden+(k-hidden)=k by omega, Nat.add_sub_cancel, Nat.shiftLeft_eq]

private theorem encode (n : Int) (e k : Nat) (he : e ≤ 1054) (hk : k ≤ 2*hidden)
    (hn : e > 0 → hidden ≤ k) :
    let mag := min (2047 * hidden) (e*hidden + k)
    let bits := mag + if n < 0 && mag != 0 then sign else 0
    units ⟨Fin.ofNat' bits (by decide)⟩ = if n < 0 then -Int.ofNat (k * 2^e) else Int.ofNat (k * 2^e) := by
  have lim : e*hidden+k < 2047*hidden := by
    simp only [hidden, Nat.reducePow] at hk ⊢; omega
  let m := e*hidden+k
  have small : m < sign := by
    exact Nat.lt_trans lim (by decide)
  have neg : m+sign < 2^64 := by simp only [sign,Nat.reducePow] at small ⊢; omega
  have decode := significand e k hk hn
  dsimp only at decode ⊢
  rw [Nat.min_eq_right (Nat.le_of_lt lim)]
  change units ⟨Fin.ofNat' (m + if n < 0 && m != 0 then sign else 0) _⟩ = _
  unfold units
  by_cases h : n < 0 ∧ m ≠ 0
  · have hm : (m+sign)%hidden = m%hidden := by
      have eq : sign = 2048 * hidden := by decide
      rw [eq,Nat.add_mul_mod_self_right]
    have ht : (n < 0 && m != 0) = true := by simp [h.1,h.2]
    simp only [ht,if_true,Fin.ofNat',
      Nat.mod_eq_of_lt neg,Nat.add_mod_right,Nat.mod_eq_of_lt small,hm,
      Nat.not_lt.mpr (Nat.le_add_left sign m),if_false]
    rw [decode, if_pos h.1]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,h,if_false,Nat.add_zero,Fin.ofNat',
      Nat.mod_eq_of_lt (show m<2^64 by omega), Nat.mod_eq_of_lt small,small,if_true]
    rw [decode]
    split
    · have hk0 : k = 0 := by have : k ≤ m := Nat.le_add_left ..; omega
      simp [hk0]
    · rfl

private theorem widths (x p : Nat) (hi : x < 2^(p+53)) :
    let e := x.log2-52
    e ≤ p ∧ x / 2^e < 2*hidden ∧ (e > 0 → hidden ≤ x / 2^e) := by
  have h : x.log2 < p+53 := by
    by_cases zero : x = 0
    · subst x; rw [show (0:Nat).log2 = 0 by decide]; omega
    · exact (Nat.log2_lt zero).mpr hi
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)),
      show 2*hidden=2^53 by decide, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  · intro he
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2)), hidden, ← Nat.pow_add,
      show 52+(x.log2-52) = x.log2 by omega]
    apply Nat.log2_self_le
    rintro rfl
    exact (by decide : ¬ (0:Nat).log2-52>0) he

-- An in-place SRS turn adds a binary64 zero to the saved height.
-- Even the sign bit of zero is immaterial after this first addition.
theorem zero_translation (x : Scalar) (small : x.units.natAbs < 2^1106) :
    (x + int 0).units = x.units := by
  let p := x.bits.val % sign / hidden - 1
  have bin : ∃ k < 2*hidden, x.units.natAbs = k * 2^p := by
    let f := x.bits.val % hidden
    have low : f < hidden := Nat.mod_lt _ (by decide)
    unfold units
    dsimp only
    by_cases h : x.bits.val % sign / hidden = 0
    · refine ⟨f,by omega,?_⟩
      simp only [h,beq_self_eq_true,if_true,p,Nat.zero_sub,Nat.pow_zero,Nat.mul_one]
      split
      · rfl
      · rw [Int.natAbs_neg];rfl
    · refine ⟨hidden+f,by omega,?_⟩
      simp only [(beq_eq_false_iff_ne ..).mpr h,Bool.false_eq_true,if_false,Nat.shiftLeft_eq]
      split
      · rfl
      · rw [Int.natAbs_neg];rfl
  obtain ⟨k,fit,mag⟩ := bin
  let e := x.units.natAbs.log2-52
  have exp : e ≤ p := by
    by_cases z : x.units.natAbs = 0
    · simp only [e,z,show (0:Nat).log2 = 0 by decide];omega
    have b : x.units.natAbs < 2^(53+p) := by
      rw [mag,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right fit (Nat.pow_pos (by decide))
    have := (Nat.log2_lt z).mpr b
    dsimp only [e]; omega
  have divides : 2^e ∣ x.units.natAbs := by
    rw [mag]; exact Nat.dvd_trans (Nat.pow_dvd_pow _ exp) (Nat.dvd_mul_left ..)
  obtain ⟨size,bound,normal⟩ := widths x.units.natAbs 1054 (Nat.lt_trans small (by decide))
  have exactBits := encode x.units e (x.units.natAbs / 2^e) size (Nat.le_of_lt bound) normal
  have pos := Nat.pow_pos (n:=e) (by decide : 0 < 2)
  change (round (x.units + (int 0).units) 1).units = x.units
  simp only [show (int 0).units = 0 by decide, Int.add_zero, round, floorLog_eq,
    Nat.div_one,Nat.shiftLeft_eq,Nat.one_mul]
  rw [show x.units.natAbs.log2-52=e from rfl]
  rw [Nat.mod_eq_zero_of_dvd divides, Nat.mul_zero,
    (beq_eq_false_iff_ne ..).mpr (Nat.ne_of_gt pos).symm,
    Bool.false_and, Bool.or_false,
    if_neg (show ¬ decide (0 > 2^e) = true from fun h => Nat.not_lt_zero _ (of_decide_eq_true h)),
    Nat.add_zero]
  dsimp only at exactBits
  rw [exactBits,Nat.div_mul_cancel divides]
  change (if x.units < 0 then -(x.units.natAbs:Int) else (x.units.natAbs:Int)) = _
  split <;> omega

-- Count up only across a nonzero remainder. Both tie choices keep
-- every enclosing multiple of the divisor on its original side.
private theorem enclose (m d k : Nat) (hd : d > 0) (low : m/d ≤ k)
    (up : k ≤ m/d + 1) (exactQ : m%d = 0 → k = m/d) (a : Nat) :
    (a*d ≤ m → a ≤ k) ∧ (m ≤ a*d → k ≤ a) := by
  refine ⟨fun h => Nat.le_trans ((Nat.le_div_iff_mul_le hd).mpr h) low, ?_⟩
  intro h
  rcases Nat.lt_or_eq_of_le h with small | eq
  · have := (Nat.div_lt_iff_lt_mul hd).mpr small
    omega
  · subst m
    rw [exactQ (Nat.mul_mod_left ..), Nat.mul_div_cancel _ hd]; exact Nat.le_refl _

private theorem grid (p : Nat) (hp : p ≤ 1054) (n : Int) (d : Nat) (hd : 0 < d)
    (bound : n.natAbs / d < 2^(p+53)) :
    ∃ v : Nat, (round n d).units = (if n < 0 then -Int.ofNat v else Int.ofNat v) ∧
      ∀ a : Nat, (a*2^p*d ≤ n.natAbs → a*2^p ≤ v) ∧
                 (n.natAbs ≤ a*2^p*d → v ≤ a*2^p) := by
  let quantum : Nat := 2^p
  let m := n.natAbs
  let e := (m/d).log2 - 52
  let den := d * 2^e
  let q := m / den
  let k := q + if 2*(m%den) > den || (2*(m%den) == den && q%2 == 1) then 1 else 0
  have pos : den > 0 := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have low : q ≤ k := Nat.le_add_right ..
  have up : k ≤ q + 1 := by dsimp only [k]; split <;> omega
  have unc : m % den = 0 → k = q := by
    intro h
    simp [k,h,Nat.not_lt_zero,Ne.symm (Nat.ne_of_gt pos)]
  have h := widths (m/d) p bound
  dsimp only at h
  rw [Nat.div_div_eq_div_mul] at h
  obtain ⟨he,width,normal⟩ := h
  have mx : k ≤ 2*hidden := Nat.le_trans up width
  refine ⟨k * 2^e,?_,?_⟩
  · simp only [round, floorLog_eq, Nat.shiftLeft_eq,Nat.add_assoc]
    exact encode n e k (Nat.le_trans he hp) mx (fun pos => Nat.le_trans (normal pos) low)
  · intro a
    obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 2 he
    change quantum = 2^e * t at ht
    have rearrange : a*quantum = (a*t)*2^e := by rw [ht,Nat.mul_comm (2^e),Nat.mul_assoc]
    have rearrange' : a*quantum*d = (a*t)*den := by rw [rearrange,Nat.mul_assoc, Nat.mul_comm (2^e) d]
    rw [rearrange',rearrange]
    have fit := enclose m den k pos low up unc (a*t)
    exact ⟨fun h => Nat.mul_le_mul_right _ (fit.1 h), fun h => Nat.mul_le_mul_right _ (fit.2 h)⟩

private theorem signed_grid (quantum : Nat) (positive : 0 < quantum) (m v d : Nat) (hd : 0 < d)
    (fit : ∀ a : Nat, (a*quantum*d ≤ m → a*quantum ≤ v) ∧
                      (m ≤ a*quantum*d → v ≤ a*quantum)) (z : Int) :
    (z*quantum*d ≤ (m:Int) → z*quantum ≤ (v:Int)) ∧
    ((m:Int) ≤ z*quantum*d → (v:Int) ≤ z*quantum) := by
  cases z with
  | ofNat a =>
    change ((a:Int)*quantum*d ≤ (m:Int) → (a:Int)*quantum ≤ (v:Int)) ∧
      ((m:Int) ≤ (a:Int)*quantum*d → (v:Int) ≤ (a:Int)*quantum)
    simp only [← Int.ofNat_mul, Int.ofNat_le]
    exact fit a
  | negSucc a =>
    have neg : Int.negSucc a * quantum < 0 := Int.mul_neg_of_neg_of_pos (by rw [Int.negSucc_eq]; omega) (by omega)
    have neg' := Int.mul_neg_of_neg_of_pos neg (show (0:Int) < d by omega)
    omega

-- The binade with log₂ = p+52 still has spacing 2^p. This last
-- binade matters when a high subrow is multiplied by a million.
theorem round_lattice_sharp (p : Nat) (hp : p ≤ 1054) (n : Int) (d : Nat) (a b : Int) (hd : 0 < d)
    (bound : n.natAbs < 2^(p+53)*d) (lo : a*↑(2^p:Nat)*d ≤ n) (hi : n ≤ b*↑(2^p:Nat)*d) :
    a*↑(2^p:Nat) ≤ (round n d).units ∧ (round n d).units ≤ b*↑(2^p:Nat) := by
  obtain ⟨v,val,fit⟩ := grid p hp n d hd ((Nat.div_lt_iff_lt_mul hd).mpr bound)
  have h := signed_grid _ (Nat.pow_pos (by decide : 0 < 2)) _ _ _ hd fit
  change (round n d).units = (if n < 0 then -(v:Int) else (v:Int)) at val
  rw [val]
  split
  · rename_i neg
    have l := (h (-a)).2
    have u := (h (-b)).1
    simp only [Int.neg_mul] at l u
    omega
  · have l := (h a).1
    have u := (h b).2
    omega

theorem round_lattice (p : Nat) (hp : p ≤ 1054) (n : Int) (d : Nat) (a b : Int) (hd : 0 < d)
    (bound : n.natAbs < 2^(p+52)*d) (lo : a*↑(2^p:Nat)*d ≤ n) (hi : n ≤ b*↑(2^p:Nat)*d) :
    a*↑(2^p:Nat) ≤ (round n d).units ∧ (round n d).units ≤ b*↑(2^p:Nat) :=
  round_lattice_sharp p hp n d a b hd (Nat.lt_of_lt_of_le bound
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))) lo hi

theorem round_interval (n : Int) (d : Nat) (a b : Int) (hd : 0 < d)
    (bound : n.natAbs < 2^1106*d) (lo : a*quantum*d ≤ n) (hi : n ≤ b*quantum*d) :
    a*quantum ≤ (round n d).units ∧ (round n d).units ≤ b*quantum :=
  round_lattice 1054 (by decide) n d a b hd bound lo hi

-- Distance and gravity can be arbitrarily large on a restored clock.
-- A positive overflow also stays above a small positive threshold.
private theorem huge (n : Int) (d : Nat) (pos : 0 ≤ n) (h : 2^1106 ≤ n.natAbs / d) :
    (↑(2^1105:Nat):Int) ≤ (round n d).units := by
  have big := (Nat.le_log2 (show n.natAbs/d ≠ 0 by omega)).mpr h
  let e := (n.natAbs/d).log2 - 52
  have he : 1054 ≤ e := by dsimp only [e];omega
  have fact (k : Nat) :
      let mag := min (2047*hidden) (e*hidden+k)
      (↑(2^1105:Nat):Int) ≤ (Scalar.mk (Fin.ofNat' (mag + if n < 0 && mag != 0 then sign else 0)
        (by decide))).units := by
    let m := min (2047*hidden) (e*hidden+k)
    have lo : 1054*hidden ≤ m := by
      dsimp only [m];simp only [hidden,Nat.reducePow]; omega
    have hi : m < sign := by dsimp only [m];simp only [hidden,sign,Nat.reducePow]; omega
    have top : m < 2^64 := Nat.lt_trans hi (by decide)
    have expo : 1054 ≤ m / hidden := (Nat.le_div_iff_mul_le (by decide)).mpr lo
    change _ ≤ (Scalar.mk (Fin.ofNat' (m + if n < 0 && m != 0 then sign else 0) _)).units
    have ne : ¬(n < 0 && m != 0) = true := by simp [show ¬n<0 by omega]
    simp only [ne,if_false,Nat.add_zero,units,Fin.ofNat',Nat.mod_eq_of_lt top,hi,if_true,Nat.mod_eq_of_lt hi]
    rw [if_neg (by simp;omega),Nat.shiftLeft_eq]
    apply Int.ofNat_le.mpr
    rw [show (2:Nat)^1105 = hidden*2^1053 by decide]
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [round,floorLog_eq,Nat.add_assoc]
  apply fact

theorem round_lower (n : Int) (d a : Nat) (hd : 0 < d) (ha : a ≤ 2^40)
    (lo : (a:Int)*quantum*d ≤ n) : (a:Int)*quantum ≤ (round n d).units := by
  have pos : 0 ≤ n := Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega)
    (by decide)) (by omega)) lo
  by_cases big : 2^1106 ≤ n.natAbs/d
  · apply Int.le_trans _ (huge n d pos big)
    simp only [quantum,Nat.reducePow] at ha ⊢;omega
  · obtain ⟨v,val,fit⟩ := grid 1054 (by decide) n d hd
      (Nat.lt_trans (Nat.lt_of_not_ge big) (by decide))
    have ok := (signed_grid quantum (by decide) _ _ _ hd fit a).1 (by omega)
    rw [val,if_neg (by omega)]; exact ok

end FirstLock.Scalar
