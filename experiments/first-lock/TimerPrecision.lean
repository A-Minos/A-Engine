import Agenda

/- Count the binary64 words of a clock that charges rounded tenths.
   Durations are evaluated independently; only the sum is accumulated. -/
namespace FirstLock.TimerPrecision
open Scalar

-- Measure 10 times the accumulated error in ulps at one frame.
-- Up to six units come from a duration and eighty from the addition.
def unit : Int := ↑(2^1022:Nat)
def drift : Int := 86*unit
def residue : Nat := 105

theorem onGrid (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0) :
    ∃ i : Fin 10, duration s d = frac (i.val*5+(d.val+1)*5) 50 - frac (i.val*5) 50 := by
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [endTick,i];omega
  refine ⟨i,?_⟩
  conv => lhs;unfold duration;dsimp only;rw [diff,stamp]

private theorem elapsed (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0) :
    let e := 6*unit
    ((d.val:Int)+1)*scale-e ≤ 10*(duration s d).units ∧
    10*(duration s d).units ≤ ((d.val:Int)+1)*scale+e := by
  have grid : ∀ i j : Fin 10,
      let dt := frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50
      let e := 6*unit
      ((j.val:Int)+1)*scale-e ≤ 10*dt.units ∧
      10*dt.units ≤ ((j.val:Int)+1)*scale+e := by unfold unit;decide
  obtain ⟨i,eq⟩ := onGrid s d aligned
  rw [eq];exact grid i d

-- For sums in a normal binade, both tie choices miss by at most half
-- a spacing. The significand may carry into the next binade.
private theorem nearest (n : Int) (p : Nat) (hp : p ≤ 1026)
    (lo : ↑(2^(p+52):Nat) ≤ n) (hi : n < ↑(2^(p+53):Nat)) :
    2*n-↑(2^p:Nat) ≤ 2*(round n 1).units ∧ 2*(round n 1).units ≤ 2*n+↑(2^p:Nat) := by
  let m := n.natAbs
  let u := 2^p
  let significand (v : Nat) :=
    m/v + if 2*(m%v) > v || (2*(m%v) == v && m/v%2 == 1) then 1 else 0
  let k := significand u
  have pos : 0 < n := by have := Nat.pow_pos (n:=p+52) (by decide : 0 < 2);omega
  have up : 0 < u := Nat.pow_pos (by decide)
  have ml : 2^(p+52) ≤ m := by omega
  have mh : m < 2^(p+53) := by omega
  have e : m.log2-52 = p := by
    have nz : m ≠ 0 := by omega
    have := (Nat.le_log2 nz).mpr ml
    have := (Nat.log2_lt nz).mpr mh
    omega
  have low : hidden ≤ m/u := by
    rw [Nat.le_div_iff_mul_le up,Nat.mul_comm];exact Nat.pow_add 2 p 52 ▸ ml
  have high : m/u < 2*hidden := by
    rw [Nat.div_lt_iff_lt_mul up,Nat.mul_comm,show 2*hidden = 2^53 by decide,← Nat.pow_add]
    exact mh
  have size : hidden ≤ k ∧ k ≤ 2*hidden := by dsimp only [k,significand];split <;> omega
  have fit : p*hidden+k ≤ 2047*hidden := by simp only [hidden,Nat.reducePow] at size ⊢;omega
  have val : (round n 1).units = ↑(k*u) := by
    rw [Dominance.round_value,if_neg (by omega)]
    let q := (m/1).log2-52
    let a := min (2047*hidden) (q*hidden + significand (1*2^q))
    change (↑(if a/hidden == 0 then a%hidden else (hidden+a%hidden)*2^(a/hidden-1)):Int) = _
    have eq : a = p*hidden+k := by
      simp only [a,q,Nat.div_one,Nat.one_mul,e];exact Nat.min_eq_right fit
    rw [eq]
    by_cases carry : k = 2*hidden
    · rw [carry,← Nat.add_mul,Nat.mul_div_cancel _ (by decide : 0 < hidden),Nat.mul_mod_left]
      simp only [show ¬(p+2 == 0) = true by simp,if_false,Nat.add_zero,
        show p+2-1 = p+1 by omega,Nat.pow_succ,u]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    · have div : (p*hidden+k)/hidden = p+1 := by simp only [hidden,Nat.reducePow] at carry size ⊢;omega
      have mod : hidden+(p*hidden+k)%hidden = k := by simp only [hidden,Nat.reducePow] at carry size ⊢;omega
      rw [div,mod,if_neg (by simp),Nat.add_sub_cancel]
  have lu : 2*m ≤ 2*(k*u)+u ∧ 2*(k*u) ≤ 2*m+u := by
    have h := Nat.mod_add_div m u
    have := Nat.mod_lt m up
    rw [Nat.mul_comm u] at h
    simp only [k,significand,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega
  rw [val];omega

private theorem normal (x : Scalar) (big : (hidden:Int) ≤ x.units) :
    hidden ≤ x.bits.val ∧
    x.units = ↑((hidden+x.bits.val%hidden)*2^(x.bits.val/hidden-1)) := by
  have cast (n : Nat) : Int.ofNat n = (n:Int) := rfl
  have pos : x.bits.val < sign := by
    simp only [units,cast] at big
    split at big
    · assumption
    · have : 0 < hidden := by decide
      omega
  simp only [units,cast,pos,if_true,Nat.mod_eq_of_lt pos,Nat.shiftLeft_eq] at big ⊢
  split at big
  · have := Nat.mod_lt x.bits.val (by decide : 0 < hidden);omega
  · rename_i nz
    rw [if_neg nz]
    simp only [beq_iff_eq,hidden,Nat.reducePow] at nz ⊢
    exact ⟨by omega,trivial⟩

private theorem lattice (p : Nat) (x : Scalar) (h : ↑(2^(p+52):Nat) ≤ x.units) :
    ∃ k : Int, x.units = k*↑(2^p:Nat) := by
  have big : (hidden:Int) ≤ x.units := Int.le_trans
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega : 52 ≤ p+52))) h
  have val := (normal x big).2
  have exp : p ≤ x.bits.val/hidden-1 := by
    rw [val] at h
    have bound := Int.ofNat_le.mp h
    have top : hidden+x.bits.val%hidden < 2^53 := by
      have := Nat.mod_lt x.bits.val (by decide : 0 < hidden)
      simp only [hidden,Nat.reducePow] at this ⊢;omega
    have lt := Nat.lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos (by decide)))
    rw [← Nat.pow_add] at lt
    exact Nat.le_of_not_gt fun bad => Nat.not_le.mpr lt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨k,hk⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 exp) (Nat.dvd_mul_left
    (2^(x.bits.val/hidden-1)) (hidden+x.bits.val%hidden))
  exact ⟨k,by rw [val,hk,Nat.mul_comm,Int.ofNat_mul]⟩

-- Even when the sum crosses a binade, it shares the smaller word's
-- lattice. This rules out some errors allowed by the half-ulp test.
private theorem shared (p : Nat) (x y : Scalar) (lo : ↑(2^(p+52):Nat) ≤ x.units)
    (le : x.units ≤ y.units) : ∃ k : Int, y.units-x.units = k*↑(2^p:Nat) := by
  obtain ⟨a,ha⟩ := lattice p x lo
  obtain ⟨b,hb⟩ := lattice p y (Int.le_trans lo le)
  exact ⟨b-a,by rw [Int.sub_mul,ha,hb]⟩

private def Errors (x y : Scalar) (n : Nat) :=
  let e := 10*(y.units-x.units)-(n:Int)*scale
  (-drift) ≤ e ∧ e ≤ drift ∧ -(n:Int)*16*unit ≤ e ∧ e ≤ (n:Int)*64*unit ∧
    (10*y.units < 159*(scale:Int) →
      e ≤ (n:Int)*24*unit ∧ (85*(scale:Int) < 10*y.units → e ≤ (n:Int)*11*unit))

-- scale/unit = 2^52 is 16 modulo 80. On the shared lattice the
-- signed error must therefore be -16 per beat plus whole strides.
private theorem strides (x y : Scalar) (n : Nat) (p a : Nat)
    (stride : (10:Int)*↑(2^p:Nat) = a*unit)
    (base : (scale:Int) = (a*↑(hidden/a)+16)*unit)
    (lo : ↑(2^(p+52):Nat) ≤ x.units) (le : x.units ≤ y.units) :
    ∃ k : Int, 10*(y.units-x.units)-(n:Int)*scale = (a*k-(n:Int)*16)*unit := by
  obtain ⟨b,h⟩ := shared p x y lo le
  refine ⟨b-(n:Int)*↑(hidden/a),?_⟩
  rw [h,base,Int.mul_left_comm (10:Int),stride,Int.mul_sub]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.mul_add,Int.add_mul,
    Int.sub_mul,Int.mul_sub];omega

private theorem step (s : State) (d : Fin 10) (x : Scalar) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ x.units) (hi : x.units ≤ 30*(scale:Int)) :
    Errors x (x+duration s d) (d.val+1) := by
  let m := x.units+(duration s d).units
  let y := round m 1
  have time := elapsed s d aligned
  change Errors x y (d.val+1)
  simp only [Errors,drift,scale,unit,Nat.reducePow,y,m] at time hi ⊢
  by_cases small : m < ↑(2^1075:Nat)
  · have fit := round_lattice_sharp 1022 (by decide) m 1 (m/unit) (m/unit+1) (by decide)
    simp only [unit,Nat.reducePow,m] at fit small;omega
  by_cases four : m < ↑(2^1076:Nat)
  · have fit := nearest m 1023 (by decide) (Int.not_lt.mp small) four
    simp only [Nat.reducePow,m] at fit four;omega
  by_cases eight : m < ↑(2^1077:Nat)
  · have fit := nearest m 1024 (by decide) (Int.not_lt.mp four) eight
    simp only [Nat.reducePow,m] at fit four eight
    have le : x.units ≤ y.units := by dsimp only [y,m];omega
    obtain ⟨k,hk⟩ := strides x y (d.val+1) 1023 20 (by decide) (by decide) (by omega) le
    simp only [unit,scale,Nat.reducePow,y,m] at hk;omega
  by_cases sixteen : m < ↑(2^1078:Nat)
  · have fit := nearest m 1025 (by decide) (Int.not_lt.mp eight) sixteen
    simp only [Nat.reducePow,m] at fit eight sixteen
    have le : x.units ≤ y.units := by dsimp only [y,m];omega
    by_cases large : ↑(2^1077:Nat) ≤ x.units
    · obtain ⟨k,hk⟩ := strides x y (d.val+1) 1025 80 (by decide) (by decide) large le
      simp only [unit,scale,Nat.reducePow,y,m] at hk
      have : 80*k-((d.val:Int)+1)*16 ≤ 46 := by omega
      by_cases pos : 0 < k <;> omega
    · obtain ⟨k,hk⟩ := strides x y (d.val+1) 1024 40 (by decide) (by decide) (by omega) le
      simp only [unit,scale,Nat.reducePow,y,m] at hk large;omega
  · have fit := nearest m 1026 (by decide) (Int.not_lt.mp sixteen) (by dsimp only [m];omega)
    simp only [Nat.reducePow,m] at fit sixteen
    have le : x.units ≤ y.units := by dsimp only [y,m];omega
    obtain ⟨k,hk⟩ := strides x y (d.val+1) 1025 80 (by decide) (by decide) (by omega) le
    simp only [unit,scale,Nat.reducePow,y,m] at hk;omega

theorem increment (s : State) (d : Fin 10) (x : Scalar) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ x.units) (hi : x.units ≤ 30*(scale:Int)) :
    ((d.val:Int)+1)*scale-drift ≤ 10*((x+duration s d).units-x.units) ∧
    10*((x+duration s d).units-x.units) ≤ ((d.val:Int)+1)*scale+drift := by
  obtain ⟨low,up,_⟩ := step s d x aligned lo hi
  simp only [scale,Nat.reducePow] at low up ⊢;omega

-- Integrate the upper error at 24, 11 and 64 units per beat. Start
-- the expensive last rate two beats early to pay for a crossing sum.
private def cost (x : Scalar) :=
  240*x.units - 13*max 0 (10*x.units-85*(scale:Int)) + 53*max 0 (10*x.units-157*(scale:Int))

private theorem charge {x y : Scalar} {n : Nat} (h : Errors x y n) :
    (10*(y.units-x.units)-(n:Int)*scale)*hidden ≤ cost y-cost x := by
  simp only [Errors,drift,unit,hidden,cost,scale,Nat.reducePow] at h ⊢;omega

def Band (b x : Scalar) (n : Nat) :=
  (n = 0 → x = b) ∧ (n:Int)*((scale:Int)-16*unit) ≤ 10*(x.units-b.units) ∧
    (10*(x.units-b.units)-(n:Int)*scale)*hidden ≤ cost x-cost b

instance (b x : Scalar) (n : Nat) : Decidable (Band b x n) := by
  unfold Band;infer_instance

variable {b x y : Scalar} {n : Nat}

theorem Band.start (b : Scalar) : Band b b 0 := by simp [Band]

theorem Band.add (h : Band b x n) (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ x.units) (hi : x.units ≤ 30*(scale:Int)) :
    Band b (x+duration s d) (n+d.val+1) := by
  have inc := step s d x aligned lo hi
  have up := charge inc
  have low := inc.2.2.1
  refine ⟨by omega,?_,?_⟩
  · have := h.2.1
    simp only [unit,scale,Nat.reducePow] at this low ⊢;omega
  · have := h.2.2
    simp only [hidden,scale,Nat.reducePow] at this up ⊢;omega

theorem Band.coarse (h : Band b x n) :
    (n = 0 → x = b) ∧ (n:Int)*((scale:Int)-drift) ≤ 10*(x.units-b.units) ∧
    10*(x.units-b.units) ≤ (n:Int)*((scale:Int)+drift) := by
  refine ⟨h.1,?_⟩
  simp only [Band,cost,drift,unit,hidden,scale,Nat.reducePow] at h ⊢;omega

-- Spacing can only increase when the exponent carries.
private theorem gap (a b : Nat) (lo : hidden ≤ a) (sep : a+residue ≤ b) :
    (hidden+a%hidden+residue)*2^(a/hidden-1) ≤ (hidden+b%hidden)*2^(b/hidden-1) := by
  have advance : ∃ k : Nat, hidden+a%hidden+residue ≤ (hidden+b%hidden)*2^k ∧
      k+(a/hidden-1) ≤ b/hidden-1 := by
    by_cases same : b/hidden = a/hidden
    · refine ⟨0,?_⟩;simp only [residue,hidden,Nat.reducePow] at *;omega
    by_cases next : b/hidden = a/hidden+1
    · refine ⟨1,?_⟩;simp only [residue,hidden,Nat.reducePow] at *;omega
    refine ⟨2,?_⟩;simp only [residue,hidden,Nat.reducePow] at *;omega
  obtain ⟨k,h,le⟩ := advance
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)

-- At 30 frames, cost contributes 11984 and the lower bound just
-- over 4800, against 160 per word. Smaller binades use the 53-bit
-- significand bound instead of the cap on the timer.
theorem close (lo : 0 ≤ b.units) (hi : x.units ≤ 30*(scale:Int)) (nz : n ≠ 0)
    (a : Band b x n) (c : Band b y n) : y.bits.val < x.bits.val+residue := by
  have big (z : Scalar) (h : Band b z n) : (hidden:Int) ≤ z.units := by
    have := h.2.1
    simp only [hidden,unit,scale,Nat.reducePow] at this ⊢;omega
  obtain ⟨hx,ex⟩ := normal x (big x a)
  have ey := (normal y (big y c)).2
  let k := 2^(x.bits.val/hidden-1)
  have bound : x.units ≤ ↑(2^53:Nat)*(k:Int) := by
    rw [ex,← Int.ofNat_mul]
    apply Int.ofNat_le.mpr
    apply Nat.mul_le_mul_right
    have := Nat.mod_lt x.bits.val (by decide : 0 < hidden)
    simp only [hidden,Nat.reducePow] at this ⊢;omega
  apply Nat.lt_of_not_ge;intro sep
  have lower : x.units+residue*(k:Int) ≤ y.units := by
    have g := gap _ _ hx sep
    rw [Nat.add_mul] at g
    rw [ex,ey]
    exact Int.ofNat_le.mpr g
  have binade : k ≤ 2^1025 ∨ 2^1026 ≤ k := by
    rcases Nat.lt_or_ge (x.bits.val/hidden-1) 1026 with h|h
    · exact .inl (Nat.pow_le_pow_right (by decide) (by omega))
    · exact .inr (Nat.pow_le_pow_right (by decide) h)
  have low := a.2.1
  have up := c.2.2
  simp only [cost,residue,hidden,unit,scale,Nat.reducePow] at low up lower hi bound binade;omega

end FirstLock.TimerPrecision
