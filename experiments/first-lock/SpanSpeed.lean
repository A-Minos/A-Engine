import TurnRate

/- The imminent-lock test uses the largest rounded interval in the
   remaining window, not a multiple of a rounded tenth. -/
namespace FirstLock.SpanSpeed
open Scalar Dominance TurnTravel

variable {s : State} {d : Fin 10} {start len off : Nat}

private def interval (i left : Nat) := frac (i+left) 10 - frac i 10

private theorem endpoints (aligned : s.now.val%5 = 0) (legal : legalCut s d) :
    let i := s.now.val%50/5
    i+(d.val+1) ≤ 10 ∧ duration s d = interval i (d.val+1) := by
  let i := s.now.val%50/5
  have room := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  have fit : i+(d.val+1) ≤ 10 := by dsimp only [i,endTick] at *;omega
  have grid : ∀ n : Fin 11, frac (n.val*5) 50 = frac n.val 10 := by decide
  have tenth (n : Nat) (h : n ≤ 10) : frac (n*5) 50 = frac n 10 :=
    grid ⟨n,Nat.lt_succ_of_le h⟩
  have sub : s.now.val%50 = i*5 := by dsimp only [i];omega
  have stop : endTick s d - s.now.val + s.now.val%50 = (i+(d.val+1))*5 := by
    dsimp only [i,endTick];omega
  refine ⟨fit,?_⟩
  conv => lhs;unfold duration;dsimp only;rw [stop,sub,tenth _ fit,tenth i (by omega)]
  rfl

-- Scan offsets in increasing order, skipping intervals crossing a frame.
private def scan (start left : Nat) : Nat → Scalar
  | 0 => 0
  | n+1 =>
    let best := scan start left n
    let i := (start+n)%10
    if i+left ≤ 10 then faster best (interval i left) else best

def window (start len left : Nat) := scan start left (len-left+1)

private theorem scanned {left n : Nat} (early : off < n) (fit : (start+off)%10+left ≤ 10) :
    (interval ((start+off)%10) left).units ≤ (scan start left n).units := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan];dsimp only
    by_cases last : off = n
    · subst n;rw [if_pos fit,faster_order];exact Int.le_max_right ..
    · have prev := ih (by omega)
      split
      · rw [faster_order];exact Int.le_trans prev (Int.le_max_left ..)
      · exact prev

theorem elapsed_le (aligned : s.now.val%5 = 0) (legal : legalCut s d)
    (phase : s.now.val%50/5 = (start+off)%10) (fits : off+(d.val+1) ≤ len) :
    duration s d ≤ window start len (d.val+1) := by
  obtain ⟨fit,eq⟩ := endpoints aligned legal
  rw [phase] at fit eq
  rw [eq];exact scanned (n:=len-(d.val+1)+1) (by omega) fit

def distance (peak span f : Scalar) :=
  faster (peak*span) (frac 5 100) * f + frac 1 2 * span * 33

-- Even an overflowing positive product is capped at the infinity word.
-- Keep its exponent lower bound; the significand need not be exact.
private theorem encoded {n : Int} (pos : 0 ≤ n) :
    ∃ m : Nat, (round n scale).units =
      ↑(if m/hidden == 0 then m%hidden else (hidden+m%hidden)*2^(m/hidden-1)) ∧
      m ≤ 2047*hidden ∧ min 2047 ((n.natAbs/scale).log2-52)*hidden ≤ m := by
  rw [round_value,if_neg (by omega)]
  refine ⟨_,rfl,Nat.min_le_left ..,?_⟩
  refine Nat.le_min.mpr ⟨Nat.mul_le_mul_right _ (Nat.min_le_left ..),?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_add_right ..)

-- The natural branch has no SDF multiplication. With SDF ≥ 5, the
-- upper product reaches at least the next binade, or the same cap.
private theorem natural {n : Int} {y f : Scalar} (pos : 0 ≤ n)
    (le : (round n scale).units ≤ y.units) (floor : (frac 5 100).units ≤ y.units)
    (factor : 5*(scale:Int) ≤ f.units) : (round n scale).units ≤ (y*f).units := by
  obtain ⟨m,value,top,_⟩ := encoded pos
  let p := min 2046 (m/hidden)
  have rem := Nat.mod_lt m (by decide : 0 < hidden)
  have bounds : (round n scale).units ≤ ↑(hidden*2^p) ∧ ↑(hidden*2^(p-1)) ≤ y.units := by
    rw [value] at le ⊢
    by_cases cap : m = 2047*hidden
    · subst m;refine ⟨by decide,Int.le_trans (by decide) le⟩
    have small : m/hidden ≤ 2046 := by simp only [hidden,Nat.reducePow] at cap top ⊢;omega
    dsimp only [p];rw [Nat.min_eq_right small]
    split
    · rename_i zero
      rw [beq_iff_eq] at zero
      rw [zero];exact ⟨Int.ofNat_le.mpr (by simp;omega),Int.le_trans (by decide) floor⟩
    · rename_i nz
      rw [if_neg nz] at le
      have succ : m/hidden = m/hidden-1+1 :=
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by simpa using nz))).symm
      refine ⟨Int.ofNat_le.mpr ?_,Int.le_trans (Int.ofNat_le.mpr
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) le⟩
      rw [show 2^(m/hidden) = 2^(m/hidden-1)*2 by
            rw [← Nat.pow_succ];exact congrArg (fun k => (2:Nat)^k) succ,
        Nat.mul_comm _ 2,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  have low : ↑(2^(p+53)*scale:Nat) ≤ y.units*f.units := by
    apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_right bounds.2 (Int.le_trans (by decide) factor))
    apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left factor (Int.ofNat_nonneg _))
    rw [show 5*(scale:Int) = ↑(5*scale:Nat) by decide,← Int.ofNat_mul]
    apply Int.ofNat_le.mpr
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [hidden,← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : p+53 ≤ 52+(p-1)+2))
      (by rw [Nat.pow_add 2 _ 2];exact Nat.mul_le_mul_left _ (by decide))
  let a := (y.units*f.units).natAbs/scale
  have big : 2^(p+53) ≤ a := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have exp := (Nat.le_log2 (show a ≠ 0 from Nat.ne_of_gt
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big))).mpr big
  obtain ⟨b,out,_,lo⟩ := encoded (Int.le_trans (Int.ofNat_nonneg _) low)
  have hi : p ≤ 2046 := Nat.min_le_left ..
  have code : p+1 ≤ b/hidden := (Nat.le_div_iff_mul_le (by decide)).mpr
    (Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp only [a] at exp;omega)) lo)
  apply Int.le_trans bounds.1
  change _ ≤ (round (y.units*f.units) scale).units
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos p) code)
  rw [out,if_neg (by simpa using nz)]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul (Nat.le_add_right ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem product {a b x y : Scalar} (pa : 0 ≤ a.units) (pb : 0 ≤ b.units)
    (ax : a.units ≤ x.units) (by' : b.units ≤ y.units) : (a*b).units ≤ (x*y).units :=
  round_le (Int.mul_nonneg pa pb) (Int.le_trans (Int.mul_le_mul_of_nonneg_left by' pa)
    (Int.mul_le_mul_of_nonneg_right ax (Int.le_trans pb by'))) (by decide)

-- Both branches use the departure gravity. Keep the rotation term
-- separate: a new record low can remove it completely.
private theorem base_bound {w : World} {peak dt span : Scalar}
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak)
    (nonneg : 0 ≤ dt.units) (le : dt ≤ span) :
    ∃ base : Scalar, 0 ≤ base.units ∧ base ≤ faster (peak*span) (frac 5 100) * w.handling.sdf ∧
      fallDistance w s dt false = base + frac 1 2 * dt * int (↑(s.body.turns.val-30)) := by
  let f := w.handling.sdf
  let x := s.gravity*dt
  let y := faster (peak*span) (frac 5 100)
  obtain ⟨k,lo,hi,eq⟩ := finite
  have exact : f.units = (k:Int)*scale := by
    dsimp only [f];rw [eq,integral _ (by omega) (by omega)]
  have factor : 5*(scale:Int) ≤ f.units := by
    rw [exact];exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have nz : 0 ≤ f.units := Int.le_trans (by decide) factor
  have regular : (f == 41) = false := by
    apply (beq_eq_false_iff_ne ..).mpr
    intro infinite
    rw [infinite,show (41:Scalar).units = 41*(scale:Int) by decide] at exact
    simp only [scale,Nat.reducePow] at exact;omega
  have bound : x.units ≤ y.units := by
    dsimp only [y];rw [faster_order]
    exact Int.le_trans (product pos nonneg high le) (Int.le_max_left ..)
  have floor : (frac 5 100).units ≤ y.units := by
    dsimp only [y];rw [faster_order];exact Int.le_max_right ..
  let base := if !s.soft then x else faster (x*f) (frac 5 100*f)
  have range : 0 ≤ base.units ∧ base.units ≤ (y*f).units := by
    have px : 0 ≤ x.units := mul_nonneg pos nonneg
    dsimp only [base];split
    · exact ⟨px,natural (Int.mul_nonneg pos nonneg) bound floor factor⟩
    · rw [faster_order]
      exact ⟨Int.le_trans (mul_nonneg px nz) (Int.le_max_left ..),
        Int.max_le.mpr ⟨product px nz bound (Int.le_refl _),
          product (by decide) nz floor (Int.le_refl _)⟩⟩
  refine ⟨base,range.1,range.2,?_⟩
  change (w.handling.sdf == 41) = false at regular
  simp only [fallDistance,regular,Bool.false_eq_true,if_false]
  rfl

theorem upper {w : World} {peak dt span : Scalar}
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak)
    (nonneg : 0 ≤ dt.units) (le : dt ≤ span) :
    fallDistance w s dt false ≤ distance peak span w.handling.sdf := by
  obtain ⟨base,lo,hi,eq⟩ := base_bound finite pos high nonneg le
  let count := int (↑(s.body.turns.val-30))
  have turns : 0 ≤ count.units ∧ count.units ≤ (33:Scalar).units := by
    dsimp only [count]
    rw [integral _ (by omega) (by omega),show (33:Scalar).units = 33*(scale:Int) by decide]
    exact ⟨Int.mul_nonneg (by omega) (by decide),Int.mul_le_mul_of_nonneg_right (by omega) (by decide)⟩
  have half : 0 ≤ (frac 1 2*dt).units := mul_nonneg (by decide) nonneg
  have boost := product half turns.1 (product (by decide) nonneg (Int.le_refl _) le) turns.2
  rw [eq]
  exact round_le (Int.add_nonneg lo (mul_nonneg half turns.1)) (Int.add_le_add hi boost) (by decide)

-- A coasting wait must spend strictly more than the integer clearance.
-- For a distance already above the board we need no rounding estimate.
theorem coast {w : World} {peak : Scalar} {rows : Nat}
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak)
    (aligned : s.now.val%5 = 0) (legal : legalCut s 0)
    (still : s.body.turns.val ≤ 30) (short : rows < 41)
    (over : int rows < fallDistance w s (duration s 0) false) :
    int rows < faster (peak*(frac 1 10 + frac 1 (2^52))) (frac 5 100) * w.handling.sdf := by
  have le : duration s 0 ≤ frac 1 10 + frac 1 (2^52) := by
    have grid : ∀ i : Fin 10, interval i.val 1 ≤ frac 1 10 + frac 1 (2^52) := by decide
    rw [(endpoints aligned legal).2];exact grid ⟨s.now.val%50/5,by omega⟩
  obtain ⟨base,lo,hi,eq⟩ := base_bound finite pos high (elapsed s 0) le
  apply Int.lt_of_lt_of_le _ hi
  by_cases small : base.units.natAbs < 2^1106
  · rw [eq,Nat.sub_eq_zero_of_le still] at over
    have zero : ∀ x : Scalar, x * int 0 = int 0 := by
      intro x
      change round (x.units * (int 0).units) scale = _
      rw [show (int 0).units = 0 by decide,Int.mul_zero];decide
    rw [Int.ofNat_zero,zero] at over
    change (int rows).units < (base + int 0).units at over
    rw [zero_translation base small] at over
    exact over
  · rw [integral _ (by omega) (by omega)]
    simp only [scale,Nat.reducePow] at small ⊢;omega

-- A wait can start in a later frame with a different gravity.
theorem window_upper {root : State} {w : World} {peak : Scalar}
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ s.gravity.units) (high : s.gravity ≤ peak)
    (aligned : root.now.val%5 = 0) (stamp : s.now.val = root.now.val+off*5)
    (legal : legalCut s d) (fits : off+(d.val+1) ≤ len) :
    fallDistance w s (duration s d) false ≤
      distance peak (window (root.now.val%50/5) len (d.val+1)) w.handling.sdf := by
  apply upper finite pos high (elapsed s d)
  exact elapsed_le (by omega) legal (by omega) fits

end FirstLock.SpanSpeed
