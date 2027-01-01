import TimerPrecision
import Blocks

/- Enclose every timer started at positive zero. In each binade, adding
   a fixed segment advances the significand by a fixed integer, apart
   from ties. The offsets below describe the resulting periodic extrema.
   Only enclosure matters: check every one-step inequality in the kernel. -/
namespace FirstLock.ResetClock
open Scalar

-- Nearest binary64 word to n/10. None of these quotients are ties.
private def center (n : Nat) :=
  let e := if n < 2 then 1018 else if n < 3 then 1019 else if n < 5 then 1020
    else if n < 10 then 1021 else if n < 20 then 1022 else if n < 40 then 1023
    else if n < 80 then 1024 else if n < 160 then 1025 else 1026
  if n = 0 then 0 else e*hidden + (n*2^(1074-e)+5)/10

-- Count words below and above the center. At a power of two the lower
-- endpoint still uses the preceding spacing; the upper one does not.
private def below (n : Nat) :=
  if n = 0 then 0
  else if n < 16 then if n == 3 || n == 6 || n == 7 || n == 12 then 1 else 2
  else if n ≤ 20 then if n = 20 then 4 else 3
  else if n ≤ 40 then let i := n-21; (2*i+28+5*((2*i+1)%3))/15
  else if n ≤ 80 then (2*(n-41)+14)/5
  else if n ≤ 160 then (n-81+48)/5
  else let i := n-161; (i+130-5*(i%2))/10

private def above (n : Nat) :=
  if n = 0 || n = 300 then 0
  else if n < 5 then if n = 3 then 5 else 6
  else if n < 10 then 4+(2*(n-5)+2)/3
  else if n < 20 then (2*(n-10)+22)/5
  else if n < 40 then (n-20+22)/5
  else if n = 40 then 4
  else if n < 80 then let i := n-41; (4*i+60+5*(i%3))/15
  else if n = 80 then 7
  else if n < 160 then let i := n-81; (2*i+108+5*((2*i)%3))/15
  else if n = 160 then 9
  else (2*(n-161)+49)/5

private def low (n : Nat) := center n - below n
private def high (n : Nat) := center n + above n
private def value (b : Nat) :=
  if b/hidden == 0 then b%hidden else (hidden+b%hidden)*2^(b/hidden-1)

-- An arbitrary segment phase, even one crossing the next frame boundary.
private def shortest (d : Nat) := value (center d -
  (if d == 1 || d == 2 || d == 4 || d == 5 then 2 else if d = 7 then 0 else 1))
private def longest (d : Nat) := value (center d +
  (if d = 1 then 6 else if d == 2 || d == 4 then 2 else if d == 8 || d == 10 then 0 else 1))

-- Midpoints are included precisely when the endpoint has an even word.
private def first (n : Nat) :=
  let b := low n
  (value (b-1)+value b)/2 + b%2
private def last (n : Nat) :=
  let b := high n
  (value (b+1)+value b)/2 - b%2

private def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

private theorem at_index {f : Nat → Bool} {i m : Nat} (check : every f m) (lt : i < m) : f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [every,Bool.and_eq_true] at check
    by_cases eq : i = m
    · exact eq.symm ▸ check.1
    · exact ih check.2 (by omega)

section
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem cuts : every (fun i => let n := i+1
    decide (0 < value (low n) ∧
    ↑(value (low n)) ≤ (round (first n) 1).units ∧
    (round (last n) 1).units ≤ ↑(value (high n)))) 300 := by decide

private def valid (n j : Nat) :=
  let d := j+1
  Nat.ble 301 (n+d) || (Nat.ble (first (n+d)) (value (low n)+shortest d) &&
    (Nat.ble 300 (n+d) || Nat.ble (value (high n)+longest d) (last (n+d))))

private theorem advance : every (fun n => every (valid n) 10) 300 := by decide

end

private theorem segment (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0) :
    ↑(shortest (d.val+1)) ≤ (duration s d).units ∧
    (duration s d).units ≤ ↑(longest (d.val+1)) := by
  have grid : ∀ i j : Fin 10,
      let dt := frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50
      ↑(shortest (j.val+1)) ≤ dt.units ∧ dt.units ≤ ↑(longest (j.val+1)) := by decide
  obtain ⟨i,eq⟩ := TimerPrecision.onGrid s d aligned
  rw [eq];exact grid i d

def Fits (x : Scalar) (n : Nat) :=
  ↑(value (low n)) ≤ x.units ∧ x.units ≤ ↑(value (high n)) ∧ (n = 0 → x = 0)

instance (x : Scalar) (n : Nat) : Decidable (Fits x n) := by unfold Fits;infer_instance

theorem start : Fits 0 0 := by decide

variable {x y : Scalar} {n m elapsed : Nat} {safe other : Fin 8}

theorem add (h : Fits x n) (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0)
    (limit : n+d.val+1 ≤ 300) (stay : (x+duration s d).units ≤ 30*(scale:Int)) :
    Fits (x+duration s d) (n+d.val+1) := by
  have row := at_index advance (i:=n) (by omega)
  have step := at_index (f:=valid n) row d.isLt
  simp only [valid,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,← Nat.add_assoc] at step
  obtain ⟨a,b⟩ := step.resolve_left (Nat.not_le_of_lt (Nat.lt_succ_of_le limit))
  have guard := at_index cuts (i:=n+d.val) (by omega)
  simp only [decide_eq_true_eq] at guard
  obtain ⟨_,fromLo,fromHi⟩ := guard
  obtain ⟨lo,hi,_⟩ := h
  obtain ⟨short,long⟩ := segment s d aligned
  have lower : ↑(first (n+d.val+1)) ≤ x.units + (duration s d).units := by
    have le := Int.ofNat_le.mpr a
    rw [Int.ofNat_add] at le
    exact Int.le_trans le (Int.add_le_add lo short)
  have pos : 0 ≤ x.units + (duration s d).units := by omega
  refine ⟨Int.le_trans fromLo (Dominance.round_le (Int.ofNat_nonneg _) lower (by decide)),?_,
    by omega⟩
  rcases b with endTime|b
  · rw [Nat.le_antisymm limit endTime]
    exact Int.le_trans stay (by decide)
  · have upper : x.units + (duration s d).units ≤ ↑(last (n+d.val+1)) := by
      have le := Int.ofNat_le.mpr b
      rw [Int.ofNat_add] at le
      exact Int.le_trans (Int.add_le_add hi long) le
    exact Int.le_trans (Dominance.round_le pos upper (by decide)) fromHi

-- The unsigned decode is strictly increasing, including binade carries.
private theorem increasing {a b : Nat} (lt : a < b) : value a < value b := by
  have rem := Nat.mod_lt a (by decide : 0 < hidden)
  by_cases same : a/hidden = b/hidden
  · have r : a%hidden < b%hidden := by simp only [hidden,Nat.reducePow] at same ⊢;omega
    unfold value;rw [same];split
    · exact r
    · exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left r _) (Nat.pow_pos (by decide))
  have e : a/hidden < b/hidden := by simp only [hidden,Nat.reducePow] at same ⊢;omega
  have nz : b/hidden ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) e)
  simp only [value,(beq_eq_false_iff_ne ..).mpr nz,Bool.false_eq_true,if_false]
  split
  · exact Nat.lt_of_lt_of_le (by omega : a%hidden < hidden+b%hidden)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · rename_i nonzero
    have pow : 2*2^(a/hidden-1) ≤ 2^(b/hidden-1) := by
      rw [Nat.mul_comm,← Nat.pow_succ]
      have := Nat.pos_of_ne_zero (show a/hidden ≠ 0 by simpa using nonzero)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left (hidden+b%hidden) pow)
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

private theorem words (h : Fits x n) (cap : n ≤ 300) : low n ≤ x.bits.val ∧ x.bits.val ≤ high n := by
  cases n with
  | zero => rw [h.2.2 rfl];decide
  | succ i =>
    have guard := at_index cuts (i:=i) (by omega)
    simp only [decide_eq_true_eq] at guard
    have pos : 0 < x.units := by have := guard.1;have := h.1;omega
    have small : x.bits.val < sign := by
      simp only [units,Int.ofNat_eq_coe] at pos
      split at pos
      · assumption
      · omega
    have eq : x.units = ↑(value x.bits.val) := by
      simp only [units,small,if_true,Nat.mod_eq_of_lt small,Nat.shiftLeft_eq,value];rfl
    obtain ⟨lo,hi,_⟩ := h
    rw [eq,Int.ofNat_le] at lo hi
    exact ⟨Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (increasing lt) lo),
      Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (increasing lt) hi)⟩

-- Concatenate unequal beat bands. While safe is nonzero, only the
-- first 61 bands can occur; even eight such copies fit in one lane.
private def span (n : Nat) := below n + above n + 1

def index (x : Scalar) (n : Nat) := Space.offset span n + (x.bits.val-low n)

private theorem inside (h : Fits x n) (cap : n ≤ 300) :
    x.bits.val-low n < span n := by
  have hi := (words h cap).2
  unfold high at hi
  unfold low span;omega

def stride (elapsed : Nat) := Space.offset span (min elapsed 300+1)

theorem stride_mono {a b : Nat} (le : a ≤ b) : stride a ≤ stride b :=
  Space.offset_mono (by omega)

theorem index_lt (h : Fits x n) (age : n ≤ elapsed) (cap : n ≤ 300) :
    index x n < stride elapsed :=
  Space.before (by omega) (inside h cap)

def width := 11597

def code (elapsed : Nat) (safe : Fin 8) (x : Scalar) (n : Nat) :=
  safe.val*stride elapsed + index x n

set_option maxRecDepth 4096 in
theorem bound (h : Fits x n) (age : n ≤ elapsed) (cap : n ≤ 300)
    (guard : 0 < safe.val → elapsed + safe.val*10 ≤ 70) :
    code elapsed safe x n < width := by
  have fits := index_lt h age cap
  unfold code
  by_cases z : safe.val = 0
  · rw [z,Nat.zero_mul,Nat.zero_add]
    have all := Space.before (show n < 301 by omega) (inside h cap)
    exact Nat.lt_of_lt_of_le all (by decide)
  · have short := guard (by omega)
    apply Nat.lt_of_lt_of_le (Space.pair_lt safe.isLt fits)
    have bounded : stride elapsed ≤ Space.offset span 61 :=
      Space.offset_mono (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left 8 bounded) (by decide)

theorem index_inj (a : Fits x n) (cap : n ≤ 300) (b : Fits y m) (cap' : m ≤ 300)
    (key : index x n = index y m) : x = y := by
  obtain ⟨count,residue⟩ := Space.same_block (inside a cap) (inside b cap') key
  subst m
  have left := (words a cap).1
  have right := (words b cap').1
  have bits : x.bits = y.bits := by
    apply Fin.ext;omega
  exact congrArg Scalar.mk bits

theorem injective (a : Fits x n) (age : n ≤ elapsed) (cap : n ≤ 300)
    (b : Fits y m) (age' : m ≤ elapsed) (cap' : m ≤ 300)
    (eq : code elapsed safe x n = code elapsed other y m) : safe = other ∧ x = y := by
  obtain ⟨same,key⟩ := Space.pair_inj (index_lt a age cap) (index_lt b age' cap') eq
  exact ⟨Fin.ext same,index_inj a cap b cap' key⟩

end FirstLock.ResetClock
