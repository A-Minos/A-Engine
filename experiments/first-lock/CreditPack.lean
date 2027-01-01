import CreditPath

/- Six-bit parallel operations in Credits. Work in Nat, exposing the
   bounds and subtrahend order so that no wraparound is assumed. -/
namespace FirstLock.CreditGrid.Packed

variable {x y i : Nat} {f g : Lanes}

def digit (x i : Nat) := (x >>> (6*i)) % 2^6

structure Word (x : Nat) (f : Lanes) : Prop where
  bound : x < 2^120
  get : ∀ i, i < 20 → digit x i = f i

def Clean (f : Lanes) := ∀ i, i < 20 → f i < 32 ∧ (f i = 0 ∨ f i%2 = 1)

theorem Word.read (a : Word x f) (clean : Clean f) (small : i < 20) : lane x i = f i := by
  have eq : lane x i = (x >>> (6*i)) % 2^5 := by
    apply Nat.eq_of_testBit_eq;intro j
    rw [lane,Nat.testBit_and,show 31 = 2^5-1 by decide,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,Bool.and_comm]
  have h := a.get i small
  have fit := (clean i small).1
  rw [eq];simp only [digit,Nat.reducePow] at h ⊢;omega

private theorem Word.bit (a : Word x f) (small : i < 20) {j : Nat} (lo : j < 6) :
    (f i).testBit j = x.testBit (6*i+j) := by
  rw [←a.get i small,digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [lo]

private theorem Word.or (a : Word x f) (b : Word y g) :
    Word (x ||| y) (fun i => f i ||| g i) := by
  refine ⟨Nat.or_lt_two_pow a.bound b.bound,fun i h => ?_⟩
  rw [←a.get i h,←b.get i h]
  apply Nat.eq_of_testBit_eq;intro j
  simp only [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_or]
  by_cases fit : j < 6 <;> simp [fit]

private theorem Word.and (a : Word x f) (b : Word y g) :
    Word (x &&& y) (fun i => f i &&& g i) := by
  refine ⟨Nat.and_lt_two_pow _ b.bound,fun i h => ?_⟩
  rw [←a.get i h,←b.get i h]
  apply Nat.eq_of_testBit_eq;intro j
  simp only [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  by_cases fit : j < 6 <;> simp [fit]

private theorem Word.xor (a : Word x f) (b : Word y g) :
    Word (x ^^^ y) (fun i => f i ^^^ g i) := by
  refine ⟨Nat.xor_lt_two_pow a.bound b.bound,fun i h => ?_⟩
  rw [←a.get i h,←b.get i h]
  apply Nat.eq_of_testBit_eq;intro j
  simp only [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor]
  by_cases fit : j < 6 <;> simp [fit]

private theorem Word.map (a : Word x f) (eq : ∀ i, i < 20 → f i = g i) : Word x g :=
  ⟨a.bound,fun i h => (a.get i h).trans (eq i h)⟩

-- Rule out both an inter-field borrow and a borrow out of the word.
theorem subtract (a : Word x f) (b : Word y g) (le : ∀ i, i < 20 → g i ≤ f i) :
    y ≤ x ∧ Word (x-y) (fun i => f i-g i) := by
  have order (i : Nat) (fit : i < 20) : digit y i ≤ digit x i := by
    rw [a.get i fit,b.get i fit];exact le i fit
  have hi (i : Nat) (fit : i ≤ 20) : y >>> (6*i) ≤ x >>> (6*i) := by
    suffices ∀ n : Nat, n+i = 20 → y >>> (6*i) ≤ x >>> (6*i) from this (20-i) (by omega)
    intro n
    induction n generalizing i with
    | zero =>
      intro e
      rw [show i = 20 by omega,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b.bound]
      exact Nat.zero_le _
    | succ n ih =>
      intro e
      have upper := ih (i+1) (by omega) (by omega)
      have lower := order i (by omega)
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_add] at upper
      simp only [digit,Nat.shiftRight_eq_div_pow,Nat.reducePow] at upper lower ⊢;omega
  have shift (i : Nat) (fit : i ≤ 20) :
      (x-y) >>> (6*i) = (x >>> (6*i))-(y >>> (6*i)) := by
    induction i with
    | zero => simp only [Nat.mul_zero,Nat.shiftRight_zero]
    | succ i ih =>
      have lower := order i fit
      rw [Nat.mul_succ,Nat.shiftRight_add,ih (by omega),Nat.shiftRight_add,Nat.shiftRight_add]
      simp only [digit,Nat.shiftRight_eq_div_pow,Nat.reducePow] at lower ⊢;omega
  have size := hi 0 (by decide)
  simp only [Nat.mul_zero,Nat.shiftRight_zero] at size
  refine ⟨size,Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound,fun i fit => ?_⟩
  rw [←a.get i fit,←b.get i fit,digit,shift i (by omega)]
  have lower := order i fit
  have upper := hi i (by omega)
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.reducePow] at upper lower ⊢;omega

private theorem Word.guard (a : Word x f) (flags : ∀ i, i < 20 → f i = 0 ∨ f i = 32) :
    Word (x >>> 4) (fun i => f i/16) ∧ Word (x >>> 5) (fun i => f i/32) := by
  have bound := a.bound
  have next (i : Nat) (h : i < 20) : digit x (i+1) = 0 ∨ digit x (i+1) = 32 := by
    by_cases end' : i+1 < 20
    · rw [a.get _ end'];exact flags _ end'
    · rw [show i+1 = 20 by omega,digit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt a.bound]
      exact .inl rfl
  constructor <;> refine ⟨?_,fun i h => ?_⟩
  · simp only [Nat.shiftRight_eq_div_pow,Nat.reducePow] at bound ⊢;omega
  · have zero := next i h
    rw [←a.get i h,digit,←Nat.shiftRight_add,Nat.add_comm,Nat.shiftRight_add]
    simp only [digit,Nat.mul_succ,Nat.shiftRight_add] at zero
    simp only [digit,Nat.shiftRight_eq_div_pow,Nat.reducePow] at zero ⊢
    omega
  · simp only [Nat.shiftRight_eq_div_pow,Nat.reducePow] at bound ⊢;omega
  · have zero := next i h
    rw [←a.get i h,digit,←Nat.shiftRight_add,Nat.add_comm,Nat.shiftRight_add]
    simp only [digit,Nat.mul_succ,Nat.shiftRight_add] at zero
    simp only [digit,Nat.shiftRight_eq_div_pow,Nat.reducePow] at zero ⊢
    omega

def one : Nat := (2^120-1)/(2^6-1)
def top : Nat := one <<< 5

private theorem units : Word one (fun _ => 1) ∧ Word (3*one) (fun _ => 3) ∧ Word top (fun _ => 32) := by
  have h : ∀ i : Fin 20, digit one i.val = 1 ∧ digit (3*one) i.val = 3 ∧ digit top i.val = 32 := by decide
  exact ⟨⟨by decide,fun i l => (h ⟨i,l⟩).1⟩,⟨by decide,fun i l => (h ⟨i,l⟩).2.1⟩,
    ⟨by decide,fun i l => (h ⟨i,l⟩).2.2⟩⟩

def spare (x : Nat) := ((x ||| top)-3*one) &&& top

def inputs (x : Nat) :=
  (x-(spare x >>> 4), x &&& (spare x-(spare x >>> 5)))

private def flag (a : Nat) := ((a ||| 32)-3) &&& 32

private theorem step : ∀ a : Fin 32,
    3 ≤ (a.val ||| 32) ∧ (flag a.val = 0 ∨ flag a.val = 32) ∧
    flag a.val/16 ≤ a.val ∧ a.val-flag a.val/16 = tap a.val ∧
    a.val &&& (flag a.val-flag a.val/32) = overrun a.val := by decide

theorem inputs_exact (a : Word x f) (clean : Clean f) :
    3*one ≤ x ||| top ∧ spare x >>> 4 ≤ x ∧ spare x >>> 5 ≤ spare x ∧
    Word (inputs x).1 (tap ∘ f) ∧ Word (inputs x).2 (overrun ∘ f) := by
  have facts (i : Nat) (h : i < 20) := step ⟨f i,(clean i h).1⟩
  obtain ⟨safe,diff⟩ := subtract (a.or units.2.2) units.2.1 (fun i h => (facts i h).1)
  have high : Word (spare x) (flag ∘ f) := diff.and units.2.2
  obtain ⟨two,single⟩ := high.guard (fun i h => (facts i h).2.1)
  obtain ⟨ok,paid⟩ := subtract a two (fun i h => (facts i h).2.2.1)
  obtain ⟨le,mask⟩ := subtract high single (by intro i _;omega)
  exact ⟨safe,ok,le,paid.map (fun i h => (facts i h).2.2.2.1),
    (a.and mask).map (fun i h => (facts i h).2.2.2.2)⟩

def improved (x y : Nat) := ((y ||| top)-x-one) &&& top

def select (x y : Nat) :=
  let mask := improved x y-(improved x y >>> 5)
  x ^^^ ((y ^^^ x) &&& mask)

private def better (a b : Nat) := ((b ||| 32)-a-1) &&& 32

set_option maxHeartbeats 1500000 in
private theorem compare : ∀ a b : Fin 32,
    a.val < (b.val ||| 32) ∧ (better a.val b.val = 0 ∨ better a.val b.val = 32) ∧
    (better a.val b.val = 0 ↔ b.val ≤ a.val) ∧
    a.val ^^^ ((b.val ^^^ a.val) &&& (better a.val b.val-better a.val b.val/32)) = max a.val b.val := by
  decide

private theorem zero (a : Word x f) : x = 0 ↔ ∀ i, i < 20 → f i = 0 := by
  constructor
  · intro eq i h
    rw [←a.get i h,eq,digit,Nat.shiftRight_eq_div_pow,Nat.zero_div]
  · intro h
    have z : Word 0 (fun _ => 0) := by
      refine ⟨by decide,fun i _ => ?_⟩
      rw [digit,Nat.shiftRight_eq_div_pow,Nat.zero_div]
    exact Nat.eq_zero_of_le_zero (subtract z a (fun i l => Nat.le_of_eq (h i l))).1

theorem select_exact (a : Word x f) (b : Word y g) (old : Clean f) (new : Clean g) :
    x ≤ y ||| top ∧ one ≤ (y ||| top)-x ∧ improved x y >>> 5 ≤ improved x y ∧
    (improved x y = 0 ↔ ∀ i, i < 20 → g i ≤ f i) ∧ Word (select x y) (merge f g) := by
  have facts (i : Nat) (h : i < 20) := compare ⟨f i,(old i h).1⟩ ⟨g i,(new i h).1⟩
  obtain ⟨safe,diff⟩ := subtract (b.or units.2.2) a (fun i h => Nat.le_of_lt (facts i h).1)
  obtain ⟨ok,above⟩ := subtract diff units.1 (by
    intro i h;have lt : f i < g i ||| 32 := (facts i h).1;omega)
  have high : Word (improved x y) (fun i => better (f i) (g i)) := above.and units.2.2
  have single := (high.guard (fun i h => (facts i h).2.1)).2
  obtain ⟨le,mask⟩ := subtract high single (by intro i _;omega)
  refine ⟨safe,ok,le,?_,(a.xor ((b.xor a).and mask)).map (fun i h => (facts i h).2.2.2)⟩
  rw [zero high]
  exact ⟨fun none i h => (facts i h).2.2.1.mp (none i h),
    fun all i h => (facts i h).2.2.1.mpr (all i h)⟩

-- Rust complements all 128 bits. Both operands are at most 120 bits;
-- the first fast path is exactly bit inclusion.
def subset (x y : Nat) := x &&& (y ^^^ (2^128-1)) = 0

private theorem included (a : Word x f) : subset x y ↔ y ||| x = y := by
  have high (i : Nat) (h : ¬ i < 128) : x.testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.bound
      (Nat.pow_le_pow_right (by decide) (by omega : 120 ≤ i)))
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq;intro i
    have bit := congrArg (fun z : Nat => z.testBit i) sub
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at bit
    rw [Nat.testBit_or]
    by_cases h : i < 128
    · cases e : x.testBit i <;> cases e' : y.testBit i <;> simp [h,e,e'] at bit ⊢
    · simp [high i h]
  · intro eq
    apply Nat.eq_of_testBit_eq;intro i
    have bit := congrArg (fun z : Nat => z.testBit i) eq
    simp only [Nat.testBit_or] at bit
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    by_cases h : i < 128
    · cases e : x.testBit i <;> cases e' : y.testBit i <;> simp [h,e,e'] at bit ⊢
    · simp [high i h]

private theorem Word.eq (a : Word x f) (b : Word y g) :
    x = y ↔ ∀ i, i < 20 → f i = g i := by
  constructor
  · intro eq i h;rw [←a.get i h,←b.get i h,eq]
  · intro h
    exact Nat.le_antisymm (subtract b a (fun i l => Nat.le_of_eq (h i l))).1
      (subtract a b (fun i l => Nat.le_of_eq (h i l).symm)).1

private theorem no_change (a : Word x f) (b : Word y g) (old : Clean f) (new : Clean g)
    (sub : subset y x) : ∀ i, i < 20 → g i ≤ f i := by
  have part := ((a.or b).eq a).mp ((included b).mp sub)
  have lemma' : ∀ k l : Fin 32, k.val ||| l.val = k.val → l.val ≤ k.val := by decide
  exact fun i h => lemma' ⟨f i,(old i h).1⟩ ⟨g i,(new i h).1⟩ (part i h)

private theorem saturated (a : Word x f) (b : Word y g) (old : Clean f) (new : Clean g)
    (sub : subset y one) : Word (x ||| y) (merge f g) := by
  have part := ((units.1.or b).eq units.1).mp ((included b).mp sub)
  have lemma' : ∀ k l : Fin 32, (k.val = 0 ∨ k.val%2 = 1) → 1 ||| l.val = 1 →
      k.val ||| l.val = max k.val l.val := by decide
  exact (a.or b).map (fun i h =>
    lemma' ⟨f i,(old i h).1⟩ ⟨g i,(new i h).1⟩ (old i h).2 (part i h))

def update (x y : Nat) : Nat × Bool :=
  if y &&& (x ^^^ (2^128-1)) = 0 then (x,false)
  else if y &&& (one ^^^ (2^128-1)) = 0 then (x ||| y,true)
  else if improved x y = 0 then (x,false) else (select x y,true)

-- Exact value and queue wakeup, including both fast paths.
theorem merge_exact (a : Word x f) (b : Word y g) (old : Clean f) (new : Clean g) :
    Word (update x y).1 (merge f g) ∧
    ((update x y).2 = false ↔ ∀ i, i < 20 → g i ≤ f i) := by
  have stable (h : ∀ i, i < 20 → g i ≤ f i) : Word x (merge f g) :=
    a.map (fun i l => (Nat.max_eq_left (h i l)).symm)
  unfold update;split
  · rename_i sub
    have le := no_change a b old new sub
    exact ⟨stable le,iff_of_true rfl le⟩
  rename_i changed
  split
  · rename_i sub
    have packed := saturated a b old new sub
    refine ⟨packed,iff_of_false (by decide) (fun le => ?_)⟩
    apply changed
    exact (included b).mpr ((packed.eq (stable le)).mpr (fun _ _ => rfl))
  obtain ⟨_,_,_,iff,packed⟩ := select_exact a b old new
  split
  · rename_i none
    exact ⟨stable (iff.mp none),iff_of_true rfl (iff.mp none)⟩
  · rename_i more
    exact ⟨packed,iff_of_false (by decide) (mt iff.mpr more)⟩

theorem clean_inputs (h : Clean f) : Clean (tap ∘ f) ∧ Clean (overrun ∘ f) := by
  constructor <;> intro i small <;> have ok := h i small <;>
    simp only [Function.comp_apply,tap,overrun] <;> split <;> omega

theorem clean_merge (a : Clean f) (b : Clean g) : Clean (merge f g) := by
  intro i small
  have l := a i small
  have r := b i small
  unfold merge;omega

private theorem digit_eq {m : Nat} (size : m < 32)
    (bits : ∀ j, j < 6 → (digit x i).testBit j = m.testBit j) : digit x i = m := by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases small : j < 6
  · exact bits j small
  · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j)
    have right := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show m < 2^6 by omega) high)
    rw [digit,Nat.testBit_mod_two_pow,right]
    simp [small]

private theorem single {pos value : Nat} (small : pos < 20) (fit : value < 32)
    (code : value = 0 ∨ value%2 = 1) :
    let f := fun i => if i = pos then value else 0
    Word (value <<< (6*pos)) f ∧ Clean f := by
  have bound : value <<< (6*pos) < 2^120 := by
    rw [Nat.shiftLeft_eq]
    have high := Nat.mul_lt_mul_of_pos_right (show value < 2^6 by omega)
      (Nat.pow_pos (n:=6*pos) (by decide : 0 < 2))
    rw [←Nat.pow_add] at high
    exact Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only
  refine ⟨⟨bound,?_⟩,?_⟩
  · intro i _
    apply digit_eq (by split <;> omega)
    intro j h
    rw [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy i pos with below|eq|above
    · simp [h,show i ≠ pos by omega,show ¬6*i+j ≥ 6*pos by omega]
    · simp [h,eq,show 6*pos+j ≥ 6*pos by omega,show 6*pos+j-6*pos = j by omega]
    · have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show value < 2^6 by omega)
        (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ 6*i+j-6*pos)))
      simp [zero,show i ≠ pos by omega]
  · intro i _;dsimp only;split <;> omega

theorem seed_exact (b : Body) : Word (credit b <<< (6*band b)) (seed b) ∧ Clean (seed b) :=
  single (band_lt b) (by unfold credit;omega) (by unfold credit;omega)

def kick (x : Nat) := best (lane x) 20 <<< (6*2)

theorem kick_exact (a : Word x f) (clean : Clean f) :
    Word (kick x) (afterKick f) ∧ Clean (afterKick f) := by
  have read (n : Nat) (h : n ≤ 20) : best (lane x) n = best f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [best,best,ih (by omega),a.read clean h]
  have value : best f 20 < 32 ∧ (best f 20 = 0 ∨ best f 20%2 = 1) := by
    by_cases empty : best f 20 = 0
    · rw [empty];decide
    · obtain ⟨i,small,eq⟩ := best_source f (Nat.pos_of_ne_zero empty)
      rw [←eq];exact clean i small
  rw [kick,read 20 (by decide)]
  exact single (by decide : 2 < 20) value.1 value.2

def left (x j : Nat) := ((x <<< (j*6)) % 2^128) &&& (2^120-1)
def right (x j : Nat) := x >>> (j*6)

def plain (f : Lanes) (j : Nat) : Lanes := fun i => if j ≤ i then f (i-j) else 0
def carry (f : Lanes) (j : Nat) : Lanes := fun i => if j+i < 20 then f (j+i) else 0

theorem left_exact (a : Word x f) (clean : Clean f) (j : Nat) :
    Word (left x j) (plain f j) ∧ Clean (plain f j) := by
  have valid : Clean (plain f j) := by
    intro i h;unfold plain;split
    · exact clean _ (by omega)
    · decide
  refine ⟨⟨Nat.and_lt_two_pow _ (by decide),?_⟩,valid⟩
  intro i h
  apply digit_eq (valid _ h).1
  intro k l
  rw [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,left,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  unfold plain;split
  · rename_i ge
    rw [a.bit (by omega : i-j < 20) l,show 6*(i-j)+k = 6*i+k-j*6 by omega]
    simp [l,show 6*i+k < 120 by omega,show 6*i+k < 128 by omega,show 6*i+k ≥ j*6 by omega]
  · simp [show ¬6*i+k ≥ j*6 by omega]

-- Both the carry and the final support offer are right shifts by a
-- whole number of fields. A shift of 120 bits is legal in u128.
theorem right_exact (a : Word x f) (clean : Clean f) (j : Nat) :
    Word (right x j) (carry f j) ∧ Clean (carry f j) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [right,Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound
  · intro i _
    rw [right,digit,←Nat.shiftRight_add,show j*6+6*i = 6*(j+i) by omega]
    unfold carry;split
    · rename_i small;exact a.get _ small
    · have high := Nat.lt_of_lt_of_le a.bound
        (Nat.pow_le_pow_right (by decide) (by omega : 120 ≤ 6*(j+i)))
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt high]
  · intro i _;unfold carry;split
    · exact clean _ ‹_›
    · decide

theorem shift_exact {w : World} {b c : Body} {amount : Nat}
    (a : Word x f) (clean : Clean f) (move : Shift w b c amount) :
    let bits := amount%20*6
    ((OrbitEntry.rows b c).toNat = amount/20 ∧ lane (left x (amount%20)) (band c) = f (band b)) ∨
    ((OrbitEntry.rows b c).toNat = amount/20+1 ∧ lane (x >>> (120-bits)) (band c) = f (band b)) := by
  have low := band_lt b
  dsimp only
  rcases move.lanes with ⟨_,row,eq⟩|⟨_,row,eq,_⟩
  · obtain ⟨word,ok⟩ := left_exact a clean (amount%20)
    refine .inl ⟨row,?_⟩
    rw [word.read ok (band_lt c),plain,if_pos (by omega),show band c-amount%20 = band b by omega]
  · obtain ⟨word,ok⟩ := right_exact a clean (20-amount%20)
    refine .inr ⟨row,?_⟩
    rw [show x >>> (120-amount%20*6) = right x (20-amount%20) by unfold right;congr 1;omega,
      word.read ok (band_lt c),carry,if_pos (by omega),show 20-amount%20+band c = band b by omega]

-- Compose the physical support result with the actual right shift
-- and merge, including the wakeup when this band was missing.
theorem support_offer {w : World} {b c : Body} {distance : Scalar} {n v budget t span : Nat}
    (src : Word x f) (dst : Word y g) (clean : Clean f) (old : Clean g)
    (seen : credit b ≤ f (band b)) (seg : Segment w b c distance (n*v) budget)
    (floor : gap w c = 0)
    (full : distance.units ≤ (gap w b:Int)*Scalar.scale ∨ b.resets.val = 15)
    (positive : 0 < v) (later : t < n) (fits : n ≤ span) :
    let room := gap w b*20
    let value := x >>> ((room-n*v)*6)
    let out := update y value
    n ∈ extensions room v t (min span (room/v)) ∧ value ≠ 0 ∧
      credit c ≤ lane out.1 (band c) ∧ (g (band c) < credit c → out.2 = true) := by
  obtain ⟨_,_,_,mem,eq⟩ := seg.support floor full positive later fits
  let deficit := gap w b*20-n*v
  obtain ⟨offer,ok⟩ := right_exact src clean deficit
  have kept : credit c = credit b := by rw [credit,credit,seg.kept.2.1]
  have pay : credit c ≤ carry f deficit (band c) := by
    rw [kept,←offer.read ok (band_lt c),right,eq x,src.read clean (band_lt b)];exact seen
  have active : right x deficit ≠ 0 := by
    intro empty
    have missing := (zero offer).mp empty _ (band_lt c)
    unfold credit at pay;omega
  obtain ⟨out,wake⟩ := merge_exact dst offer old ok
  refine ⟨mem,active,?_,?_⟩
  · change credit c ≤ lane (update y (right x deficit)).1 (band c)
    rw [out.read (clean_merge old ok) (band_lt c)]
    exact Nat.le_trans pay (Nat.le_max_right ..)
  · intro missing
    change (update y (right x deficit)).2 = true
    cases no : (update y (right x deficit)).2
    · have le := wake.mp no _ (band_lt c);omega
    · rfl

end FirstLock.CreditGrid.Packed
