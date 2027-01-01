import Space

namespace FirstLock.Space

-- Adjacent blocks can have different widths, including empty blocks.
def offset (size : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offset size i + size i

theorem offset_mono {size : Nat → Nat} {i j : Nat} (le : i ≤ j) :
    offset size i ≤ offset size j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [offset];exact Nat.le_trans ih (Nat.le_add_right ..)

theorem before {size : Nat → Nat} {i j k : Nat} (lt : i < j) (room : k < size i) :
    offset size i + k < offset size j :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left room _) (offset_mono lt)

theorem same_block {size : Nat → Nat} {i j k l : Nat}
    (a : k < size i) (b : l < size j) (e : offset size i + k = offset size j + l) :
    i = j ∧ k = l := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := before lt a;omega
  · subst i;omega
  · have := before gt b;omega

end FirstLock.Space
