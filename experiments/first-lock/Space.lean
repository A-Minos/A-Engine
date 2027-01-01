import Search

namespace FirstLock.Space
variable {A B : Type}

def values : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (values n).map Fin.succ

theorem mem_values {n : Nat} (s : Fin n) : s ∈ values n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ s.isLt)
  | succ n ih =>
    obtain ⟨k,h⟩ := s
    rw [values]
    cases k with
    | zero => exact List.mem_cons_self ..
    | succ k => exact List.mem_cons.mpr (.inr (List.mem_map_of_mem Fin.succ (ih ⟨k,by omega⟩)))

def fin (n) : Space (Fin n) := by
  refine ⟨n,values n,?_,mem_values⟩
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [values,List.length_cons,List.length_map];omega

def bool : Space Bool := ⟨2, ⟨[true,false], by decide, by decide⟩⟩

def image (a : Space A) (f : A → B) (onto : ∀ b, ∃ x, f x = b) : Space B := by
  refine ⟨a.count, ?_⟩
  obtain ⟨xs,len,mem⟩ := a.cover
  refine ⟨xs.map f, by rwa [List.length_map], ?_⟩
  intro b
  obtain ⟨x,hx⟩ := onto b
  exact List.mem_map.mpr ⟨x,mem x,hx⟩

private def pairs (ys : List B) : List A → List (A × B)
  | [] => []
  | x :: xs => ys.map (fun y => (x,y)) ++ pairs ys xs

private theorem pairs_length (xs : List A) (ys : List B) :
    (pairs ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x t ih => rw [pairs, List.length_append, List.length_map, ih, List.length_cons,
                        Nat.succ_mul, Nat.add_comm]

private theorem mem_pairs (xs : List A) (ys : List B) {x y} (hx : x ∈ xs) (hy : y ∈ ys) :
    (x,y) ∈ pairs ys xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil _ hx)
  | cons z t ih =>
    rw [pairs]
    rcases List.mem_cons.mp hx with rfl|h
    · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ hy)
    · exact List.mem_append_of_mem_right _ (ih h)

def prod (a : Space A) (b : Space B) : Space (A × B) := by
  refine ⟨a.count * b.count, ?_⟩
  obtain ⟨xs,lx,hx⟩ := a.cover
  obtain ⟨ys,ly,hy⟩ := b.cover
  exact ⟨pairs ys xs, by rw [pairs_length]; exact Nat.mul_le_mul lx ly,
    fun ⟨x,y⟩ => mem_pairs xs ys (hx x) (hy y)⟩

-- Mixed-radix counts for the reachable subset. A code is required to be
-- injective only among the states admitted by the current query.
theorem pair_lt {i j m n : Nat} (x : i < m) (y : j < n) : i*n+j < m*n := by
  have := Nat.mul_le_mul_right n x
  rw [Nat.succ_mul] at this;omega

theorem pair_inj {i j k l n : Nat} (a : k < n) (b : l < n)
    (eq : i*n+k = j*n+l) : i = j ∧ k = l := by
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have := pair_lt lt a;omega
  · subst i;omega
  · have := pair_lt gt b;omega

-- Delete the image of 0, shifting each larger code down one slot.
private theorem le_of_injection {m n : Nat} (f : Fin m → Nat)
    (bound : ∀ i, f i < n) (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have head := bound 0
    have diff (i : Fin m) : f i.succ ≠ f 0 := fun eq => Fin.succ_ne_zero i (inj _ _ eq)
    let g (i : Fin m) := if f i.succ < f 0 then f i.succ else f i.succ-1
    have smaller (i : Fin m) : g i < n-1 := by
      have := bound i.succ
      have := diff i
      dsimp only [g];split <;> omega
    have injective (i j : Fin m) (eq : g i = g j) : i = j := by
      apply Fin.succ_inj.mp
      apply inj
      have := diff i
      have := diff j
      dsimp only [g] at eq
      split at eq <;> split at eq <;> omega
    have := ih g smaller injective
    omega

theorem length_of_injection {N : Nat} (xs : List A) (code : A → Nat)
    (bound : ∀ x ∈ xs, code x < N)
    (inj : ∀ i j : Fin xs.length, code (xs.get i) = code (xs.get j) → i = j) :
    xs.length ≤ N :=
  le_of_injection (fun i => code (xs.get i)) (fun i => bound _ (List.get_mem xs i.val i.isLt)) inj

end FirstLock.Space
