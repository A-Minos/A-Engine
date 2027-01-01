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

end FirstLock.Space
