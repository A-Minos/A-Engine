import Handling

namespace FirstLock

-- For a snapshot between replay cuts, the first input can be at *any*
-- remaining cut in the frame. Advance to that cut with the original keys
-- held. Once a frame ends, later choices belong to the aligned problem.
def openings (s : State) : List (List Action) :=
  if s.now.val % 5 == 0 then [[]] else
    ([0,1,2,3,4,5,6,7,8,9] : List (Fin 10)).filterMap fun d =>
      if legalCut s d then some [.wait d] else none

def after (w : World) (p : Game) (init : List Action) : Game :=
  init.foldl (raw (motion w) (repeatController w)) p

def Allowed (w : World) (p : Game) (z : Target) (l : List Action) (t : Nat) : Prop :=
  ∃ init ∈ openings p.1, ∃ tail, l = init ++ tail ∧ Run w (after w p init) z tail t

theorem allowed_run (w : World) (p : Game) (z : Target) (l t) (h : Allowed w p z l t) :
    Run w p z l t := by
  obtain ⟨i,_,k,rfl,hk⟩ := h
  unfold Run Executes
  rw [List.foldl_append]
  exact hk

def join (a b : Option Answer) : Option Answer := match a,b with
  | none, q | q, none => q
  | some (u,k), some (v,j) => if u ≤ v then some (u,k) else some (v,j)

private theorem join_witness (a b : Option Answer) (u : Answer) (h : join a b = some u) :
    a = some u ∨ b = some u := by
  cases a with
  | none => cases b <;> exact .inr h
  | some x =>
    cases b with
    | none => exact .inl h
    | some y =>
      unfold join at h
      simp only at h
      split at h
      · exact .inl h
      · exact .inr h

private theorem join_lower (a b : Option Answer) (u : Answer)
    (h : a = some u ∨ b = some u) : ∃ v, join a b = some v ∧ v.1 ≤ u.1 := by
  rcases h with rfl|rfl
  · cases b with
    | none => exact ⟨u,rfl,Nat.le_refl _⟩
    | some x =>
      simp only [join]
      split
      · exact ⟨_,rfl,Nat.le_refl _⟩
      · exact ⟨x,rfl,by omega⟩
  · cases a with
    | none => exact ⟨u,rfl,Nat.le_refl _⟩
    | some x =>
      simp only [join]
      split
      · exact ⟨x,rfl,by omega⟩
      · exact ⟨u,rfl,Nat.le_refl _⟩

def candidate (w : World) (p : Game) (z : Target) (i : List Action) : Option Answer :=
  (firstLock w (after w p i).1 z).map fun (t,k) => (t,i ++ k)

def earliest (f : List Action → Option Answer) (xs : List (List Action)) :=
  xs.foldr (fun i b => join (f i) b) none

private theorem earliest_mem (f : List Action → Option Answer) (xs : List (List Action))
    (u : Answer) (h : earliest f xs = some u) : ∃ i ∈ xs, f i = some u := by
  induction xs with
  | nil => cases h
  | cons i xs ih =>
    rcases join_witness (f i) (earliest f xs) u h with h|h
    · exact ⟨i,List.mem_cons_self ..,h⟩
    · obtain ⟨j,hj,eq⟩ := ih h
      exact ⟨j,List.mem_cons.mpr (.inr hj),eq⟩

private theorem earliest_le (f : List Action → Option Answer) (xs : List (List Action))
    (i : List Action) (hi : i ∈ xs) (u : Answer) (h : f i = some u) :
    ∃ v, earliest f xs = some v ∧ v.1 ≤ u.1 := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl|hj
    · exact join_lower _ _ _ (.inl h)
    · obtain ⟨v,hv,le⟩ := ih hj
      obtain ⟨r,hr,le'⟩ := join_lower (f j) (earliest f xs) v (.inr hv)
      exact ⟨r,hr,Nat.le_trans le' le⟩

def search (w : World) (p : Game) (z : Target) : Option Answer :=
  earliest (candidate w p z) (openings p.1)

theorem search_sound (w : World) (p : Game) (z : Target) (t l)
    (h : search w p z = some (t,l)) : Allowed w p z l t := by
  obtain ⟨i,hi,eq⟩ := earliest_mem (candidate w p z) (openings p.1) (t,l) h
  unfold candidate at eq
  cases q : firstLock w (after w p i).1 z with
  | none => rw [q] at eq; cases eq
  | some v =>
    obtain ⟨a,k⟩ := v
    rw [q] at eq
    cases eq
    exact ⟨i,hi,k,rfl,firstLock_sound w (after w p i) z _ _ q⟩

theorem search_complete (w : World) (p : Game) (z : Target) (t l) (h : Allowed w p z l t) :
    ∃ u k, search w p z = some (u,k) ∧ u ≤ t := by
  obtain ⟨i,hi,k,_,hk⟩ := h
  obtain ⟨a,b,hb,le⟩ := firstLock_complete w (after w p i) z _ _ hk
  have eq : candidate w p z i = some (a,i ++ b) := by unfold candidate; rw [hb]; rfl
  obtain ⟨⟨u,v⟩,hv,le'⟩ := earliest_le (candidate w p z) (openings p.1) i hi (a,i ++ b) eq
  exact ⟨u,v,hv,Nat.le_trans le' le⟩

theorem search_optimal (w : World) (p : Game) (z : Target) (t l)
    (h : search w p z = some (t,l)) : ∀ u k, Allowed w p z k u → t ≤ u := by
  intro u k hk
  obtain ⟨a,b,hb,le⟩ := search_complete w p z u k hk
  rw [h] at hb; cases hb; exact le

theorem search_unreachable (w : World) (p : Game) (z : Target) :
    search w p z = none ↔ ¬∃ t l, Allowed w p z l t := by
  constructor
  · rintro h ⟨t,l,hl⟩
    obtain ⟨u,k,hk,_⟩ := search_complete w p z t l hl
    rw [h] at hk; cases hk
  · intro h
    cases he : search w p z with
    | none => rfl
    | some v =>
      obtain ⟨t,l⟩ := v
      exact False.elim (h ⟨t,l,search_sound w p z t l he⟩)

end FirstLock
