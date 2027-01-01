import Controls

namespace FirstLock

-- The clock is part of the vertex. We minimize its *observed* lock time,
-- not the number of edges. Zero-duration cycles may have arbitrary length.
variable {S C : Type}

structure Space (S : Type) where
  count : Nat
  cover : ∃ xs : List S, xs.length ≤ count ∧ ∀ s, s ∈ xs

abbrev Trail (S : Type) := S × List Action
abbrev Table (S : Type) := List (Trail S)

def reached (xs : Table S) (s : S) : Prop := ∃ l, (s,l) ∈ xs

def witnessed (m : Motion S) (root : S) (xs : Table S) : Prop :=
  ∀ z ∈ xs, z.2.foldl m.step root = z.1

def closed (m : Motion S) (xs : Table S) : Prop :=
  ∀ z ∈ xs, ∀ a, reached xs (m.step z.1 a)

-- Any producer of a table, including an implementation with different
-- iteration order, can discharge these three obligations independently.
structure Certificate (m : Motion S) (root : S) (xs : Table S) : Prop where
  start : reached xs root
  valid : witnessed m root xs
  complete : closed m xs

theorem Certificate.covers {m : Motion S} {root : S} {xs : Table S}
    (cert : Certificate m root xs) (l : List Action) : reached xs (l.foldl m.step root) := by
  suffices ∀ s, reached xs s → reached xs (l.foldl m.step s) from this root cert.start
  induction l with
  | nil => exact fun _ h => h
  | cons a t ih =>
    rintro s ⟨w,hw⟩
    exact ih _ (cert.complete (s,w) hw a)

def actions : List Action := [
  .press .left, .press .right, .press .cw, .press .ccw, .press .half,
  .press .hold, .press .drop, .press .soft, .release .soft,
  .wait 0, .wait 1, .wait 2, .wait 3, .wait 4,
  .wait 5, .wait 6, .wait 7, .wait 8, .wait 9]

theorem action_cases (m : Motion S) (s : S) (a : Action) :
    a ∈ actions ∨ m.step s a = s := by
  cases a with
  | press k => cases k <;> left <;> decide
  | release k => cases k <;> first | exact Or.inr rfl | left; decide
  | wait d => left; exact (by decide : ∀ n : Fin 10, Action.wait n ∈ actions) d

private theorem mem_cat {α : Type} {x : α} {as bs : List α} :
    x ∈ as ++ bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.mem_cons, ih, or_assoc]

def next (m : Motion S) (z : Trail S) (a : Action) : Trail S :=
  (m.step z.1 a, z.2 ++ [a])

def fringe (m : Motion S) : Table S → Table S
  | [] => []
  | z :: zs => actions.map (next m z) ++ fringe m zs

private theorem mem_fringe (m : Motion S) (xs : Table S) (w : Trail S) :
    w ∈ fringe m xs ↔ ∃ z ∈ xs, ∃ a ∈ actions, next m z a = w := by
  induction xs with
  | nil => simp [fringe]
  | cons z zs ih =>
    rw [fringe, mem_cat, List.mem_map, ih]
    constructor
    · rintro (h | ⟨v,hv,h⟩)
      · exact ⟨z, List.mem_cons_self .., h⟩
      · exact ⟨v, List.mem_cons.mpr (.inr hv), h⟩
    · rintro ⟨v,hv,h⟩
      rcases List.mem_cons.mp hv with rfl | h'
      · exact .inl h
      · exact .inr ⟨v,h',h⟩

variable [DecidableEq S]

def missing (m : Motion S) (xs : Table S) : Table S :=
  (fringe m xs).filter (fun z => decide (z.1 ∉ xs.map Prod.fst))

private theorem reached_iff (xs : Table S) (s : S) :
    reached xs s ↔ s ∈ xs.map Prod.fst := by
  rw [List.mem_map]
  constructor
  · rintro ⟨l,h⟩; exact ⟨(s,l),h,rfl⟩
  · rintro ⟨⟨t,l⟩,h,rfl⟩; exact ⟨l,h⟩

private theorem closed_of_done (m : Motion S) (xs : Table S) (h : missing m xs = []) :
    closed m xs := by
  intro z hz a
  rw [reached_iff]
  rcases action_cases m z.1 a with ha | ha
  · apply Classical.byContradiction; intro hn
    have hm : next m z a ∈ missing m xs := List.mem_filter.mpr
      ⟨(mem_fringe ..).mpr ⟨z,hz,a,ha,rfl⟩, decide_eq_true hn⟩
    rw [h] at hm
    exact List.not_mem_nil _ hm
  · rw [ha]; exact List.mem_map_of_mem _ hz

-- Proof-only rank: the algorithm never constructs the universe list.
private def leftCount (xs : Table S) : List S → Nat
  | [] => 0
  | s :: u => leftCount xs u + if s ∈ xs.map Prod.fst then 0 else 1

private theorem left_le (xs : Table S) (u : List S) : leftCount xs u ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons x t ih => rw [leftCount, List.length_cons]; split <;> omega

private theorem decreases (xs : Table S) (w : Trail S) (u : List S)
    (fresh : w.1 ∉ xs.map Prod.fst) :
    leftCount (w::xs) u ≤ leftCount xs u ∧
    (w.1 ∈ u → leftCount (w::xs) u < leftCount xs u) := by
  induction u with
  | nil => simp [leftCount]
  | cons x u ih =>
    simp only [leftCount, List.mem_cons, List.map_cons]
    by_cases eq : w.1 = x
    · subst x; rw [if_pos (.inl rfl), if_neg fresh]; omega
    · have ne := Ne.symm eq
      simp only [ne, false_or, eq]
      exact ⟨Nat.add_le_add_right ih.1 _, fun h => Nat.add_lt_add_right (ih.2 h) _⟩

def saturate (m : Motion S) : Nat → Table S → Table S
  | 0, xs => xs
  | n+1, xs => match missing m xs with
    | [] => xs
    | w :: _ => saturate m n (w :: xs)

-- It suffices to cover the destinations of transitions which actually
-- change a reachable state. No live source or key outside that cover
-- needs a slot for a second visit.
def Destinations (m : Motion S) (s : S) (u : List S) :=
  ∀ (l : List Action) (a : Action), a ∈ actions →
    let x := l.foldl m.step s
    m.step x a ≠ x → m.step x a ∈ u

private theorem progress (m : Motion S) (s : S) (u : List S) (hu : Destinations m s u)
    (xs : Table S) (valid : witnessed m s xs) (w : Trail S) (hw : w ∈ missing m xs) :
    leftCount (w::xs) u < leftCount xs u ∧ witnessed m s (w::xs) := by
  obtain ⟨edge,fresh⟩ := List.mem_filter.mp hw
  obtain ⟨z,hz,a,mem,rfl⟩ := (mem_fringe ..).mp edge
  have new : m.step z.1 a ∉ xs.map Prod.fst := of_decide_eq_true fresh
  have hit := hu z.2 a mem
  rw [valid z hz] at hit
  have changed : m.step z.1 a ≠ z.1 := fun eq =>
    new (eq.symm ▸ List.mem_map_of_mem Prod.fst hz)
  refine ⟨(decreases xs (next m z a) u new).2 (hit changed),?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|rest
  · simp only [next,List.foldl_append,valid z hz,List.foldl_cons,List.foldl_nil]
  · exact valid v rest

private theorem saturate_correct (m : Motion S) (s : S) (u : List S) (hu : Destinations m s u)
    (n : Nat) (xs : Table S) (enough : leftCount xs u ≤ n)
    (start : reached xs s) (valid : witnessed m s xs) :
    Certificate m s (saturate m n xs) ∧
    ∀ k, saturate m (n+k) xs = saturate m n xs := by
  induction n generalizing xs with
  | zero =>
    have done : missing m xs = [] := by
      cases h : missing m xs with
      | nil => rfl
      | cons w ws =>
        have lt := (progress m s u hu xs valid w (h ▸ List.mem_cons_self ..)).1
        omega
    refine ⟨⟨start,valid,closed_of_done m xs done⟩,?_⟩
    intro k;cases k <;> simp only [Nat.zero_add,saturate,done]
  | succ n ih =>
    cases h : missing m xs with
    | nil =>
      rw [saturate,h]
      refine ⟨⟨start,valid,closed_of_done m xs h⟩,?_⟩
      intro k;rw [Nat.succ_add,saturate,h]
    | cons w ws =>
      obtain ⟨lt,more⟩ := progress m s u hu xs valid w (h ▸ List.mem_cons_self ..)
      obtain ⟨l,hl⟩ := start
      have res := ih (w::xs) (by omega) ⟨l,List.mem_cons.mpr (.inr hl)⟩ more
      rw [saturate,h]
      exact ⟨res.1,fun k => by rw [Nat.succ_add,saturate,h];exact res.2 k⟩

def explore (space : Space S) (m : Motion S) (root : S) : Table S :=
  saturate m space.count [(root,[])]

theorem explore_correct (space : Space S) (m : Motion S) (s : S) :
    Certificate m s (explore space m s) := by
  obtain ⟨u,hu,h⟩ := space.cover
  exact (saturate_correct m s u (fun _ _ _ _ => h _) _ _
    (Nat.le_trans (left_le ..) hu) ⟨[],List.mem_cons_self ..⟩
    (by intro z hz;simp at hz;subst z;rfl)).1

theorem explore_bound (space : Space S) (m : Motion S) (s : S) (n : Nat)
    (fits : n ≤ space.count) (cover : ∃ u, List.length u ≤ n ∧ Destinations m s u) :
    explore space m s = saturate m n [(s,[])] := by
  obtain ⟨u,room,all⟩ := cover
  have fixed := (saturate_correct m s u all n [(s,[])] (Nat.le_trans (left_le ..) room)
    ⟨[],List.mem_cons_self ..⟩ (by intro z hz;simp at hz;subst z;rfl)).2 (space.count-n)
  rwa [Nat.add_sub_of_le fits] at fixed

-- An observation returns the absolute tick for one requested lock signature
-- (piece, sorted cells, spin, Hold), or none for other and nonterminal states.
abbrev Answer := Nat × List Action

def choose (score : S → Option Nat) : Table S → Option Answer
  | [] => none
  | (s,l) :: xs =>
    match score s, choose score xs with
    | none, other => other
    | some t, none => some (t,l)
    | some t, some (u,k) => if t ≤ u then some (t,l) else some (u,k)

def reports (score : S → Option Nat) (xs : Table S) (t : Nat) (l : List Action) :=
  ∃ s, (s,l) ∈ xs ∧ score s = some t

private theorem choose_spec (score : S → Option Nat) (xs : Table S) :
    (∀ t l, choose score xs = some (t,l) → reports score xs t l) ∧
    (∀ t l, reports score xs t l → ∃ u k, choose score xs = some (u,k) ∧ u ≤ t) := by
  induction xs with
  | nil => simp [choose, reports]
  | cons z xs ih =>
    obtain ⟨s,path⟩ := z
    have head (t) (h : score s = some t) : reports score ((s,path)::xs) t path :=
      ⟨s, List.mem_cons_self .., h⟩
    have tail (t l) (h : reports score xs t l) : reports score ((s,path)::xs) t l := by
      obtain ⟨p,hp,hs⟩ := h
      exact ⟨p,List.mem_cons.mpr (.inr hp),hs⟩
    constructor
    · intro t l he
      rw [choose] at he
      cases h : score s with
      | none => rw [h] at he; exact tail _ _ (ih.1 t l he)
      | some a =>
        rw [h] at he
        cases q : choose score xs with
        | none => rw [q] at he; cases he; exact head _ h
        | some ans =>
          obtain ⟨u,k⟩ := ans
          rw [q] at he
          dsimp at he
          split at he
          · cases he; exact head _ h
          · cases he; exact tail _ _ (ih.1 _ _ q)
    · rintro t l ⟨p,hp,hs⟩
      rw [choose]
      rcases List.mem_cons.mp hp with eq | ht
      · cases eq
        rw [hs]
        cases choose score xs with
        | none => exact ⟨_,_,rfl,Nat.le_refl _⟩
        | some ans =>
          obtain ⟨u,k⟩ := ans
          dsimp
          split
          · exact ⟨_,_,rfl,Nat.le_refl _⟩
          · exact ⟨_,_,rfl,by omega⟩
      · obtain ⟨u,k,hk,le⟩ := ih.2 t l ⟨p,ht,hs⟩
        rw [hk]
        cases score s with
        | none => exact ⟨_,_,rfl,le⟩
        | some a =>
          dsimp
          split <;> exact ⟨_,_,rfl,by omega⟩

def solve (space : Space S) (m : Motion S) (s : S) (score : S → Option Nat) : Option Answer :=
  (choose score (explore space m s)).map (fun (t,l) => (t,realize l))

def Executes (m : Motion S) (r : Repeat S C) (p : S × C) (score : S → Option Nat)
    (l : List Action) (t : Nat) := score (l.foldl (raw m r) p).1 = some t

theorem sound (space : Space S) (m : Motion S) (r : Repeat S C) (p : S × C)
    (score : S → Option Nat) (t l) (h : solve space m p.1 score = some (t,l)) :
    Executes m r p score l t := by
  unfold solve at h
  cases e : choose score (explore space m p.1) with
  | none => rw [e] at h; cases h
  | some ans =>
    obtain ⟨a,k⟩ := ans
    rw [e] at h
    cases h
    obtain ⟨s,hs,ht⟩ := (choose_spec ..).1 _ _ e
    unfold Executes
    rw [realize_exact]
    have he : k.foldl m.step p.1 = s := (explore_correct ..).valid _ hs
    rwa [he]

theorem complete (space : Space S) (m : Motion S) (r : Repeat S C) (p : S × C)
    (score : S → Option Nat) (t l) (h : Executes m r p score l t) :
    ∃ u k, solve space m p.1 score = some (u,k) ∧ u ≤ t := by
  obtain ⟨k,hk⟩ := (explore_correct space m p.1).covers (normalize m r p l)
  rw [normalize_exact] at hk
  obtain ⟨u,a,he,le⟩ := (choose_spec score _).2 t k ⟨_,hk,h⟩
  unfold solve
  rw [he]
  exact ⟨u,realize a,rfl,le⟩

theorem optimal (space : Space S) (m : Motion S) (r : Repeat S C) (p : S × C)
    (score : S → Option Nat) (t l) (h : solve space m p.1 score = some (t,l)) :
    ∀ u k, Executes m r p score k u → t ≤ u := by
  intro u k run
  obtain ⟨v,j,hv,le⟩ := complete space m r p score u k run
  rw [h] at hv
  cases hv
  exact le

theorem unreachable (space : Space S) (m : Motion S) (r : Repeat S C) (p : S × C)
    (score : S → Option Nat) : solve space m p.1 score = none ↔
    ¬∃ t l, Executes m r p score l t := by
  constructor
  · rintro h ⟨t,l,run⟩
    obtain ⟨_,_,he,_⟩ := complete space m r p score t l run
    rw [h] at he; cases he
  · intro h
    cases e : solve space m p.1 score with
    | none => rfl
    | some ans =>
      obtain ⟨t,l⟩ := ans
      exact False.elim (h ⟨t,l,sound space m r p score t l e⟩)

end FirstLock
