import Terminal

namespace FirstLock

-- A claim comes from the Rust result, not the Lean optimizer. Its first
-- segment is separated so off-grid inputs cannot bypass the held controls.
structure Claim where
  z : Target
  time : Nat
  init : List Action
  tail : List Action
  deriving Repr

def Claim.path (q : Claim) := q.init ++ q.tail

def checkTape (w : World) (p : Game) (q : Claim) : Bool :=
  let s := after w (after w p q.init) q.tail
  decide (q.init ∈ openings p.1) && s.1.locked && decide (s.1.target = q.z) &&
    decide (s.1.now.val = q.time)

theorem checked_tape (w : World) (p : Game) (q : Claim) (h : checkTape w p q) :
    Allowed w p q.z q.path q.time := by
  simp only [checkTape, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,locked⟩,target⟩,time⟩ := h
  refine ⟨q.init,hi,q.tail,rfl,?_⟩
  change score q.z (after w (after w p q.init) q.tail).1 = some q.time
  simp [score, locked, target, time]

theorem checked_upper_bound (w : World) (p : Game) (q : Claim) (h : checkTape w p q) :
    ∃ t l, search w p q.z = some (t,l) ∧ t ≤ q.time :=
  search_complete w p _ _ _ (checked_tape w p q h)

def firstCut (w : World) (p : Game) (q : Claim) :=
  (openings p.1).all fun i => decide (q.time ≤ (after w p i).1.now.val)

theorem checked_first_cut (w : World) (p : Game) (q : Claim) (h : checkTape w p q)
    (now : firstCut w p q) : ∃ l, search w p q.z = some (q.time,l) := by
  obtain ⟨t,l,he,le⟩ := checked_upper_bound w p q h
  obtain ⟨i,hi,k,_,hk⟩ := search_sound w p q.z t l he
  have lo := Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp now i hi))
    (run_lower w (after w p i) q.z k t hk)
  exact ⟨l,by rwa [Nat.le_antisymm lo le]⟩

-- The index is an untrusted hint. Check the *entire* state at the given
-- offset, so a buggy hash function cannot make an invalid proof pass.
structure Rows (α : Type) where
  states : Array α
  index : α → Nat

def Rows.has [DecidableEq α] (xs : Rows α) (s : α) : Bool :=
  let i := xs.index s
  if h : i < xs.states.size then decide (xs.states[i] = s) else false

theorem Rows.member [DecidableEq α] (xs : Rows α) (s : α) (h : xs.has s) : s ∈ xs.states.data := by
  unfold Rows.has at h
  dsimp only at h
  split at h
  · rename_i hi
    rw [← of_decide_eq_true h, Array.getElem_eq_data_get]
    exact List.get_mem _ _ hi
  · cases h

structure Cover extends Rows State where
  limit : Nat

def paid (cs : List Claim) (s : State) : Bool :=
  cs.any fun c => decide (c.z.key = s.target.key ∧ c.time ≤ s.now.val)

def covered (xs : Cover) (cs : List Claim) (s : State) : Bool :=
  if s.now.val > xs.limit then true
  else if s.locked then paid cs s else s.dead || xs.has (canonical xs.limit s)

private theorem covered_project (xs : Cover) (cs : List Claim) (s : State) :
    covered xs cs (canonical xs.limit s) = covered xs cs s := by
  simp only [covered,canonical_twice,paid]
  unfold canonical
  rw [square_key]
  unfold project
  split <;> rfl

def checkCover (w : World) (p : Game) (xs : Cover) (cs : List Claim) : Bool :=
  (openings p.1).all (fun i => covered xs cs (after w p i).1) &&
  xs.states.data.all (fun s => actions.all fun a => covered xs cs (boundedStep xs.limit w s a))

theorem dead_absorbs (w : World) (s : State) (h : s.dead = true) (a : Action) :
    (motion w).step s a = s := by
  cases a with
  | press k => simp [motion, Motion.step, press, State.done, h]
  | release k => cases k <;> simp [motion, Motion.step, State.done, h]
  | wait d => simp [motion, Motion.step, gravity, State.done, h]

private theorem coverage (w : World) (p : Game) (xs : Cover) (cs : List Claim)
    (h : checkCover w p xs cs) (s : State) (hs : covered xs cs s) (l : List Action) :
    covered xs cs (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a _ ih =>
    apply ih
    by_cases late : s.now.val > xs.limit
    · exact if_pos (Nat.lt_of_lt_of_le late (step_clock w s a))
    by_cases hl : s.locked = true
    · rwa [first_lock_absorbs w s hl]
    by_cases hd : s.dead = true
    · rwa [dead_absorbs w s hd]
    rcases action_cases (motion w) s a with ha|ha
    · have he : xs.has (canonical xs.limit s) := by simpa [covered,late,hl,hd] using hs
      have hx := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true .. |>.mp h).2 _
        (xs.member _ he)) a ha
      rcases canonical_step xs.limit w s a with later | eq
      · exact if_pos later
      · rw [← covered_project, ← eq, covered_project]
        rcases bounded_step xs.limit w (canonical xs.limit s) a with late | same
        · exact if_pos late
        · rwa [← same]
    · rwa [ha]

theorem checked_cover (w : World) (p : Game) (xs : Cover) (cs : List Claim)
    (h : checkCover w p xs cs) (z : Target) (l t) (run : Allowed w p z l t) (byCut : t ≤ xs.limit) :
    ∃ c ∈ cs, c.z.key = z.key ∧ c.time ≤ t := by
  obtain ⟨i,hi,k,rfl,hk⟩ := run
  let root := after w p i
  have start := List.all_eq_true.mp (Bool.and_eq_true .. |>.mp h).1 i hi
  have finish := coverage w p xs cs h root.1 start (normalize (motion w) (repeatController w) root k)
  rw [normalize_exact] at finish
  let s := (after w root k).1
  change score z s = some t at hk
  change covered xs cs s at finish
  simp only [score, Bool.and_eq_true, decide_eq_true_eq] at hk
  split at hk
  · rename_i hc
    have ht : s.now.val = t := Option.some.inj hk
    rw [covered,if_neg (show ¬s.now.val > xs.limit by omega),if_pos hc.1,paid,List.any_eq_true] at finish
    obtain ⟨c,mem,ok⟩ := finish
    have eq := of_decide_eq_true ok
    exact ⟨c,mem,eq.1.trans hc.2,ht ▸ eq.2⟩
  · cases hk

def distinctKeys : List Claim → Bool
  | [] => true
  | c :: cs => (cs.all fun b => decide (c.z.key ≠ b.z.key)) && distinctKeys cs

theorem distinct_claims (cs : List Claim) (h : distinctKeys cs)
    (a b : Claim) (ha : a ∈ cs) (hb : b ∈ cs) (eq : a.z.key = b.z.key) : a = b := by
  induction cs with
  | nil => cases ha
  | cons c cs ih =>
    simp only [distinctKeys,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp ha with rfl|ta <;> rcases List.mem_cons.mp hb with rfl|tb
    · rfl
    · exact False.elim (h.1 _ tb eq)
    · exact False.elim (h.1 _ ta eq.symm)
    · exact ih h.2 ta tb

def checkClaims (w : World) (p : Game) (cs : List Claim) (limit : Nat) :=
  cs.all (fun c => checkTape w p c && decide (c.time ≤ limit)) && distinctKeys cs

def checkMenu (w : World) (p : Game) (xs : Cover) (cs : List Claim) :=
  checkClaims w p cs xs.limit && checkCover w p xs cs

theorem same_key {w : World} {p : Game} {a b : Target} {l t}
    (eq : a.key = b.key) (run : Allowed w p a l t) : Allowed w p b l t := by
  obtain ⟨i,hi,k,he,hk⟩ := run
  exact ⟨i,hi,k,he,by simpa only [Run,Executes,score,eq] using hk⟩

-- Every successful checker returns the same guarantee, tied to the
-- imported claims and the inclusive deadline used for this query.
structure Verified (w : World) (p : Game) (cs : List Claim) (limit : Nat) : Prop where
  tapes : ∀ c ∈ cs, checkTape w p c
  unique : distinctKeys cs
  agrees : ∀ z t, (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔
    ∃ l, search w p z = some (t,l) ∧ t ≤ limit

namespace Verified
variable {w : World} {p : Game} {cs : List Claim} {limit : Nat}

-- Whether the proof uses exact states or enclosing bands, every physical
-- lock in the window must be paid for by an equally early claim.
theorem of_coverage (pass : checkClaims w p cs limit)
    (cover : ∀ z l t, Allowed w p z l t → t ≤ limit → ∃ c ∈ cs, c.z.key = z.key ∧ c.time ≤ t) :
    Verified w p cs limit := by
  simp only [checkClaims,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  refine ⟨fun c hc => (pass.1 c hc).1,pass.2,?_⟩
  intro z t
  constructor
  · rintro ⟨q,hq,eq,rfl⟩
    obtain ⟨tape,le⟩ := pass.1 q hq
    obtain ⟨u,l,sol,best⟩ := search_complete w p z _ _ (same_key eq (checked_tape w p q tape))
    obtain ⟨c,hc,k,bound⟩ := cover z l u (search_sound w p z u l sol) (Nat.le_trans best le)
    have same := distinct_claims cs pass.2 c q hc hq (k.trans eq.symm)
    rw [same] at bound
    exact ⟨l,by rwa [← Nat.le_antisymm best bound],le⟩
  · rintro ⟨l,sol,le⟩
    obtain ⟨q,hq,eq,bound⟩ := cover z l t (search_sound w p z t l sol) le
    have run := checked_tape w p q (pass.1 q hq).1
    have lo := search_optimal w p z t l sol _ _ (same_key eq run)
    exact ⟨q,hq,eq,Nat.le_antisymm bound lo⟩

theorem of_menu {xs : Cover} (pass : checkMenu w p xs cs) : Verified w p cs xs.limit := by
  obtain ⟨claims,cover⟩ := (Bool.and_eq_true ..).mp pass
  exact of_coverage claims (checked_cover w p xs cs cover)

theorem optimal (h : Verified w p cs limit) (c : Claim) (mem : c ∈ cs) :
    Allowed w p c.z c.path c.time ∧ c.time ≤ limit ∧
    ∀ t l, Allowed w p c.z l t → c.time ≤ t := by
  obtain ⟨l,sol,le⟩ := (h.agrees c.z c.time).mp ⟨c,mem,rfl,rfl⟩
  exact ⟨checked_tape w p c (h.tapes c mem),le,search_optimal w p c.z c.time l sol⟩

theorem missing (h : Verified w p cs limit) (z : Target) :
    (¬∃ t l, Allowed w p z l t ∧ t ≤ limit) ↔ ¬∃ c ∈ cs, c.z.key = z.key := by
  constructor
  · rintro no ⟨c,hc,eq⟩
    obtain ⟨run,le,_⟩ := h.optimal c hc
    exact no ⟨c.time,c.path,same_key eq run,le⟩
  · rintro no ⟨t,l,run,le⟩
    obtain ⟨u,k,sol,best⟩ := search_complete w p z t l run
    obtain ⟨c,hc,eq,_⟩ := (h.agrees z u).mpr ⟨k,sol,Nat.le_trans best le⟩
    exact no ⟨c,hc,eq⟩

theorem clock (w : World) (p : Game) (z : Target) (t : Nat) :
    (∃ l, search w p z = some (t,l) ∧ t ≤ 2^64-1) ↔ ∃ l, search w p z = some (t,l) := by
  constructor
  · rintro ⟨l,sol,_⟩; exact ⟨l,sol⟩
  · rintro ⟨l,sol⟩
    have valid := run_upper w p z l t (allowed_run w p z l t (search_sound w p z t l sol))
    exact ⟨l,sol,by omega⟩

theorem unbounded (h : Verified w p cs (2^64-1)) (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) :=
  (h.agrees z t).trans (clock w p z t)

theorem through (h : Verified w p cs (2^64-1)) (fits : cs.all fun c => decide (c.time ≤ limit)) :
    Verified w p cs limit := by
  refine ⟨h.tapes,h.unique,?_⟩
  intro z t
  constructor
  · intro yes
    obtain ⟨l,sol⟩ := (h.unbounded z t).mp yes
    obtain ⟨c,mem,_,rfl⟩ := yes
    exact ⟨l,sol,of_decide_eq_true (List.all_eq_true.mp fits c mem)⟩
  · rintro ⟨l,sol,_⟩
    exact (h.unbounded z t).mpr ⟨l,sol⟩

theorem unreachable (h : Verified w p cs (2^64-1)) (z : Target) :
    search w p z = none ↔ ¬∃ c ∈ cs, c.z.key = z.key := by
  rw [search_unreachable, ← h.missing z]
  constructor
  · rintro no ⟨t,l,r,_⟩; exact no ⟨t,l,r⟩
  · rintro no ⟨t,l,r⟩
    have valid := run_upper w p z l t (allowed_run w p z l t r)
    exact no ⟨t,l,r,by omega⟩

end Verified
end FirstLock
