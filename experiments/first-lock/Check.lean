import Start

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

-- An independently checkable set of states is sufficient for the lower
-- bound. The producer may use any traversal or overapproximation. Every
-- outgoing edge is checked, including edges that lock instead of moving.
def paid (cs : List Claim) (s : State) : Bool :=
  cs.any fun c => decide (c.z.key = s.target.key ∧ c.time ≤ s.now.val)

def covered (xs : List State) (cs : List Claim) (s : State) : Bool :=
  if s.locked then paid cs s else s.dead || decide (s ∈ xs)

def checkCover (w : World) (p : Game) (xs : List State) (cs : List Claim) : Bool :=
  (openings p.1).all (fun i => covered xs cs (after w p i).1) &&
  xs.all (fun s => actions.all fun a => covered xs cs ((motion w).step s a))

private theorem dead_absorbs (w : World) (s : State) (h : s.dead = true) (a : Action) :
    (motion w).step s a = s := by
  cases a with
  | press k => simp [motion, Motion.step, press, State.done, h]
  | release k => cases k <;> simp [motion, Motion.step, State.done, h]
  | wait d => simp [motion, Motion.step, gravity, State.done, h]

private theorem coverage (w : World) (p : Game) (xs : List State) (cs : List Claim)
    (h : checkCover w p xs cs) (s : State) (hs : covered xs cs s) (l : List Action) :
    covered xs cs (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a _ ih =>
    apply ih
    by_cases hl : s.locked = true
    · rwa [first_lock_absorbs w s hl]
    by_cases hd : s.dead = true
    · rwa [dead_absorbs w s hd]
    rcases action_cases (motion w) s a with ha|ha
    · have he : s ∈ xs := by simpa [covered,hl,hd] using hs
      exact List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true .. |>.mp h).2 s he) a ha
    · rwa [ha]

theorem checked_cover (w : World) (p : Game) (xs : List State) (cs : List Claim)
    (h : checkCover w p xs cs) (z : Target) (l t) (run : Allowed w p z l t) :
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
    rw [covered,if_pos hc.1,paid,List.any_eq_true] at finish
    obtain ⟨c,mem,ok⟩ := finish
    have eq := of_decide_eq_true ok
    exact ⟨c,mem,eq.1.trans hc.2,ht ▸ eq.2⟩
  · cases hk

def checkMenu (w : World) (p : Game) (xs : List State) (cs : List Claim) :=
  cs.all (checkTape w p) && checkCover w p xs cs &&
  cs.all fun a => cs.all fun b => decide (a.z.key = b.z.key → a.time = b.time)

theorem checked_menu_optimal (w : World) (p : Game) (xs : List State) (cs : List Claim)
    (h : checkMenu w p xs cs) (q : Claim) (mem : q ∈ cs) :
    Allowed w p q.z q.path q.time ∧ ∀ t l, Allowed w p q.z l t → q.time ≤ t := by
  simp only [checkMenu,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨checked_tape w p q (h.1.1 q mem), ?_⟩
  intro t l run
  obtain ⟨a,ha,eq,le⟩ := checked_cover w p xs cs h.1.2 _ _ _ run
  rwa [← h.2 a ha q mem eq]

theorem checked_menu_unreachable (w : World) (p : Game) (xs : List State) (cs : List Claim)
    (h : checkMenu w p xs cs) (z : Target) :
    search w p z = none ↔ ¬∃ c ∈ cs, c.z.key = z.key := by
  simp only [checkMenu,Bool.and_eq_true] at h
  rw [search_unreachable]
  constructor
  · rintro no ⟨c,mem,eq⟩
    have valid := checked_tape w p c (List.all_eq_true.mp h.1.1 c mem)
    apply no
    obtain ⟨i,hi,k,he,hk⟩ := valid
    exact ⟨c.time,c.path,i,hi,k,he,by simpa only [Run,Executes,score,eq] using hk⟩
  · rintro no ⟨t,l,run⟩
    obtain ⟨c,hc,eq,_⟩ := checked_cover w p xs cs h.1.2 _ _ _ run
    exact no ⟨c,hc,eq⟩

end FirstLock
