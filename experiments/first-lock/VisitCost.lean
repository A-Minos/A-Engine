import Dominance

/- One visit index per physical time and pass, not per agenda priority.
   Count successful inserts, including those later evicted from last_wait.
   For survives the set is tested on pop: count expansions, not pushes. -/
namespace FirstLock.VisitCost
open Dominance

-- The Rust Body contains these three fields of State. In particular,
-- toggling soft drop does not give a second visit to the same body.
structure Input where
  body : Body
  held : Bool
  safe : Fin 8
  deriving DecidableEq

def input (s : State) : Input := ⟨s.body,s.held,s.safe⟩

def Input.key (a : Input) := {a with body:=a.body.square}

def Input.target (a : Input) : Target := ⟨a.body.pose,a.body.spin,a.held⟩

structure Pressure where
  low : Int
  turns : Nat
  resets : Nat
  locking : Scalar

def Pressure.ofBody (b : Body) : Pressure := ⟨signed b.low,b.turns.val,b.resets.val,b.locking⟩

def Pressure.dominates (a b : Pressure) :=
  decide (a.low ≤ b.low ∧ b.turns ≤ a.turns ∧ b.resets ≤ a.resets ∧ b.locking ≤ a.locking)

private theorem Pressure.trans {a b c : Pressure} (ab : a.dominates b) (bc : b.dominates c) :
    a.dominates c := by
  obtain ⟨l,t,r,k⟩ := of_decide_eq_true ab
  obtain ⟨l',t',r',k'⟩ := of_decide_eq_true bc
  exact decide_eq_true ⟨Int.le_trans l l',Nat.le_trans t' t,Nat.le_trans r' r,Int.le_trans k' k⟩

-- row.retain followed by row.push. A removed witness is replaced by a
-- witness for every query it used to reject, not just for its own key.
def retain (row : List Pressure) (p : Pressure) :=
  row.filter (fun old => !p.dominates old) ++ [p]

theorem retained (row : List Pressure) (p q : Pressure) :
    (retain row p).any (·.dominates q) = (row.any (·.dominates q) || p.dominates q) := by
  unfold retain
  induction row with
  | nil => simp
  | cons old rest ih =>
    rw [List.filter_cons]
    cases drop : p.dominates old
    · simp only [Bool.not_false,if_true,List.cons_append,List.any_cons,ih,Bool.or_assoc]
    · simp only [Bool.not_true,Bool.false_eq_true,if_false,List.any_cons,ih]
      cases covered : old.dominates q
      · simp
      · simp [Pressure.trans drop covered]

abbrev Lane := Nat × Fin 64

inductive Mark where
  | pose (slot : Nat)
  | boundary (slot : Nat) (y : Scalar) (total : Fin 32)
  | charged (pose : Nat) (held full : Bool)
  | prefix (lane : Lane)
  | alive (key : Input)
  deriving DecidableEq

inductive Query where
  | blocked
  | bit (key : Mark)
  | opening (slot resets charge : Nat)
  | sample (row : Nat) (y : Int)
  | exact (lane : Lane) (resets : Nat)
  | pressure (vertex : Nat) (p : Pressure)

-- Packing, height masks and sample flags are fixed for the whole layer.
-- No injectivity of a slot, lane or normalized O-piece key is needed.
inductive Mode where
  | terminal (slot : Target → Nat)
  | instant (slot : Target → Nat)
  | survives
  | charged (poseIndex : Pose → Nat)
  | prefix (arrival : Input → Lane)
  | opening (slot : Target → Nat)
  | sample (rowKey : Input → Nat) (unlock : Bool)
  | exact (arrival : Input → Nat → Lane) (vertex : Input → Option Nat)
      (lastWait : Bool) (free : Target → Bool)

private instance (b : Body) : Decidable (Regular b) := by unfold Regular;dsimp only;infer_instance

def projection (slot : Target → Nat) (b : Input) : Query :=
  let i := slot b.target
  if Regular b.body then .bit (.pose i) else .bit (.boundary i b.body.y b.body.total)

def Mode.query (m : Mode) (a : Input) : Query :=
  let b := a.key
  match m with
  | .terminal slot => if a.safe.val = 0 then projection slot b else .blocked
  | .instant slot => projection slot b
  | .survives => .bit (.alive b)
  | .charged index => .bit (.charged (index a.body.pose) a.held (a.body.turns.val == 63))
  | .prefix arrival => .bit (.prefix (arrival b))
  | .opening slot => .opening (slot a.target) a.body.resets.val (max a.body.turns.val 30)
  | .sample rowKey unlock =>
    .sample (rowKey b) (if b.safe.val > 1 && !unlock then b.body.y.units else 0)
  | .exact arrival vertex lastWait free =>
    let id := if Regular b.body then vertex b else none
    match id, lastWait && decide (b.safe.val > 1) with
    | some i, true => .pressure i (.ofBody b.body)
    | _, _ =>
      let clear := id.isSome && b.body.low == b.body.pose.y && b.body.locking.units == 0 && free b.target
      let c := if clear then {b with body:={b.body with resets:=0}} else b
      let tag := if c.safe.val ≤ 1 ∧ Regular c.body then 0 else c.body.resets.val
      .exact (arrival c tag) c.body.resets.val

-- A missing sample is the initial -infinity. Other extrema start at
-- u8::MAX; the theorem also works from a partially populated table.
structure Table where
  seen : Mark → Bool := fun _ => false
  opening : Nat → Nat × Nat := fun _ => (255,255)
  sample : Nat → Option Int := fun _ => none
  exact : Lane → Nat := fun _ => 255
  last : Nat → List Pressure := fun _ => []

def Table.reject (t : Table) : Query → Bool
  | .blocked => true
  | .bit k => t.seen k
  | .opening i r c => decide ((t.opening i).1 ≤ r ∧ (t.opening i).2 ≤ c)
  | .sample i y => (t.sample i).any (fun old => decide (y ≤ old))
  | .exact k r => decide (t.exact k ≤ r)
  | .pressure i p => (t.last i).any (·.dominates p)

private def put {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :=
  fun i => if i = k then v else f i

def Table.write (t : Table) : Query → Table
  | .blocked => t
  | .bit k => {t with seen:=put t.seen k true}
  | .opening i r c =>
    {t with opening:=put t.opening i (min (t.opening i).1 r,min (t.opening i).2 c)}
  | .sample i y => {t with sample:=put t.sample i (some y)}
  | .exact k r => {t with exact:=put t.exact k r}
  | .pressure i p => {t with last:=put t.last i (retain (t.last i) p)}

variable {t : Table} {q : Query}

private theorem recorded (t : Table) (q : Query) : (t.write q).reject q := by
  cases q <;> simp only [Table.write,Table.reject,put,if_true,retained]
  · exact decide_eq_true ⟨Nat.min_le_right ..,Nat.min_le_right ..⟩
  · simp [Option.any]
  · simp
  · rename_i p
    have self : p.dominates p := decide_eq_true ⟨Int.le_refl _,Nat.le_refl _,Nat.le_refl _,Int.le_refl _⟩
    rw [self,Bool.or_true]

private theorem monotone (fresh : t.reject q = false) (r : Query) (old : t.reject r) :
    (t.write q).reject r := by
  cases q <;> cases r <;> first | exact old | skip
  all_goals simp only [Table.write,Table.reject,put] at fresh old ⊢
  all_goals split <;> try exact old
  · rfl
  · subst_vars;simp only [decide_eq_true_eq] at old ⊢;omega
  · subst_vars;rename_i _ row _
    cases h : t.sample row <;> simp [h,Option.any] at old fresh ⊢ <;> omega
  · subst_vars;simp at old fresh ⊢;omega
  · subst_vars;rw [retained,old];rfl

-- Attempts are in the order presented to this layer's index. Ranking,
-- expansion order, and earlier filters impose no restrictions here.
def run (m : Mode) : Table → List State → List State
  | _, [] => []
  | t, s::ss =>
    let next := m.query (input s)
    if t.reject next then run m t ss else s :: run m (t.write next) ss

-- A successful insertion can remove a previous pressure entry, or
-- improve a best value, but can never make an old query eligible again.
theorem refused (m : Mode) (ss : List State) (seen : t.reject q) :
    ∀ s ∈ run m t ss, m.query (input s) ≠ q := by
  induction ss generalizing t with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run];dsimp only;split
    · exact ih seen
    · rename_i fresh
      intro s mem eq
      rcases List.mem_cons.mp mem with rfl|later
      · exact fresh (by rw [eq];exact seen)
      · exact ih (monotone ((Bool.not_eq_true ..).mp fresh) _ seen) s later eq

-- A queued root records its query even if the initial table already rejects it.
def Table.afterRoot (t : Table) (m : Mode) (s : State) :=
  if t.reject (m.query (input s)) then t else t.write (m.query (input s))

-- Retain the particular index for a pass-specific count.
inductive AdmittedBy (m : Mode) : List State → Prop where
  | visits (t : Table) (ss : List State) : AdmittedBy m (run m t ss)
  | rooted (t : Table) (s : State) (ss : List State) :
    AdmittedBy m (s :: run m (t.afterRoot m s) ss)

def Admitted (xs : List State) := ∃ m, AdmittedBy m xs

private def Separate (m : Mode) (xs : List State) :=
  ∀ i j : Fin xs.length, m.query (input (xs.get i)) = m.query (input (xs.get j)) → i = j

private theorem prepend {m : Mode} {s : State} {xs : List State} (tail : Separate m xs)
    (fresh : ∀ x ∈ xs, m.query (input x) ≠ m.query (input s)) : Separate m (s::xs) := by
  rintro ⟨_|i,hi⟩ ⟨_|j,hj⟩ eq
  · rfl
  · exact False.elim (fresh _ (List.get_mem xs j (Nat.lt_of_succ_lt_succ hj)) eq.symm)
  · exact False.elim (fresh _ (List.get_mem xs i (Nat.lt_of_succ_lt_succ hi)) eq)
  · have same := tail ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ eq
    exact Fin.ext (congrArg Nat.succ (congrArg Fin.val same))

private theorem distinct (m : Mode) (t : Table) (ss : List State) : Separate m (run m t ss) := by
  induction ss generalizing t with
  | nil => intro i;cases i.isLt
  | cons x xs ih =>
    rw [run];dsimp only;split
    · exact ih _
    · apply prepend (ih _)
      intro s mem eq
      exact refused m xs (recorded _ _) s mem eq

theorem AdmittedBy.unique {m : Mode} {xs : List State} (h : AdmittedBy m xs)
    (i j : Fin xs.length) (eq : m.query (input (xs.get i)) = m.query (input (xs.get j))) : i = j := by
  have sep : Separate m xs := by
    cases h with
    | visits t ss => exact distinct m t ss
    | rooted t s ss =>
      apply prepend (distinct m _ ss)
      intro x mem
      apply refused m ss _ x mem
      unfold Table.afterRoot
      split
      · assumption
      · exact recorded _ _
  exact sep i j eq

theorem unique {xs : List State} (h : Admitted xs) (i j : Fin xs.length) :
    let a := xs.get i
    let b := xs.get j
    a.body = b.body → a.held = b.held → a.safe = b.safe → i = j := by
  obtain ⟨m,visits⟩ := h
  dsimp only;intro body held safe
  exact visits.unique i j (congrArg m.query (by simp only [input,body,held,safe]))

-- After the first visit both minima are in range. Each later admission
-- spends at least one of the 15 reset or 33 charge improvements.
private def room (rc : Nat × Nat) := min 49 (rc.1 + (rc.2 - 30))

private theorem opening_run (slot : Target → Nat) (i : Nat) (t : Table) (ss : List State) :
    ((run (.opening slot) t ss).filter (fun x => slot x.target == i)).length ≤ room (t.opening i) := by
  induction ss generalizing t with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run];dsimp only;split
    · exact ih _
    · rename_i fresh
      have tail := ih (t.write ((Mode.opening slot).query (input x)))
      simp only [List.filter_cons,beq_iff_eq];split
      · subst i
        rw [List.length_cons]
        apply Nat.le_trans (Nat.succ_le_succ tail)
        simp only [Mode.query,input,Input.target,State.target,Table.write,Table.reject,put,if_true,
          decide_eq_true_eq,room] at fresh ⊢
        omega
      · rename_i other
        apply Nat.le_trans tail
        simp only [Mode.query,input,Input.target,State.target,Table.write,put] at other ⊢
        rw [if_neg (Ne.symm other)]
        exact Nat.le_refl _

theorem opening_slot {slot : Target → Nat} {xs : List State}
    (visits : AdmittedBy (.opening slot) xs) (i : Nat) :
    (xs.filter (fun x => slot x.target == i)).length ≤ 49 := by
  cases visits with
  | visits t ss => exact Nat.le_trans (opening_run slot i t ss) (Nat.min_le_left ..)
  | rooted t s ss =>
    have tail := opening_run slot i (t.afterRoot (.opening slot) s) ss
    rw [List.filter_cons];split
    · rename_i same
      rw [beq_iff_eq] at same
      subst i
      rw [List.length_cons]
      apply Nat.succ_le_succ
      apply Nat.le_trans tail
      simp only [Table.afterRoot,Mode.query,input,Input.target,State.target,Table.reject,Table.write,
        decide_eq_true_eq]
      split <;> simp only [room,put,if_true] <;> omega
    · exact Nat.le_trans tail (Nat.min_le_left ..)

end FirstLock.VisitCost
