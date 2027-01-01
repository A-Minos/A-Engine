import Capacity

/- Count keys admitted by the witness passes, not all the exact physical
   states they may encounter. Each table belongs to one physical layer. -/
namespace FirstLock.VisitCost
open Agenda Capacity Lifetime Space Dominance

variable {w : World} {s q r : State} {stamp : Word} {xs : List State} {held : Bool}

private theorem geometry (h : Source w s) (live : Live w s stamp q) :
    q.body.pose.piece = Reach.owner w s q.held ∧ blocked w.board q.body.pose = false := by
  obtain ⟨⟨_,l,rfl⟩,_⟩ := live
  exact ⟨(Reach.trace h.valid l).owned,(Reach.trace h.valid l).valid.free⟩

private theorem same_target (h : Source w s) (a : Live w s stamp q) (b : Live w s stamp r)
    (eq : PoseRange.code q.target = PoseRange.code r.target) : q.target = r.target := by
  obtain ⟨ka,fa⟩ := geometry h a
  obtain ⟨kb,fb⟩ := geometry h b
  exact PoseRange.code_inj ka kb fa fb eq

-- Body.slot after Body.key. Like Rust, fract uses truncation towards
-- zero, not floor for negative heights. Both signs of zero fail the test.
private def sampleSlot (t : Target) :=
  let p := t.pose
  let pose := (p.rot.val * 13 + (signed p.x + 3).toNat) * 43 + (signed p.y + 3).toNat
  t.held.toNat * (4 * 13 * 43 * 3) + pose * 3 + PoseRange.spinId t.spin

private def speed (n : Nat) := if n ≤ 30 then 0 else if n ≤ 49 then 1 else if n ≤ 62 then 2 else 3

def sampleFlags (pastUnlock : Bool) (b : Body) :=
  let trunc := if b.y < 0 then b.y.ceil else b.y.floor
  let phase := b.y - Scalar.int trunc
  if pastUnlock ∧ b.turns.val = 63 ∧ b.total.val = 31 ∧ b.resets.val = 15 ∧
      signed b.low < signed b.pose.y ∧ Scalar.frac 1 2 < phase then 16
  else speed b.turns.val * 4 + (b.total.val / 31) * 2 + (decide (Scalar.frac 1 10 < phase)).toNat

-- Little-endian [slot lo, slot hi, low as u8, safe, flags, resets/15, 0, 0].
-- Require this branch of Visits::Sample only for safe=0.
def sampleRow (pastUnlock : Bool) (b : Input) :=
  let low := (signed b.body.low % 256).toNat
  sampleSlot b.target % 65536 + 65536 *
    (low + 256 * (b.safe.val + 256 * (sampleFlags pastUnlock b.body + 256 * (b.body.resets.val / 15))))

def SampleAdmitted (xs : List State) :=
  ∃ rowKey unlock pastUnlock, (∀ b : Input, b.safe.val = 0 → rowKey b = sampleRow pastUnlock b) ∧
    AdmittedBy (.sample rowKey unlock) xs

theorem SampleAdmitted.admitted (h : SampleAdmitted xs) : Admitted xs := by
  obtain ⟨_,_,_,_,visits⟩ := h
  exact ⟨_,visits⟩

-- The extra half-row class occurs only at the reset cap. Both banks
-- together use 16 + 17 distinct pairs of flags and pressure.
private theorem flags_lt (past : Bool) (b : Body) :
    sampleFlags past b < 16 + b.resets.val / 15 := by
  have speed_lt : speed b.turns.val < 4 := by unfold speed;repeat' first | decide | split
  have bound (p : Bool) : speed b.turns.val * 4 + (b.total.val / 31) * 2 + p.toNat < 16 := by
    cases p <;> simp <;> omega
  unfold sampleFlags;dsimp only
  generalize b.y - _ = phase
  split
  · omega
  · exact Nat.lt_add_right _ (bound _)

-- The restored low need not even be a legal row. All later records,
-- including the one supplied by Hold, lie in [-2,37].
private def lowCode (s q : State) := if q.body.low.val = s.body.low.val then 40 else q.body.low.val - 126

private theorem low_range (h : Source w s) (a : Live w s stamp q) :
    q.body.low.val = s.body.low.val ∨ (126 ≤ q.body.low.val ∧ q.body.low.val ≤ 165) := by
  obtain ⟨⟨_,l,rfl⟩,_⟩ := a
  rcases Altitude.reaches h l with old|⟨lo,hi,_⟩
  · exact Or.inl (congrArg Fin.val old.1)
  · have value (c : Coord) : signed c = (c.val : Int) - 128 := rfl
    right;simp only [value] at lo hi;omega

private theorem low_lt (h : Source w s) (a : Live w s stamp q) : lowCode s q < 41 := by
  have := low_range h a
  unfold lowCode;split <;> omega

private theorem low_inj (h : Source w s) (a : Live w s stamp q) (b : Live w s stamp r)
    (eq : lowCode s q = lowCode s r) : q.body.low = r.body.low := by
  have := low_range h a
  have := low_range h b
  apply Fin.ext
  unfold lowCode at eq;split at eq <;> split at eq <;> omega

private def band (past : Bool) (b : Body) := 16*(b.resets.val/15) + sampleFlags past b

def sampleWidth := PoseRange.width * 41 * 33

theorem sample_layer (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : SampleAdmitted xs) (safe : ∀ x ∈ xs, x.safe.val = 0) : xs.length ≤ sampleWidth := by
  obtain ⟨rowKey,unlock,past,row,seen⟩ := visits
  have query (x : State) (mem : x ∈ xs) :
      (Mode.sample rowKey unlock).query (input x) = .sample (sampleRow past (input x).key) 0 := by
    have zero : (input x).key.safe.val = 0 := safe x mem
    simp [Mode.query,row _ zero,zero]
  have small (b : Body) : band past b < 33 := by
    have := flags_lt past b;unfold band;omega
  apply length_of_injection xs (fun q => (PoseRange.code q.target * 41 + lowCode s q) * 33 +
    band past q.body.square)
  · intro x mem
    have a := live x mem
    exact pair_lt (pair_lt (PoseRange.code_lt (geometry h a).2) (low_lt h a)) (small _)
  intro i j eq
  have mi := List.get_mem xs i.val i.isLt
  have mj := List.get_mem xs j.val j.isLt
  have a := live _ mi
  have b := live _ mj
  obtain ⟨eq,packed⟩ := pair_inj (small _) (small _) eq
  have unpack (p q : Body) (e : band past p = band past q) :
      sampleFlags past p = sampleFlags past q ∧ p.resets.val/15 = q.resets.val/15 := by
    have := flags_lt past p
    have := flags_lt past q
    unfold band at e;omega
  obtain ⟨flags,resets⟩ := unpack _ _ packed
  change (xs.get i).body.resets.val/15 = (xs.get j).body.resets.val/15 at resets
  obtain ⟨code,low⟩ := pair_inj (low_lt h a) (low_lt h b) eq
  have target := congrArg (fun t : Target => {t with pose:=t.pose.square}) (same_target h a b code)
  apply seen.unique i j
  rw [query _ mi,query _ mj]
  have slot : (input (xs.get i)).key.target = (input (xs.get j)).key.target := target
  simp only [sampleRow,slot]
  simp only [input,Input.key,show ∀ b : Body, b.square.low = b.low from fun _ => rfl,
    show ∀ b : Body, b.square.resets = b.resets from fun _ => rfl,low_inj h a b low,
    safe _ mi,safe _ mj,flags,resets]

-- Rank fixes Hold before admission. The initial node alone can bypass it.
inductive ChargedAdmitted (held : Bool) : List State → Prop where
  | visits (index : Pose → Nat) (t : Table) (ss : List State) (rank : ∀ x ∈ ss, x.held = held) :
    ChargedAdmitted held (run (.charged index) t ss)
  | rooted (index : Pose → Nat) (t : Table) (root : State) (ss : List State)
      (rank : ∀ x ∈ ss, x.held = held) :
    ChargedAdmitted held (root :: run (.charged index) (t.afterRoot (.charged index) root) ss)

theorem ChargedAdmitted.admitted (h : ChargedAdmitted held xs) : Admitted xs := by
  cases h with
  | visits index t ss _ => exact ⟨.charged index,.visits t ss⟩
  | rooted index t root ss _ => exact ⟨.charged index,.rooted t root ss⟩

private def chargedCode (q : State) :=
  PoseRange.index false q.body.pose * 2 + (q.body.turns.val == 63).toNat

private theorem bit_lt (p : Bool) : p.toNat < 2 := by cases p <;> decide

private theorem bit_inj {u v : Bool} (same : u.toNat = v.toNat) : u = v := by
  cases u <;> cases v <;> first | rfl | contradiction

private theorem charged_lt (h : Source w s) (a : Live w s stamp q) : chargedCode q < 2736 := by
  change chargedCode q < PoseRange.placements false * 2
  exact pair_lt (PoseRange.index_lt false (geometry h a).2) (bit_lt _)

private theorem charged_inj (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    {index : Pose → Nat} (seen : AdmittedBy (.charged index) xs) (i j : Fin xs.length)
    (branch : (xs.get i).held = (xs.get j).held)
    (eq : chargedCode (xs.get i) = chargedCode (xs.get j)) : i = j := by
  obtain ⟨ka,fa⟩ := geometry h (live _ (List.get_mem xs i.val i.isLt))
  obtain ⟨kb,fb⟩ := geometry h (live _ (List.get_mem xs j.val j.isLt))
  obtain ⟨pos,full⟩ := pair_inj (bit_lt _) (bit_lt _) eq
  have pose := PoseRange.index_inj false (by rw [ka,kb,branch]) fa fb (by simp) (by simp) pos
  apply seen.unique
  simp only [Mode.query,input,pose,branch,bit_inj full]

private theorem charged_count (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    {index : Pose → Nat} (seen : AdmittedBy (.charged index) xs)
    (fixed : ∀ x ∈ xs, x.held = held) : xs.length ≤ 2736 := by
  apply length_of_injection xs chargedCode (fun x mem => charged_lt h (live x mem))
  intro i j
  apply charged_inj h live seen i j
  rw [fixed _ (List.get_mem xs i.val i.isLt),fixed _ (List.get_mem xs j.val j.isLt)]

-- Unlock shares Charged's bit table but not its single-branch filter.
-- The root records its own bit, so no extra slot is needed.
theorem unlock_layer (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    {index : Pose → Nat} (seen : AdmittedBy (.charged index) xs) : xs.length ≤ 5472 := by
  change xs.length ≤ 2736 * 2
  apply length_of_injection xs (fun x => chargedCode x * 2 + x.held.toNat)
    (fun x mem => pair_lt (charged_lt h (live x mem)) (bit_lt _))
  intro i j eq
  obtain ⟨code,branch⟩ := pair_inj (bit_lt _) (bit_lt _) eq
  exact charged_inj h live seen i j (bit_inj branch) code

theorem charged_fixed (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : ChargedAdmitted held xs) (fixed : ∀ x ∈ xs, x.held = held) : xs.length ≤ 2736 := by
  cases visits with
  | visits _ t ss _ => exact charged_count h live (.visits t ss) fixed
  | rooted _ t root ss _ => exact charged_count h live (.rooted t root ss) fixed

theorem charged_run {index : Pose → Nat} {t : Table} {ss : List State} (h : Source w s)
    (live : ∀ x ∈ run (.charged index) t ss, Live w s stamp x)
    (rank : ∀ x ∈ ss, x.held = held) : (run (.charged index) t ss).length ≤ 2736 := by
  apply charged_count (held:=held) h live (.visits t ss)
  clear live
  induction ss generalizing t with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.mem_cons] at rank
    have tail := fun t => ih (t:=t) (fun _ mem => rank _ (Or.inr mem))
    rw [run];dsimp only;split
    · exact tail _
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact rank _ (Or.inl rfl)
      · exact tail _ _ later

theorem charged_layer (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : ChargedAdmitted held xs) : xs.length ≤ 2737 := by
  cases visits with
  | visits _ _ _ rank => exact Nat.le_succ_of_le (charged_run h live rank)
  | rooted _ _ _ _ rank =>
    exact Nat.succ_le_succ (charged_run h (fun _ mem => live _ (List.mem_cons_of_mem _ mem)) rank)

def OpeningAdmitted (xs : List State) := ∃ slot, AdmittedBy (.opening slot) xs

theorem OpeningAdmitted.admitted (h : OpeningAdmitted xs) : Admitted xs := by
  obtain ⟨_,visits⟩ := h
  exact ⟨_,visits⟩

-- No injectivity of the Rust slot layout is needed. Within a geometric
-- code all live targets (and hence all their slots) agree.
private def below (n : Nat) (x : State) := decide (PoseRange.code x.target < n)

private theorem add_slot (slot : Target → Nat) (n i : Nat)
    (same : ∀ x ∈ xs, PoseRange.code x.target = n → slot x.target = i) :
    (xs.filter (below (n+1))).length ≤ (xs.filter (below n)).length +
      (xs.filter (fun x => slot x.target == i)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := ih (fun _ mem => same _ (List.mem_cons_of_mem _ mem))
    have := same x (List.mem_cons_self ..)
    simp only [List.filter_cons,below,decide_eq_true_eq,beq_iff_eq] at step ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem opening_layer (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : OpeningAdmitted xs) : xs.length ≤ 402192 := by
  obtain ⟨slot,seen⟩ := visits
  have count (n : Nat) : (xs.filter (below n)).length ≤ n * 49 := by
    induction n with
    | zero =>
      have empty (ys : List State) : ys.filter (below 0) = [] := by
        induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.filter_cons];simp [show below 0 y = false by simp [below],ih]
      rw [empty];decide
    | succ n ih =>
      obtain ⟨i,same⟩ : ∃ i, ∀ x ∈ xs, PoseRange.code x.target = n → slot x.target = i := by
        by_cases found : ∃ y ∈ xs, PoseRange.code y.target = n
        · obtain ⟨y,mem,eq⟩ := found
          exact ⟨slot y.target,fun x mx e => congrArg slot
            (same_target h (live x mx) (live y mem) (e.trans eq.symm))⟩
        · exact ⟨0,fun x mx e => False.elim (found ⟨x,mx,e⟩)⟩
      rw [Nat.succ_mul]
      exact Nat.le_trans (add_slot slot n i same) (Nat.add_le_add ih (opening_slot seen i))
  have all (ys : List State) (real : ∀ x ∈ ys, Live w s stamp x) :
      ys.filter (below PoseRange.width) = ys := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have yes : below PoseRange.width x := decide_eq_true
        (PoseRange.code_lt (geometry h (real x (List.mem_cons_self ..))).2)
      rw [List.filter_cons,if_pos yes,ih (fun _ mem => real _ (List.mem_cons_of_mem _ mem))]
  have total := count PoseRange.width
  rw [all _ live] at total
  exact total

-- Terminal and instant use the same projection. Only terminal tests the
-- safe countdown; a root queued without that test can consume one blocked key.
def TerminalAdmitted (xs : List State) :=
  ∃ slot, AdmittedBy (.terminal slot) xs ∨ AdmittedBy (.instant slot) xs

theorem TerminalAdmitted.admitted (visits : TerminalAdmitted xs) : Admitted xs := by
  obtain ⟨_,left|right⟩ := visits
  · exact ⟨_,left⟩
  · exact ⟨_,right⟩

private instance (b : Body) : Decidable (Regular b) := by unfold Regular;dsimp only;infer_instance

-- A new low makes the phase regular. On a boundary path even the
-- restored total is a lower bound, despite arbitrary counter offsets.
private theorem boundary (h : Source w s) (a : Live w s stamp q) (edge : ¬Regular q.body) :
    HeightRange.boundaryCode s q < 3091 ∧ s.body.total.val ≤ q.body.total.val := by
  obtain ⟨⟨_,l,rfl⟩,_⟩ := a
  have old := Classical.byContradiction (fun fresh => edge (Altitude.regular h l fresh))
  obtain ⟨_,_,_,total,_⟩ := old
  exact ⟨HeightRange.boundary_lt w s l h.valid (fun inside => edge (interior_regular _ inside)),
    by omega⟩

def projectionWidth (s : State) :=
  PoseRange.width + PoseRange.width * 3091 * (32 - s.body.total.val)

private noncomputable def projectionCode (s q : State) :=
  if Regular q.body then PoseRange.code q.target else
    PoseRange.width + ((PoseRange.code q.target * 3091 + HeightRange.boundaryCode s q) *
      (32 - s.body.total.val) + (q.body.total.val - s.body.total.val))

private theorem projection_lt (h : Source w s) (a : Live w s stamp q) :
    projectionCode s q < projectionWidth s := by
  have slot : PoseRange.code q.target < PoseRange.width := PoseRange.code_lt (geometry h a).2
  unfold projectionCode projectionWidth;split
  · exact Nat.lt_of_lt_of_le slot (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (pair_lt (pair_lt slot (boundary h a ‹_›).1) (by omega)) _

private theorem projection_eq (slot : Target → Nat) (h : Source w s)
    (a : Live w s stamp q) (b : Live w s stamp r) (eq : projectionCode s q = projectionCode s r) :
    projection slot (input q).key = projection slot (input r).key := by
  have left : PoseRange.code q.target < PoseRange.width := PoseRange.code_lt (geometry h a).2
  have right : PoseRange.code r.target < PoseRange.width := PoseRange.code_lt (geometry h b).2
  have target (t : q.target = r.target) : (input q).key.target = (input r).key.target :=
    congrArg (fun t : Target => {t with pose:=t.pose.square}) t
  unfold projectionCode at eq
  split at eq <;> split at eq
  · rename_i x y
    unfold projection;dsimp only
    rw [if_pos (show Regular (input q).key.body from x),
      if_pos (show Regular (input r).key.body from y),target (same_target h a b eq)]
  · rw [eq] at left;exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right ..) left)
  · rw [← eq] at right;exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right ..) right)
  · rename_i x y
    obtain ⟨u,lo⟩ := boundary h a x
    obtain ⟨v,hi⟩ := boundary h b y
    obtain ⟨pos,t⟩ := pair_inj (by omega) (by omega) (Nat.add_left_cancel eq)
    obtain ⟨code,phase⟩ := pair_inj u v pos
    have same := same_target h a b code
    have pose : q.body.pose = r.body.pose := congrArg Target.pose same
    have total : q.body.total = r.body.total := Fin.ext (by omega)
    have height : q.body.y = r.body.y := by
      obtain ⟨⟨_,l,rfl⟩,_⟩ := a
      obtain ⟨⟨_,k,rfl⟩,_⟩ := b
      exact HeightRange.boundary_inj w s l k h.valid (fun i => x (interior_regular _ i))
        (fun i => y (interior_regular _ i)) pose phase
    unfold projection;dsimp only
    rw [if_neg (show ¬Regular (input q).key.body from x),
      if_neg (show ¬Regular (input r).key.body from y),target same]
    simp only [input,Input.key,Body.square,height,pose,total]

theorem terminal_root (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : TerminalAdmitted xs) :
    xs.length ≤ PoseRange.width + PoseRange.width * 3091 * (32 - s.body.total.val) + 1 := by
  change xs.length ≤ projectionWidth s + 1
  obtain ⟨slot,terminal|instant⟩ := visits
  · apply length_of_injection xs (fun q => if q.safe.val = 0 then projectionCode s q + 1 else 0)
    · intro q mem;dsimp only;split
      · exact Nat.succ_lt_succ (projection_lt h (live q mem))
      · exact Nat.succ_pos _
    intro i j eq
    have a := live _ (List.get_mem xs i.val i.isLt)
    have b := live _ (List.get_mem xs j.val j.isLt)
    apply terminal.unique
    simp only [Mode.query,input] at eq ⊢
    split at eq <;> split at eq <;> simp_all only [if_true,if_false,Nat.succ.injEq,
      Nat.succ_ne_zero,not_false_eq_true] <;> first | exact projection_eq slot h a b eq | omega
  · apply Nat.le_succ_of_le
    apply length_of_injection xs (projectionCode s) (fun _ mem => projection_lt h (live _ mem))
    intro i j eq
    exact instant.unique i j (projection_eq slot h (live _ (List.get_mem xs i.val i.isLt))
      (live _ (List.get_mem xs j.val j.isLt)) eq)

def terminalWidth := PoseRange.width + PoseRange.width * 3091 * 32 + 1

theorem terminal_layer (h : Source w s) (live : ∀ x ∈ xs, Live w s stamp x)
    (visits : TerminalAdmitted xs) : xs.length ≤ terminalWidth := by
  apply Nat.le_trans (terminal_root h live visits)
  unfold terminalWidth PoseRange.width;omega

-- Select successful pressure insertions in order, including entries later
-- evicted by retain. Ordinary Exact insertions stay on their own ledger.
def Mode.usesPressure (m : Mode) (x : State) : Bool :=
  match m.query (input x) with
  | .pressure .. => true
  | _ => false

def PressureAdmitted (xs : List State) :=
  ∃ arrival vertex free ys,
    (∀ a b : Input, Regular a.body → Regular b.body → a.target = b.target → vertex a = vertex b) ∧
    AdmittedBy (.exact arrival vertex true free) ys ∧
    ys.filter (Mode.exact arrival vertex true free).usesPressure = xs

private theorem filtered_unique {m : Mode} {ys : List State} (seen : AdmittedBy m ys)
    (test : State → Bool) :
    let zs := ys.filter test
    ∀ i j : Fin zs.length, m.query (input (zs.get i)) = m.query (input (zs.get j)) → i = j := by
  have sep := seen.unique
  clear seen
  induction ys with
  | nil => exact fun i => Fin.elim0 i
  | cons x ys ih =>
    have tail := ih (fun i j eq => Fin.succ_inj.mp (sep i.succ j.succ eq))
    dsimp only;rw [List.filter_cons]
    by_cases keep : test x
    · rw [if_pos keep]
      have fresh (i : Fin (ys.filter test).length) :
          m.query (input ((ys.filter test).get i)) ≠ m.query (input x) := by
        intro eq
        have mem := List.mem_filter.mp (List.get_mem (ys.filter test) i.val i.isLt)
        obtain ⟨j,hit⟩ := List.mem_iff_get.mp mem.1
        rw [← hit] at eq
        exact Fin.succ_ne_zero j (sep j.succ ⟨0,Nat.succ_pos _⟩ eq)
      intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim (fresh _ eq.symm)
      · exact False.elim (fresh _ eq)
      · exact congrArg Fin.succ (tail _ _ eq)
    · rw [if_neg keep];exact tail

private theorem pressure_hit {arrival : Input → Nat → Lane} {vertex : Input → Option Nat}
    {free : Target → Bool} (ok : (Mode.exact arrival vertex true free).usesPressure q) :
    1 < q.safe.val ∧ Regular (input q).key.body ∧
    ∃ i, vertex (input q).key = some i ∧ (Mode.exact arrival vertex true free).query (input q) =
      .pressure i (.ofBody q.body) := by
  by_cases reg : Regular (input q).key.body
  · cases hit : vertex (input q).key with
    | none => simp only [Mode.usesPressure,Mode.query,if_pos reg,hit] at ok
    | some i =>
      by_cases safe : (input q).key.safe.val > 1
      · refine ⟨safe,reg,i,rfl,?_⟩
        simp only [Mode.query,if_pos reg,hit,decide_eq_true safe];rfl
      · simp only [Mode.usesPressure,Mode.query,if_pos reg,hit,decide_eq_false safe,Bool.true_and] at ok
  · simp only [Mode.usesPressure,Mode.query,if_neg reg] at ok

-- Pressure omits total. Setting it to 31 lets the saturated counter
-- encoding retain just the reachable record, turns and resets.
private def saturated (q : State) := {q with body:={q.body with total:=31}}

private theorem fits (h : Source w s) (a : Live w s stamp q) (fresh : ¬CounterRange.Old s q) :
    CounterRange.Fits .saturated .any (saturated q) := by
  obtain ⟨⟨_,l,rfl⟩,_⟩ := a
  obtain ⟨lo,hi,resets,_,up,down⟩ := (Altitude.reaches h l).resolve_left fresh
  exact ⟨⟨lo,hi,resets,Nat.min_le_left ..,up,down⟩,rfl,trivial⟩

private noncomputable instance (s q : State) : Decidable (CounterRange.Old s q) :=
  Classical.propDecidable _

private noncomputable def profile (s q : State) :=
  if CounterRange.Old s q then CounterRange.oldCode s q
  else 184 + CounterRange.code .saturated .any (saturated q)

private def profileWidth := 184 + CounterRange.width .saturated .any

private theorem profile_lt (h : Source w s) (a : Live w s stamp q) :
    profile s q < profileWidth := by
  unfold profile profileWidth;split
  · exact Nat.lt_of_lt_of_le (CounterRange.old_lt ..) (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left (CounterRange.code_lt (fits h a ‹_›)) _

private theorem profile_eq (h : Source w s) (a : Live w s stamp q) (b : Live w s stamp r)
    (pose : q.body.pose = r.body.pose) (eq : profile s q = profile s r) :
    q.body.low = r.body.low ∧ q.body.turns = r.body.turns ∧ q.body.resets = r.body.resets := by
  unfold profile at eq
  split at eq <;> split at eq
  · obtain ⟨l,t,_,z⟩ := CounterRange.old_inj ‹_› ‹_› eq
    exact ⟨l,t,z⟩
  · have := CounterRange.old_lt s q;omega
  · have := CounterRange.old_lt s r;omega
  · obtain ⟨l,t,_,z⟩ := CounterRange.code_inj (fits h a ‹_›) (fits h b ‹_›) pose
      (Nat.add_left_cancel eq)
    exact ⟨l,t,z⟩

-- A pressure query has safe > 1, hence lives in the initial 60 beats.
-- Jointly price the timer and remaining safety levels at that cut.
private def timerSlots (restart : Bool) := TimerRange.windowWidth restart 60

private theorem timer_lt (h : Source w s) (grid : s.now.val%5 = 0) (a : Live w s stamp q)
    (guard : 1 < q.safe.val) :
    TimerRange.code s q < timerSlots (TimerRange.restarted s q) := by
  obtain ⟨⟨on,l,rfl⟩,_⟩ := a
  have early : here (play w s l) - here s ≤ 60 := by
    have := TimerRange.unlocked w s l
    omega
  exact Nat.lt_of_lt_of_le (TimerRange.code_lt_age w s l grid h.start h.stop on)
    (TimerRange.age_window _ early)

private theorem unbroken {l : List Action} (grid : s.now.val%5 = 0)
    (on : (play w s l).done = false) (kept : ¬TimerRange.restarted s (play w s l)) :
    Inherited.Unbroken w s l := by
  rintro ⟨pre,post,rfl,zero⟩
  exact kept (TimerRange.restarted_of_zero w s pre post grid on zero)

private def restartedSlots := profileWidth * timerSlots true

def pressurePerTarget := restartedSlots + Inherited.width * timerSlots false

private noncomputable def pressureCode (s q : State) :=
  if TimerRange.restarted s q then profile s q * timerSlots true + TimerRange.code s q
  else restartedSlots + (Inherited.code s q * timerSlots false + TimerRange.code s q)

private theorem pressure_lt (h : Source w s) (grid : s.now.val%5 = 0) (a : Live w s stamp q)
    (guard : 1 < q.safe.val) : pressureCode s q < pressurePerTarget := by
  have timer := timer_lt h grid a guard
  unfold pressureCode pressurePerTarget;split
  · rename_i yes;rw [yes] at timer
    exact Nat.lt_of_lt_of_le (pair_lt (profile_lt h a) timer) (Nat.le_add_right ..)
  · rename_i no;rw [Bool.eq_false_iff.mpr no] at timer
    exact Nat.add_lt_add_left (pair_lt (Inherited.bound ..) timer) _

private theorem clock_eq (h : Source w s) (grid : s.now.val%5 = 0)
    (a : Live w s stamp q) (b : Live w s stamp r)
    (tag : TimerRange.restarted s q = TimerRange.restarted s r)
    (same : TimerRange.code s q = TimerRange.code s r) : q.body.locking = r.body.locking := by
  obtain ⟨⟨x,l,rfl⟩,u⟩ := a
  obtain ⟨⟨y,k,rfl⟩,v⟩ := b
  exact (TimerRange.injective w s l k grid h.start h.stop x y (u.trans v.symm) tag same).2

private theorem pressure_eq (h : Source w s) (grid : s.now.val%5 = 0)
    (a : Live w s stamp q) (b : Live w s stamp r) (left : 1 < q.safe.val) (right : 1 < r.safe.val)
    (pose : q.body.pose = r.body.pose) (eq : pressureCode s q = pressureCode s r) :
    Pressure.ofBody q.body = Pressure.ofBody r.body := by
  have ta := timer_lt h grid a left
  have tb := timer_lt h grid b right
  have clock := clock_eq h grid a b
  unfold pressureCode at eq
  cases x : TimerRange.restarted s q <;> cases y : TimerRange.restarted s r <;>
    simp only [x,y,if_true,Bool.false_eq_true,if_false] at ta tb eq
  · obtain ⟨hist,timer⟩ := pair_inj ta tb (Nat.add_left_cancel eq)
    have lock := clock (x.trans y.symm) timer
    obtain ⟨⟨on,l,rfl⟩,_⟩ := a
    obtain ⟨⟨live,k,rfl⟩,_⟩ := b
    obtain ⟨low,turns,_,resets⟩ := Inherited.injective h on (unbroken grid on (Bool.eq_false_iff.mp x))
      live (unbroken grid live (Bool.eq_false_iff.mp y)) pose hist
    simp only [Pressure.ofBody,low,turns,resets,lock]
  · have small := pair_lt (profile_lt h b) tb
    rw [← eq] at small;exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right ..) small)
  · have small := pair_lt (profile_lt h a) ta
    rw [eq] at small;exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right ..) small)
  · obtain ⟨hist,timer⟩ := pair_inj ta tb eq
    obtain ⟨low,turns,resets⟩ := profile_eq h a b pose hist
    simp only [Pressure.ofBody,low,turns,resets,clock (x.trans y.symm) timer]

def pressureWidth := PoseRange.width * pressurePerTarget

theorem pressure_layer (h : Source w s) (grid : s.now.val%5 = 0)
    (live : ∀ x ∈ xs, Live w s stamp x) (visits : PressureAdmitted xs) : xs.length ≤ pressureWidth := by
  obtain ⟨arrival,vertex,free,ys,index,seen,rfl⟩ := visits
  have hit := fun x (mem : x ∈ ys.filter (Mode.exact arrival vertex true free).usesPressure) =>
    pressure_hit (List.mem_filter.mp mem).2
  apply length_of_injection _ (fun x => PoseRange.code x.target * pressurePerTarget + pressureCode s x)
  · intro x mem
    have a := live x mem
    exact pair_lt (PoseRange.code_lt (geometry h a).2) (pressure_lt h grid a (hit _ mem).1)
  intro i j eq
  have mi := List.get_mem _ i.val i.isLt
  have mj := List.get_mem _ j.val j.isLt
  have a := live _ mi
  have b := live _ mj
  obtain ⟨left,reg,i',vi,qi⟩ := hit _ mi
  obtain ⟨right,ok,j',vj,qj⟩ := hit _ mj
  obtain ⟨code,bill⟩ := pair_inj (pressure_lt h grid a left) (pressure_lt h grid b right) eq
  have same := same_target h a b code
  have target := congrArg (fun t : Target => {t with pose:=t.pose.square}) same
  have v := index _ _ reg ok target
  rw [vi,vj] at v
  apply filtered_unique seen _ i j
  rw [qi,qj,Option.some.inj v,pressure_eq h grid a b left right (congrArg Target.pose same) bill]

-- Only charge the pressure budget for that arm of last_wait. The other
-- arrivals still use Exact lanes and need their own bound.
theorem last_wait {arrival : Input → Nat → Lane} {vertex : Input → Option Nat}
    {free : Target → Bool} (h : Source w s) (grid : s.now.val%5 = 0)
    (live : ∀ x ∈ xs, Live w s stamp x) (seen : AdmittedBy (.exact arrival vertex true free) xs)
    (index : ∀ a b : Input, Regular a.body → Regular b.body → a.target = b.target → vertex a = vertex b) :
    xs.length ≤ pressureWidth + (xs.filter (fun x =>
      !(Mode.exact arrival vertex true free).usesPressure x)).length := by
  let m := Mode.exact arrival vertex true free
  have count : (xs.filter m.usesPressure).length ≤ pressureWidth :=
    pressure_layer h grid (fun _ mem => live _ (List.mem_filter.mp mem).1)
      ⟨arrival,vertex,free,xs,index,seen,rfl⟩
  have both (ys : List State) : ys.length = (ys.filter m.usesPressure).length +
      (ys.filter (fun x => !m.usesPressure x)).length := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases e : m.usesPressure y <;> simp [List.filter_cons,e,ih] <;> omega
  exact Nat.le_trans (Nat.le_of_eq (both xs)) (Nat.add_le_add_right count _)

-- A single Rust row may merge several geometric targets. This independent
-- row bound needs no injectivity or shape restriction on vertex_of.
def Mode.pressureAt (m : Mode) (v : Nat) (x : State) : Bool :=
  match m.query (input x) with
  | .pressure i _ => i == v
  | _ => false

def pressureRowWidth := 41 * 64 * 16 * (timerSlots true + timerSlots false)

theorem pressure_vertex {arrival : Input → Nat → Lane} {vertex : Input → Option Nat}
    {free : Target → Bool} (h : Source w s) (grid : s.now.val%5 = 0)
    (live : ∀ x ∈ xs, Live w s stamp x) (seen : AdmittedBy (.exact arrival vertex true free) xs)
    (v : Nat) : (xs.filter ((Mode.exact arrival vertex true free).pressureAt v)).length ≤
      pressureRowWidth := by
  let m := Mode.exact arrival vertex true free
  let ys := xs.filter (m.pressureAt v)
  let clock (q : State) := if TimerRange.restarted s q then TimerRange.code s q
    else timerSlots true + TimerRange.code s q
  have row (q : State) (mem : q ∈ ys) :
      Live w s stamp q ∧ m.query (input q) = .pressure v (.ofBody q.body) ∧
      TimerRange.code s q < timerSlots (TimerRange.restarted s q) ∧
      clock q < timerSlots true + timerSlots false := by
    obtain ⟨present,test⟩ := List.mem_filter.mp mem
    have selected : m.usesPressure q := by
      unfold Mode.usesPressure;unfold Mode.pressureAt at test
      cases e : m.query (input q) <;> first | rfl | rw [e] at test;contradiction
    obtain ⟨guard,_,i,_,query⟩ := pressure_hit selected
    change m.query (input q) = _ at query
    simp only [Mode.pressureAt,query,beq_iff_eq] at test
    have a := live _ present
    have timer := timer_lt h grid a guard
    refine ⟨a,by rw [query,test],timer,?_⟩
    cases e : TimerRange.restarted s q <;> simp only [clock,e,if_true,Bool.false_eq_true,if_false] at timer ⊢
    · exact Nat.add_lt_add_left timer _
    · exact Nat.lt_of_lt_of_le timer (Nat.le_add_right ..)
  change ys.length ≤ pressureRowWidth
  apply length_of_injection ys (fun q => ((lowCode s q * 64 + q.body.turns.val) * 16 +
    q.body.resets.val) * (timerSlots true + timerSlots false) + clock q)
  · intro q mem
    obtain ⟨a,_,_,t⟩ := row _ mem
    exact pair_lt (pair_lt (pair_lt (low_lt h a) q.body.turns.isLt) q.body.resets.isLt) t
  intro i j eq
  obtain ⟨a,qi,ti,ci⟩ := row _ (List.get_mem ys i.val i.isLt)
  obtain ⟨b,qj,tj,cj⟩ := row _ (List.get_mem ys j.val j.isLt)
  obtain ⟨hist,timer⟩ := pair_inj ci cj eq
  obtain ⟨prior,resets⟩ := pair_inj (ys.get i).body.resets.isLt (ys.get j).body.resets.isLt hist
  obtain ⟨low,turns⟩ := pair_inj (ys.get i).body.turns.isLt (ys.get j).body.turns.isLt prior
  have lock : (ys.get i).body.locking = (ys.get j).body.locking := by
    cases x : TimerRange.restarted s (ys.get i) <;> cases y : TimerRange.restarted s (ys.get j) <;>
      simp only [clock,x,y,if_true,Bool.false_eq_true,if_false] at ti tj timer
    · exact clock_eq h grid a b (x.trans y.symm) (Nat.add_left_cancel timer)
    · omega
    · omega
    · exact clock_eq h grid a b (x.trans y.symm) timer
  apply filtered_unique seen (m.pressureAt v) i j
  rw [qi,qj]
  simp only [Pressure.ofBody,low_inj h a b low,turns,resets,lock]

end FirstLock.VisitCost
