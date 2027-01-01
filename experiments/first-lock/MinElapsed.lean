import SliceDrift

/- Non-opening extensions differ only in which reset-gated plunges they
   offer. Keep their original order: a change later overwritten by another
   minimum is still a dependency. Drift uses the full stable-age bound. -/
namespace FirstLock.Suffix.MinElapsed

variable {d : Slice} {v : Target} {a b n : Nat}

private theorem later (shape : Profile d) (le : a ≤ b) (hi : b < d.build.floors)
    (pass : d.floors a v < 15) : d.floors b v < 15 := by
  induction b with
  | zero => rwa [show a = 0 by omega] at pass
  | succ b ih =>
    by_cases eq : a = b+1
    · rwa [eq] at pass
    · exact Nat.lt_of_le_of_lt (shape.floors b hi v) (ih (by omega) (by omega))

-- The while loop, with fuel = clipped floor index - current min_elapsed.
def scan (d : Slice) (v : Target) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel+1 => if d.floors start v < 15 then start else scan d v (start+1) fuel

private theorem grows (d : Slice) (v : Target) (start fuel : Nat) :
    start ≤ scan d v start fuel := by
  induction fuel generalizing start with
  | zero => exact Nat.le_refl _
  | succ fuel ih => rw [scan];split <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt (ih _)

private theorem shorter (shape : Profile d) (le : b ≤ n) (hi : a+n < d.build.floors)
    (pass : d.floors (a+n) v < 15) (keep : scan d v a n ≤ a+b) :
    d.floors (a+b) v < 15 ∧ scan d v a b = scan d v a n := by
  induction n generalizing a b with
  | zero => rw [show b = 0 by omega];exact ⟨pass,rfl⟩
  | succ n ih =>
    rw [scan] at keep ⊢
    split at keep <;> rename_i test
    · refine ⟨later shape (by omega) (by omega) test,?_⟩
      cases b <;> simp only [scan,if_pos test]
    · have := grows d v (a+1) n
      cases b with
      | zero => omega
      | succ b =>
        rw [scan,if_neg test,if_neg test]
        simpa only [Nat.add_right_comm a 1,Nat.add_assoc] using
          ih (a:=a+1) (b:=b) (by omega) (by omega)
            (by rw [show a+1+n = a+(n+1) by omega];exact pass) (by omega)

def relax (old alt : Need) : Need :=
  ⟨min (min old.fresh alt.fresh) alt.immune,min old.immune alt.immune⟩

abbrev Work := SliceDrift.Table × Nat

-- Unconditional plunges (new low or direct goal) use .fixed, not .floor.
-- Natural hits and early breaks at ANY can use .fixed any: further minima
-- cannot change either lane there, hence cannot create a dependency.
def step (d : Slice) (i : Nat) (w : Work) (item : Target × Offer) : Work :=
  let v := item.1
  let update (m : Need) : SliceDrift.Table := fun q => if q = v then relax (w.1 v) m else w.1 q
  match item.2 with
  | .floor m =>
    if d.floors i v < 15 ∧ relax (w.1 v) m ≠ w.1 v then
      (update m,scan d v w.2 (i-w.2))
    else w
  | other => (update (other.value d v ⟨false,i⟩),w.2)

private theorem monotone (d : Slice) (i : Nat) (w : Work) (item : Target × Offer) :
    w.2 ≤ (step d i w item).2 := by
  rcases item with ⟨v,o⟩
  cases o <;> try exact Nat.le_refl _
  simp only [step];split
  · exact grows ..
  · exact Nat.le_refl _

private theorem same_step (shape : Profile d) (le : a ≤ b) (hi : b < d.build.floors)
    (w : Work) (item : Target × Offer) (keep : (step d b w item).2 ≤ a) :
    step d a w item = step d b w item := by
  rcases item with ⟨v,o⟩
  cases o <;> try rfl
  simp only [step] at keep ⊢
  split at keep <;> rename_i rule
  · have start := grows d v w.2 (b-w.2)
    have eq : w.2+(b-w.2) = b := by omega
    obtain ⟨pass,scanEq⟩ := shorter (a:=w.2) (n:=b-w.2) (b:=a-w.2) (v:=v)
      shape (by omega) (by omega) (by rw [eq];exact rule.1) (by omega)
    rw [show w.2+(a-w.2) = a by omega] at pass
    rw [if_pos rule,if_pos (And.intro pass rule.2),scanEq]
  · rw [if_neg rule,if_neg (fun h => rule ⟨later shape le hi h.1,h.2⟩)]

-- Equality includes the recorded dependency itself, so a retained row
-- remains reusable when through is called again with a shorter deadline.
theorem replay (shape : Profile d) (le : a ≤ b) (hi : b < d.build.floors)
    (xs : List (Target × Offer)) (w : Work) (keep : (xs.foldl (step d b) w).2 ≤ a) :
    xs.foldl (step d a) w = xs.foldl (step d b) w := by
  have mono (z : Work) (ys : List (Target × Offer)) : z.2 ≤ (ys.foldl (step d b) z).2 := by
    induction ys generalizing z with
    | nil => exact Nat.le_refl _
    | cons x ys ih => exact Nat.le_trans (monotone d b z x) (ih _)
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons] at keep ⊢
    rw [same_step shape le hi w x (Nat.le_trans (mono _ xs) keep)]
    exact ih _ keep

structure Plan where
  start : SliceDrift.Table
  offers : List (Target × Offer)
  active : List Target
  close : SliceDrift.Table → SliceDrift.Table

def Plan.run (p : Plan) (d : Slice) (i : Nat) : Level × Nat :=
  let w := p.offers.foldl (step d i) (p.start,1)
  let only := !d.boundary && p.active.all fun v => decide (w.1 v = never) || v.held
  (⟨p.close w.1,only⟩,w.2)

theorem earlier (shape : Profile d) (p : Plan) (elapsed : Nat)
    (keep : (p.run d (d.build.floors-1)).2 ≤ elapsed) :
    p.run d (min elapsed (d.build.floors-1)) = p.run d (d.build.floors-1) := by
  by_cases late : d.build.floors-1 ≤ elapsed
  · rw [Nat.min_eq_right late]
  · rw [Nat.min_eq_left (by omega)]
    unfold Plan.run
    rw [replay shape (Nat.le_of_not_ge late) (by omega) p.offers (p.start,1) keep]

-- With the same shorter levels, the initial carry, ordered offers,
-- active set and close queue all depend only on the non-opening flag.
-- A compressed level instead stores floors.len().saturating_sub(1).
def Recorded (d : Slice) (r : Rows) (i debt : Nat) :=
  debt = d.build.floors-1 ∨ ∃ p : Plan,
    debt = (p.run d (d.build.floors-1)).2 ∧
    ∀ elapsed, 0 < elapsed →
      d.build.extend i (age d.build.floors elapsed) (fun j => r j.val) =
        (p.run d (min elapsed (d.build.floors-1))).1

variable {r : Rows} {i debt cut : Nat}

theorem retime (shape : Profile d) (tag : Recorded d r i debt)
    (live : i < cut) (enough : debt ≤ cut-i) :
    d.build.extend i (d.build.stable i) (fun j => r j.val) =
      d.build.extend i (d.build.tight cut i) (fun j => r j.val) := by
  have stable : d.build.floors-1 ≤ prefixLen d.build.floors := Nat.le_max_right ..
  have pos : 0 < prefixLen d.build.floors := Nat.le_max_left ..
  rcases tag with drift|⟨p,eq,run⟩
  · rw [Builder.tight,stable_age _ _ (by unfold prefixLen;omega)];rfl
  · rw [Builder.stable,Builder.tight,run _ pos,run _ (by omega),Nat.min_eq_right stable,
      earlier shape p _ (by rwa [← eq])]

-- Ascending scan: once a row fails the test, all longer rows depend on
-- a prefix we no longer have. Index cut (the opening) is never scanned.
def scanRows (debt : Nat → Nat) (cut settled : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let k := scanRows debt cut settled j
    if k = j ∧ (j+1 ≤ settled ∨ debt (j+1) ≤ cut-(j+1)) then j+1 else k

variable {c : Cache} {tags : Nat → Nat}

private theorem scanned (tags : Nat → Nat) (cut settled n : Nat) :
    let keep := scanRows tags cut settled n
    keep ≤ n ∧ ∀ i, settled < i → i ≤ keep → tags i ≤ cut-i := by
  induction n with
  | zero => simp only [scanRows];exact ⟨Nat.le_refl _,fun _ _ _ => by omega⟩
  | succ j ih =>
    dsimp only at ih
    rw [scanRows];dsimp only;split
    · rename_i ok
      refine ⟨Nat.le_refl _,fun i lo hi => ?_⟩
      by_cases top : i = j+1
      · subst i;exact ok.2.resolve_left (by omega)
      · exact ih.2 _ lo (by omega)
    · exact ⟨Nat.le.step ih.1,ih.2⟩

def keep (d : Slice) (c : Cache) (tags : Nat → Nat) (cut : Nat) :=
  scanRows tags cut (cut-prefixLen d.build.floors) (min c.shared (cut-1))

def through (d : Slice) (c : Cache) (tags : Nat → Nat) (cut : Nat) : Cache :=
  let k := keep d c tags cut
  ⟨max k (cut-prefixLen d.build.floors),d.build.grow c.rows k (d.build.tight cut) (cut-k)⟩

-- Agreement with a cold run is preserved by an ordinary extension.
private theorem resume {p : Builder} {clock : Nat → Age} {ref : Rows} {k : Nat}
    (cold : Built p ref clock cut) (init : ∀ i, i ≤ k → r i = ref i)
    (n : Nat) (hi : k+n ≤ cut) :
    ∀ i, i ≤ k+n → p.grow r k clock n i = ref i := by
  induction n with
  | zero => exact init
  | succ n ih =>
    intro i le
    rw [Builder.grow];dsimp only;split
    · rename_i eq
      have same : (fun j : Fin (k+n+1) => p.grow r k clock n j.val) = (fun j => ref j.val) :=
        funext fun j => ih (by omega) _ (by omega)
      rw [same,eq,← cold.level _ (by omega) (by omega)]
    · exact ih (by omega) _ (by omega)

theorem through_exact (shape : Profile d) (shared : Shared d.build c)
    (record : ∀ i, 0 < i → i ≤ c.shared → Recorded d c.rows i (tags i)) (cut : Nat) :
    Shared d.build (through d c tags cut) ∧
    ∀ i, i ≤ cut → (through d c tags cut).rows i = d.build.cold (d.build.tight cut) cut i := by
  let k := keep d c tags cut
  let settled := cut-prefixLen d.build.floors
  let next := through d c tags cut
  let ref := d.build.cold (d.build.tight cut) cut
  have cold : Built d.build ref (d.build.tight cut) cut := cold_built ..
  have ok : k ≤ min c.shared (cut-1) ∧ ∀ i, settled < i → i ≤ k → tags i ≤ cut-i :=
    scanned tags cut settled _
  have stable (i : Nat) (pos : 0 < i) (low : i ≤ settled) :
      d.build.tight cut i = d.build.stable i := by
    apply stable_age;dsimp only [settled] at low;omega
  have init (i : Nat) : i ≤ k → c.rows i = ref i := by
    induction i using Nat.strongInductionOn with
    | ind i ih =>
      intro hi
      by_cases z : i = 0
      · subst i;exact shared.terminal.trans cold.terminal.symm
      have prev : (fun j : Fin i => c.rows j.val) = (fun j => ref j.val) :=
        funext fun j => ih _ j.isLt (by omega)
      rw [shared.level i (by omega) (by omega),cold.level i (by omega) (by omega),← prev]
      by_cases low : i ≤ settled
      · rw [stable i (by omega) low]
      · exact retime shape (record i (by omega) (by omega)) (by omega) (ok.2 i (by omega) hi)
  have same : ∀ i, i ≤ cut → next.rows i = ref i := by
    have h := resume cold init (cut-k) (by omega)
    rwa [Nat.add_sub_of_le (by omega : k ≤ cut)] at h
  refine ⟨⟨(same 0 (Nat.zero_le _)).trans cold.terminal,?_⟩,same⟩
  intro i pos hi
  change i ≤ max k settled at hi
  have short : i ≤ cut := by dsimp only [settled] at hi;omega
  change next.rows i = d.build.extend i _ (fun j => next.rows j.val)
  by_cases low : i ≤ settled
  · have prev : (fun j : Fin i => next.rows j.val) = (fun j => ref j.val) :=
      funext fun j => same _ (by omega)
    rw [same _ short,prev,← stable i pos low,← cold.level i pos short]
  · have kept (j : Nat) (le : j ≤ i) : next.rows j = c.rows j :=
      (same _ (by omega)).trans (init j (by omega)).symm
    have prev : (fun j : Fin i => next.rows j.val) = (fun j => c.rows j.val) :=
      funext fun j => kept _ (by omega)
    rw [kept _ (Nat.le_refl _),prev,← shared.level i pos (by omega)]

theorem through_sound {u : Agenda.Window} {inside : State → Bool}
    (setup : Setup u d inside) (shared : Shared d.build c)
    (record : ∀ i, 0 < i → i ≤ c.shared → Recorded d c.rows i (tags i))
    (checks : Local u d (d.build.cold (d.build.tight (limit u)) (limit u))
      (d.build.tight (limit u)) inside) :
    Agenda.Sound (installed u d (through d c tags (limit u)).rows) :=
  sound setup (tight_dated ..) checks (cold_built ..).terminal
    (through_exact setup.ctx.shape shared record _).2

end FirstLock.Suffix.MinElapsed
