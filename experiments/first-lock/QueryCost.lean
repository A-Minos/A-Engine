import MinElapsed
import Lifetime

/- The outer loops of Search::run. Times here are relative replay beats.
   Count even failed probes, clipped intervals and interrupted sweeps.
   The trace forgets geometry and the identity of keys, not the consumption
   of pending batches and live signatures. All bounds apply to prefixes.
   Count logical calls, layers and edges. Not included: geometric witness
   generation (direct_locks, forecast and launch), table internals except the
   final-turn queues, allocation, sorting, visit and hash-table costs. -/
namespace FirstLock.QueryCost

structure Clock where
  safe : Fin 8
  stable : Nat

structure Window where
  start : Nat
  launch : Bool -- first_cuts forces a singleton at or after unlock
  firstSlam : Option Nat

-- cap = min(deadline, next pending beat - 1). firstSlam is the result
-- of the safety-only query through the previous beat, if made. It can
-- only tighten the window. stable is fixed at query entry, not recomputed
-- on each hit; gravity itself need not stay constant after this marker.
def Window.last (w : Window) (c : Clock) (cap : Nat) : Nat :=
  let top := if w.launch then w.start else if w.start ≤ c.stable then c.stable else w.start*2
  let limit := min cap top
  if w.start < c.safe.val then
    min (min limit (c.safe.val-1)) (max w.start (w.firstSlam.getD limit))
  else limit

def check (c : Clock) (last i : Nat) :=
  if last < c.safe.val then i else min last (i*2)

-- Relative last cut. The Rust window may look past the last live state
-- when it doubles. The caller's inclusive deadline still wins.
def horizon (deadline : Nat) := min deadline (2*(Lifetime.limit+1))

def clock (s : State) : Clock :=
  let stable := max (7201*50-s.now.val) (50-s.now.val%50)
  ⟨s.safe,(stable-1)/5⟩

-- Pending timestamps are u16. Beyond those and the opening, a restart
-- requires a hit, or survives has found a live prefix or a later lock.
inductive Launch (g : World) (s : State) (i : Nat) : Prop where
  | opening : i ≤ 11 → Launch g s i
  | pending (beat : Fin 65536) : i ≤ beat.val → Launch g s i
  | hit (l : List Action) : (Agenda.play g s l).locked →
      Agenda.here s + i ≤ Agenda.here (Agenda.play g s l) → Launch g s i
  | live (l : List Action) : (Agenda.play g s l).done = false →
      Agenda.here s + i ≤ Agenda.here (Agenda.play g s l) + 1 → Launch g s i

theorem Launch.bound {g : World} {s : State} {w : Window} {cap deadline : Nat}
    (h : Launch g s w.start) (src : Lifetime.Source g s) (limit : cap ≤ deadline) :
    w.last (clock s) cap ≤ horizon deadline := by
  have hi : w.start ≤ Lifetime.limit+1 := by
    cases h with
    | opening | pending => have : 65535 ≤ Lifetime.limit := by decide
                           omega
    | hit l => have := Lifetime.horizon src l;omega
    | live l on => have := Lifetime.alive src l on;unfold Lifetime.limit;omega
  have stable : (clock s).stable ≤ 72010 := by simp only [clock];omega
  have full : 72010 ≤ Lifetime.limit := by decide
  unfold Window.last horizon;dsimp only
  split <;> split <;> first | omega | split <;> omega

-- Subsequent checks in the *same* Slice. Only a miss with room left
-- advances to another such check. In particular, after the stable interval
-- a doubled hard-drop window cannot be reused for another doubling.
inductive Inside (c : Clock) (w : Window) (cap : Nat) : Nat → Prop where
  | start : 0 < w.start → w.start ≤ cap → (w.launch → w.start ≤ 10) →
      Inside c w cap w.start
  | more {i : Nat} : Inside c w cap i → check c (w.last c cap) i < w.last c cap →
      Inside c w cap (check c (w.last c cap) i + 1)

variable {c : Clock} {w : Window} {cap i T K : Nat}

private theorem Inside.shape (h : Inside c w cap i) :
    0 < i ∧ i ≤ w.last c cap ∧ w.last c cap ≤ cap ∧
    (w.last c cap < c.safe.val ∨ w.last c cap = cap ∨ w.last c cap = c.stable ∨
      w.last c cap = i*2 ∨ (w.last c cap = i ∧ i ≤ 10)) := by
  induction h with
  | start pos room early =>
    unfold Window.last;dsimp only
    cases launch : w.launch
    · simp only [Bool.false_eq_true,if_false];split <;> split <;> omega
    · have := early launch
      simp only [if_true];split <;> omega
  | more _ next ih =>
    unfold check at *;split at next <;> split <;> omega

-- Pay each check for every layer from zero, not just the new suffix.
-- Doubled misses pay out of the distance to T. A miss clipped by stable
-- or by cap crosses that marker once. The last term covers singleton
-- checks at the first ten cuts, including every natural-lock check.
private def reserve (T stable cap i : Nat) :=
  2*(T+1-i) + (if i ≤ stable then T+1 else 0) +
    (if i ≤ cap then T+1 else 0) + 9*(11-i)

def phase (T : Nat) := 4*(T+1)+90

private theorem ceiling (T stable cap i : Nat) (pos : 0 < i) :
    reserve T stable cap i ≤ phase T := by
  unfold reserve phase;split <;> split <;> omega

private theorem reserve_mono (T stable cap cap' i k : Nat) (later : i ≤ k) :
    (cap = cap' → reserve T stable cap' k ≤ reserve T stable cap i) ∧
    reserve T stable cap' k ≤ reserve T stable cap i + (T+1) := by
  have marker (m : Nat) : (if k ≤ m then T+1 else 0) ≤ (if i ≤ m then T+1 else 0) :=
    by split <;> split <;> omega
  have := marker stable
  unfold reserve;constructor
  · rintro rfl;have := marker cap;omega
  · have h : (if k ≤ cap' then T+1 else 0) ≤ T+1 := by split <;> omega
    omega

private theorem Inside.reasons (h : Inside c w cap i) :
    let j := check c (w.last c cap) i
    j = i*2 ∨ j = c.stable ∨ j = cap ∨ (j = i ∧ i ≤ 10) := by
  have := h.shape
  dsimp only [check];split <;> omega

private theorem Inside.progress (h : Inside c w cap i) (lim : w.last c cap ≤ T) :
    let j := check c (w.last c cap) i
    i ≤ j ∧ j ≤ T ∧ j+1 + reserve T c.stable cap (j+1) ≤ reserve T c.stable cap i := by
  have lo := h.shape.2.1
  let j := check c (w.last c cap) i
  have range : i ≤ j ∧ j ≤ w.last c cap := by dsimp only [j,check];split <;> omega
  have why := h.reasons
  have marker (m : Nat) :
      (if j+1 ≤ m then T+1 else 0) + (if j = m then T+1 else 0) ≤
      (if i ≤ m then T+1 else 0) := by split <;> split <;> split <;> omega
  have stable := marker c.stable
  have gate := marker cap
  refine ⟨range.1,Nat.le_trans range.2 lim,?_⟩
  change j+1 + reserve T c.stable cap (j+1) ≤ _
  unfold reserve
  rcases why with eq|eq|eq|short
  · omega
  · rw [if_pos eq] at stable;omega
  · rw [if_pos eq] at gate;omega
  · omega

-- During safety Exact can tighten the labels multiple times within one
-- pass. Each element encodes (number removed since target_count - 1);
-- unmatched removals are counted separately at pass exit.
def removed : List Nat → Nat
  | [] => 0
  | n::ns => n+1 + removed ns

private theorem rebuilds (ns : List Nat) : ns.length ≤ removed ns := by
  induction ns <;> simp only [List.length,removed] <;> omega

-- The fixed-cut attempt, then (only on a miss) the sweep. Each calls
-- Slice::next, optionally Sample, then Exact unless Sample settled a key.
-- A second next starts at the previous cut + 1. Thus through the final
-- candidate k the two scans together inspect i..k, without overlap.
-- floor is the local lower bound required of each successful Exact,
-- including deferred natural locks. See Agenda.next_cut and scan_correct.
inductive Outcome (i j : Nat) where
  | miss
  | sample (cut extra : Nat) (lo : i ≤ cut) (hi : cut ≤ j)
  | exact (cut hit rest : Nat) (updates : List Nat)
      (lo : i ≤ cut) (floor : cut ≤ hit) (hi : hit ≤ j)
      (won : 0 < removed updates + rest)

variable {j : Nat}

def Outcome.paid : Outcome i j → Nat
  | .miss => 0
  | .sample _ n .. => n+1
  | .exact _ _ rest ns .. => removed ns + rest

def Outcome.refined : Outcome i j → Nat
  | .exact _ _ _ ns .. => ns.length
  | _ => 0

def Outcome.scanned : Outcome i j → Nat
  | .miss => j+1-i
  | .sample cut .. | .exact cut .. => cut+1-i

def Outcome.next (natural : Bool) : Outcome i j → Nat
  | .miss => j+1
  | .sample cut .. => cut
  | .exact cut hit .. => if natural then cut+1 else hit

private theorem Outcome.account (o : Outcome i j) (natural : Bool) (lo : i ≤ j) (hi : j ≤ T) :
    i ≤ o.next natural ∧ 0 < o.scanned ∧ o.refined ≤ o.paid ∧
    o.scanned + (T+1-o.next natural) ≤ T+1-i + o.paid ∧
    (o.paid = 0 → o.next natural = j+1) := by
  cases o with
  | miss => simp [next,scanned,refined,paid];omega
  | sample => simp [next,scanned,refined,paid];omega
  | exact _ _ _ ns =>
    have := rebuilds ns
    simp only [next,scanned,refined,paid];split <;> omega

-- Count extend calls and the possible min_elapsed comparisons separately.
-- Use the actual rollback test, with arbitrary tags. Above settled
-- even a tag on the first scanned row can invalidate the entire tail.
open Suffix.MinElapsed (scanRows)

private theorem kept (tags : Nat → Nat) (cut settled n : Nat) :
    min settled n ≤ scanRows tags cut settled n ∧ scanRows tags cut settled n ≤ n := by
  induction n with
  | zero => simp [scanRows]
  | succ n ih =>
    rw [scanRows];dsimp only;split
    · omega
    · rename_i stop
      have : settled < n+1 := by
        apply Nat.lt_of_not_le
        intro high
        exact stop ⟨by omega,Or.inl high⟩
      omega

def through (p cut shared : Nat) (tags : Nat → Nat) : Nat × Nat :=
  let k := scanRows tags cut (cut-p) (min shared (cut-1))
  (cut-k,max k (cut-p))

private theorem through_fee (p cut shared : Nat) (tags : Nat → Nat) (pos : 0 < p) :
    (through p cut shared tags).1 ≤ cut ∧
    (through p cut shared tags).1 ≤ max (cut-shared) p ∧
    cut-p ≤ (through p cut shared tags).2 := by
  have := kept tags cut (cut-p) (min shared (cut-1))
  dsimp only [through];omega

-- On a loose rejection no rollback occurs. A loose hit calls through
-- even when the resulting tight probe fails. A direct through (.last)
-- skips the loose probe. These choices can vary at every cut.
inductive Visit where
  | reject
  | retry (tags : Nat → Nat)
  | last (tags : Nat → Nat)

def Visit.work (p cut shared : Nat) : Visit → Nat × Nat
  | .reject => (cut-shared,cut)
  | .retry tags =>
    let v := through p cut cut tags
    (cut-shared+v.1,v.2)
  | .last tags => through p cut shared tags

private theorem Visit.fee (v : Visit) (p cut shared : Nat) (pos : 0 < p) :
    (v.work p cut shared).1 ≤ 2*cut ∧
    (v.work p cut shared).1 ≤ cut-shared+p ∧ cut-p ≤ (v.work p cut shared).2 := by
  cases v with
  | reject => dsimp only [work];omega
  | retry tags => have := through_fee p cut cut tags pos;dsimp only [work];omega
  | last tags => have := through_fee p cut shared tags pos;dsimp only [work];omega

-- When first_slam = p, loose rows can all require elapsed p. Before
-- activation, every loose hit can then cost two full builds. This is a
-- cache example, not a claim that every cut can pass the loose gates.
theorem late_rollback (p cut : Nat) (pos : 0 < p) (late : cut ≤ p) :
    Visit.work p cut 0 (.retry (fun _ => p)) = (2*cut,0) := by
  have lost (n : Nat) : scanRows (fun _ => p) cut 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scanRows,ih];dsimp only
      split
      · rename_i ok
        omega
      · rfl
  dsimp only [Visit.work,through]
  rw [Nat.sub_eq_zero_of_le late,lost];congr 1 <;> omega

-- The second next starts at the following cut without changing the
-- slice. Its optional final through(check) is charged in the base case.
def extensions (p j : Nat) (sweep : Option (Nat → Nat)) : Nat → Nat → List Visit → Nat
  | _,shared,[] => match sweep with
    | none => 0
    | some tags => (through p j shared tags).1
  | i,shared,v::vs =>
    let step := v.work p i shared
    step.1 + extensions p j sweep (i+1) step.2 vs

theorem extensions_bound (p j : Nat) (sweep : Option (Nat → Nat)) (i shared : Nat)
    (vs : List Visit) (pos : 0 < p) (someCut : vs ≠ []) (room : i+vs.length ≤ j+1) :
    extensions p j sweep i shared vs ≤ (2*vs.length+1)*j ∧
    extensions p j sweep i shared vs ≤ j-i + (i-shared) + 2*vs.length*p := by
  induction vs generalizing i shared with
  | nil => exact False.elim (someCut rfl)
  | cons v vs ih =>
    obtain ⟨coarse,fee,next⟩ := v.fee p i shared pos
    rw [extensions];dsimp only
    rw [List.length_cons] at room ⊢
    by_cases done : vs = []
    · subst vs
      simp only [List.length_nil,extensions,Nat.reduceAdd,Nat.reduceMul,Nat.zero_add]
      cases sweep with
      | none => dsimp only;omega
      | some tags =>
        have := through_fee p j (v.work p i shared).2 tags pos
        dsimp only;omega
    · have := ih (i+1) (v.work p i shared).2 done (by omega)
      have len : 0 < vs.length :=
        Nat.pos_of_ne_zero (fun h => done (List.length_eq_zero.mp h))
      simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at *
      omega

-- through examines settled+1..=shared before rebuilding. Charge the
-- whole range even when the first invalid dependency stops the scan.
private def reads (p cut shared : Nat) := min shared (cut-1) - (cut-p)

private def tagChecks (p j : Nat) (sweep : Option (Nat → Nat)) : Nat → Nat → List Visit → Nat
  | _,shared,[] => if sweep.isSome then reads p j shared else 0
  | i,shared,v::vs =>
    let cost := match v with
      | .reject => 0
      | .retry _ => reads p i i
      | .last _ => reads p i shared
    cost + tagChecks p j sweep (i+1) (v.work p i shared).2 vs

private theorem tag_limit (p j : Nat) (sweep : Option (Nat → Nat)) (i shared : Nat)
    (vs : List Visit) (room : i+vs.length ≤ j+1) :
    tagChecks p j sweep i shared vs ≤ (vs.length+1)*(min j p-1) := by
  induction vs generalizing i shared with
  | nil =>
    simp only [tagChecks,List.length_nil,Nat.zero_add,Nat.one_mul,reads]
    split <;> omega
  | cons v vs ih =>
    rw [List.length_cons] at room
    have tail := ih (i+1) (v.work p i shared).2 (by omega)
    rw [tagChecks,List.length_cons,Nat.succ_mul (vs.length+1),Nat.add_comm]
    apply Nat.add_le_add tail
    cases v <;> dsimp only [reads] <;> omega

structure Sharing (n : Nat) where
  floorLen : Nat
  firstSlam : Option Nat
  shared : Nat
  visits : List Visit
  scanned : visits.length = n
  sweep : Option (Nat → Nat)

def Sharing.span (a : Sharing n) :=
  max 1 (max (a.floorLen-1) (a.firstSlam.getD 0))

def Sharing.work (a : Sharing n) (i j : Nat) :=
  extensions a.span j a.sweep i a.shared a.visits

-- In particular, finite SDF leaves floors empty. Without a new slam
-- inside the horizon only the opening can differ from the shared rows.
theorem Sharing.opening_only (a : Sharing n) (floors : a.floorLen ≤ 2)
    (slam : a.firstSlam.getD 0 ≤ 1) : a.span = 1 := by
  unfold span;omega

structure Cursor where
  beat : Nat
  cap : Nat
  pending : Nat -- signatures, not BTreeMap keys
  live : Nat
  left : Nat -- remaining first cuts
  armed : Bool := true -- the one-shot unlock probe has not been consumed

-- Padded counters. layers pays for *one* call up to each check; the
-- multiplicities of Sample, Exact and survives are applied separately.
structure Counts where
  layers : Nat := 0
  checks : Nat := 0
  cuts : Nat := 0
  slices : Nat := 0
  refined : Nat := 0
  settled : Nat := 0
  waits : Nat := 0
  unlocks : Nat := 0
  extended : Nat := 0
  peak : Nat := 0
  tags : Nat := 0
  survivals : Nat := 0
  late : Nat := 0
  pendingPeak : Nat := 0 -- largest cap at a probe with pending keys

def Counts.plus (x y : Counts) : Counts :=
  ⟨x.layers+y.layers,x.checks+y.checks,x.cuts+y.cuts,x.slices+y.slices,
    x.refined+y.refined,x.settled+y.settled,x.waits+y.waits,x.unlocks+y.unlocks,
    x.extended+y.extended,max x.peak y.peak,x.tags+y.tags,
    x.survivals+y.survivals,x.late+y.late,max x.pendingPeak y.pendingPeak⟩

-- Each in-pass safety refinement creates an empty slice and immediately
-- runs through(j), so none of its j levels can have been shared.
-- Count survives on a full miss even if it returns at the deadline.
def expense (s : Cursor) (w : Window) (o : Outcome s.beat j) (a : Sharing o.scanned) : Counts :=
  { layers := j+1, checks := 1, cuts := o.scanned, slices := if w.start = s.beat then 1 else 0,
    refined := o.refined, settled := o.paid, extended := a.work s.beat j + o.refined*j, peak := a.span,
    tags := tagChecks a.span j a.sweep s.beat a.shared a.visits,
    survivals := if s.pending = 0 ∧ o.paid = 0 then 1 else 0,
    late := if 72010 < j then 1 else 0, pendingPeak := if s.pending = 0 then 0 else s.cap }

-- Once first_wait has returned, an empty frontier can advance the beat
-- without probing at all. On an empty live set, admission may jump to
-- a later pending key. Dropping duplicates on extend is harmless.
inductive Event (c : Clock) (allowed : Window → Nat → Prop) : Cursor → Cursor → Counts → Prop where
  | first (s : Cursor) (n : Nat) (skip : Bool) (available : 0 < s.left) (found : n ≤ s.live) :
      Event c allowed s {s with beat:=if skip then s.beat+1 else s.beat, live:=s.live-n, left:=s.left-1}
        {settled:=n,waits:=1}
  | activate (s : Cursor) (t cap n added : Nat)
      (later : s.beat ≤ t) (take : 0 < n) (available : n ≤ s.pending) (fresh : added ≤ n) :
      Event c allowed s {s with beat:=t, cap:=cap, pending:=s.pending-n, live:=s.live+added} {}
  -- Before building any Slice. A miss also clears the flag; a hit can
  -- empty the live set without paying for a Sample or an Exact attempt.
  | unlock (s : Cursor) (w : Window) (ready : Inside c w s.cap s.beat)
      (limit : allowed w s.cap) (armed : s.armed) (safe : 1 < c.safe.val)
      (due : s.beat = c.safe.val) (n : Nat) (found : n ≤ s.live) :
      Event c allowed s {s with live:=s.live-n, armed:=false} {settled:=n,unlocks:=1}
  | probe (s : Cursor) (w : Window) (ready : Inside c w s.cap s.beat)
      (limit : allowed w s.cap)
      (o : Outcome s.beat (check c (w.last c s.cap) s.beat))
      (found : o.paid ≤ s.live) (a : Sharing o.scanned)
      (safety : 0 < o.refined → w.last c s.cap < c.safe.val) :
      Event c allowed s {s with beat:=o.next (decide (w.last c s.cap < c.safe.val)), live:=s.live-o.paid}
        (expense s w o a)

abbrev Step (T : Nat) (c : Clock) := Event c (fun w cap => w.last c cap ≤ T)

private def Cursor.changes (s : Cursor) := 2*s.pending+s.live

-- Admission can restore the cap marker. A hit can repeat a check.
-- Neither rolls back the clock or restores the stable marker.
private def Cursor.balance (s : Cursor) (T : Nat) (c : Clock) :=
  s.changes * (T+1) + reserve T c.stable s.cap s.beat

private theorem discount (T u v : Nat) (h : u < v) : u*(T+1)+(T+1) ≤ v*(T+1) := by
  rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ h

variable {s d : Cursor} {m : Counts}

private structure Paid (T : Nat) (c : Clock) (s d : Cursor) (m : Counts) : Prop where
  positive : 0 < d.beat
  balance : m.layers + d.balance T c ≤ s.balance T c
  cuts : m.cuts + (T+1-d.beat) ≤ T+1-s.beat + m.settled
  checks : m.checks ≤ m.cuts
  slices : m.slices ≤ m.checks
  refined : m.refined ≤ m.settled
  keys : m.settled + d.pending + d.live ≤ s.pending + s.live
  waits : m.waits + d.left ≤ s.left

private theorem Step.paid (step : Step T c s d m) (pos : 0 < s.beat) : Paid T c s d m := by
  cases step with
  | first n skip available found =>
    constructor <;> dsimp only <;> try omega
    · split <;> omega
    · unfold Cursor.balance Cursor.changes;dsimp only
      rw [Nat.zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        ((reserve_mono _ _ _ _ _ _ (by split <;> omega)).1 rfl)
    · split <;> omega
  | unlock =>
    constructor <;> dsimp only <;> try omega
    unfold Cursor.balance Cursor.changes;dsimp only
    rw [Nat.zero_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  | activate t gate n added later take available fresh =>
    constructor <;> dsimp only <;> try omega
    have save := discount T (2*(s.pending-n)+(s.live+added)) s.changes
      (by unfold Cursor.changes;omega)
    have room := (reserve_mono T c.stable s.cap gate _ _ later).2
    unfold Cursor.balance Cursor.changes;dsimp only
    unfold Cursor.changes at save
    omega
  | probe win ready limit o found =>
    obtain ⟨lo,hi,progress⟩ := ready.progress limit
    obtain ⟨next,scanned,refined,cuts,miss⟩ :=
      o.account (decide (win.last c s.cap < c.safe.val)) lo hi
    constructor <;> dsimp only [expense] <;> try omega
    · by_cases hit : o.paid = 0
      · unfold Cursor.balance Cursor.changes;dsimp only
        rw [miss hit,hit,Nat.sub_zero];omega
      · have save := discount T (2*s.pending+(s.live-o.paid)) s.changes
          (by unfold Cursor.changes;omega)
        have room := (reserve_mono T c.stable s.cap s.cap _ _ next).1 rfl
        unfold Cursor.balance Cursor.changes;dsimp only
        unfold Cursor.changes at save
        omega
    · split <;> omega

def rank (T : Nat) (s : Cursor) :=
  s.changes + (T+1-s.beat) + s.left + s.armed.toNat

-- No uncharged restart cycle. A check either advances its scan or
-- consumes a live key. Activation consumes at least one pending key;
-- even an unsuccessful Unlock consumes the one-shot flag.
theorem Step.decreases (step : Step T c s d m) (pos : 0 < s.beat) :
    rank T d < rank T s := by
  have h := step.paid pos
  have cuts := h.cuts
  have count := h.checks
  cases step <;> dsimp only [rank,Cursor.changes,expense] at * <;> try omega
  simp [show s.armed = true from ‹s.armed›];omega

inductive History (c : Clock) (allowed : Window → Nat → Prop) : Cursor → Cursor → Counts → Prop where
  | stop (s : Cursor) : History c allowed s s {}
  | more {a b d : Cursor} {x y : Counts} :
      Event c allowed a b x → History c allowed b d y → History c allowed a d (x.plus y)

abbrev Trace (T : Nat) (c : Clock) := History c (fun w cap => w.last c cap ≤ T)

-- A physical history justifies each window by its starting event.
-- Transfer its actual counts, without assuming a bound on their sum.
theorem History.limit {allowed : Window → Nat → Prop} (h : History c allowed s d m)
    (bound : ∀ w cap, allowed w cap → w.last c cap ≤ T) : Trace T c s d m := by
  induction h with
  | stop => exact .stop _
  | more step _ ih =>
    refine .more ?_ ih
    cases step with
    | first n skip left found => exact .first _ n skip left found
    | activate t cap n added later take available fresh =>
      exact .activate _ t cap n added later take available fresh
    | unlock w ready ok armed safe due n found =>
      exact .unlock _ w ready (bound _ _ ok) armed safe due n found
    | probe w ready ok o found a safety =>
      exact .probe _ w ready (bound _ _ ok) o found a safety

private theorem Trace.paid (trace : Trace T c s d m) (pos : 0 < s.beat) : Paid T c s d m := by
  induction trace with
  | stop => constructor <;> dsimp only <;> omega
  | more step _ ih =>
    have a := Step.paid step pos
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ih a.positive
    obtain ⟨_,_,_,_,_,_,_,_⟩ := a
    constructor <;> dsimp only [Counts.plus] <;> omega

private structure Extended (T : Nat) (m : Counts) : Prop where
  cold : m.extended ≤ (2*m.cuts+m.checks+m.refined)*T
  shared : m.extended ≤ m.layers + 2*m.cuts*m.peak + 6*m.refined
  tags : m.tags ≤ (m.cuts + m.checks)*(min T m.peak - 1)

private theorem Step.extended (step : Step T c s d m) : Extended T m := by
  cases step with
  | first | activate | unlock => constructor <;> exact Nat.zero_le _
  | probe win ready limit o _ a safety =>
    let j := check c (win.last c s.cap) s.beat
    obtain ⟨lo,hi,_⟩ := ready.progress limit
    have room : s.beat + o.scanned ≤ j+1 := by
      cases o <;> dsimp only [Outcome.scanned] <;> omega
    have nonempty : a.visits ≠ [] := by
      have pos := (o.account false lo hi).2.1
      rw [← a.scanned] at pos
      intro empty;rw [empty] at pos;exact Nat.lt_irrefl 0 pos
    have space : s.beat + a.visits.length ≤ j+1 := by rw [a.scanned];exact room
    obtain ⟨cold,shared⟩ := extensions_bound a.span j a.sweep s.beat a.shared a.visits
      (Nat.le_max_left ..) nonempty space
    rw [a.scanned] at cold shared
    have updates : o.refined*j ≤ 6*o.refined := by
      by_cases zero : o.refined = 0
      · rw [zero,Nat.zero_mul];exact Nat.zero_le _
      have on := safety (by omega)
      have ok := ready.shape
      have short : j ≤ 6 := by dsimp only [j,check];rw [if_pos on];omega
      rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ short
    constructor
    · change a.work s.beat j + o.refined*j ≤ (2*o.scanned+1+o.refined)*T
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_trans cold (Nat.mul_le_mul_left _ hi))
        (Nat.mul_le_mul_left _ hi)
    · change a.work s.beat j + o.refined*j ≤ j+1 + 2*o.scanned*a.span + 6*o.refined
      unfold Sharing.work;omega
    · have tests := tag_limit a.span j a.sweep s.beat a.shared a.visits space
      rw [a.scanned] at tests
      exact Nat.le_trans tests (Nat.mul_le_mul_left _ (show min j a.span-1 ≤ min T a.span-1 by omega))

private theorem Trace.extended (trace : Trace T c s d m) : Extended T m := by
  induction trace with
  | stop => constructor <;> exact Nat.zero_le _
  | @more _ _ _ x y step _ ih =>
    obtain ⟨cold,shared,tags⟩ := Step.extended step
    obtain ⟨cold',shared',tags'⟩ := ih
    constructor <;> dsimp only [Counts.plus]
    · rw [show 2*(x.cuts+y.cuts)+(x.checks+y.checks)+(x.refined+y.refined) =
        (2*x.cuts+x.checks+x.refined)+(2*y.cuts+y.checks+y.refined) by omega,Nat.add_mul]
      exact Nat.add_le_add cold cold'
    · have left := Nat.mul_le_mul_left (2*x.cuts) (Nat.le_max_left x.peak y.peak)
      have right := Nat.mul_le_mul_left (2*y.cuts) (Nat.le_max_right x.peak y.peak)
      rw [Nat.mul_add,Nat.add_mul];omega
    · rw [show x.cuts+y.cuts+(x.checks+y.checks) = (x.cuts+x.checks)+(y.cuts+y.checks) by omega,
        Nat.add_mul]
      exact Nat.add_le_add (Nat.le_trans tags (Nat.mul_le_mul_left _ (by omega)))
        (Nat.le_trans tags' (Nat.mul_le_mul_left _ (by omega)))

-- Begin just after the optional single Charged trial, Opening and graph
-- filter. Each key remaining in Pending or possible and each key removed
-- by a successful warm-up belong to the same initial signature budget.
structure Run (T K : Nat) where
  clock : Clock
  charged : Option Nat
  trial : ∀ n, charged = some n → n ≤ T
  eligible : charged.isSome → clock.safe.val ≤ 1
  warm : Nat
  initial : Cursor
  first : initial.beat = 1
  prefixCuts : initial.left ≤ 10
  keys : warm + initial.pending + initial.live ≤ K
  final : Cursor
  counts : Counts
  trace : Trace T clock initial final counts

private theorem Trace.unlocks (h : Trace T c s d m) :
    m.unlocks + d.armed.toNat ≤ s.armed.toNat ∧
    (0 < m.unlocks → 1 < c.safe.val ∧ c.safe.val ≤ T) := by
  induction h with
  | stop => simp
  | @more a b d x y step _ ih =>
    dsimp only [Counts.plus]
    cases step with
    | unlock w ready limit armed safe due =>
      have := ready.shape
      simp [armed] at ih ⊢;omega
    | first | activate | probe => simpa only [expense,Nat.zero_add] using ih

-- The initial Charged trial and the later Unlock probe are disjoint.
-- Re-entering the unlock beat after a hit does not re-arm the probe.
theorem Run.unlocks (r : Run T K) :
    r.counts.unlocks ≤ 1 ∧
    (0 < r.counts.unlocks → 1 < r.clock.safe.val ∧ r.clock.safe.val ≤ T ∧ r.charged = none) := by
  obtain ⟨count,guard⟩ := r.trace.unlocks
  refine ⟨by cases h : r.initial.armed <;> simp [h] at count <;> omega,?_⟩
  intro used
  obtain ⟨safe,limit⟩ := guard used
  refine ⟨safe,limit,?_⟩
  cases h : r.charged with
  | none => rfl
  | some => exact False.elim (Nat.not_le_of_lt safe (r.eligible (by rw [h];rfl)))

def Run.trialLayers (r : Run T K) :=
  (r.charged.map Nat.succ).getD 0 + r.counts.unlocks * (r.clock.safe.val+1)

theorem Run.trial_bound (r : Run T K) : r.trialLayers ≤ T+1 := by
  unfold trialLayers
  rcases Nat.eq_zero_or_pos r.counts.unlocks with zero|used
  · rw [zero,Nat.zero_mul,Nat.add_zero]
    cases h : r.charged with
    | none => exact Nat.zero_le _
    | some n => exact Nat.succ_le_succ (r.trial n h)
  · obtain ⟨_,limit,none⟩ := r.unlocks.2 used
    rw [none,show r.counts.unlocks = 1 by have := r.unlocks.1;omega,Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.succ_le_succ limit)

def layers (T K : Nat) := 2*K*(T+1)+phase T

theorem Run.amortized (r : Run T K) :
    r.counts.layers ≤ layers T K ∧ r.counts.cuts ≤ T+K ∧
    r.counts.checks ≤ r.counts.cuts ∧ r.counts.slices ≤ r.counts.checks ∧
    r.counts.refined ≤ r.counts.settled ∧ r.warm + r.counts.settled ≤ K ∧
    r.counts.waits ≤ 10 := by
  have pos : 0 < r.initial.beat := by rw [r.first];decide
  have keys := r.keys
  have cut := r.first
  have left := r.prefixCuts
  obtain ⟨_,bal,scans,checks,slices,refined,paid,waits⟩ := r.trace.paid pos
  refine ⟨?_,by omega,checks,slices,refined,by omega,by omega⟩
  have change : r.initial.changes ≤ 2*K := by unfold Cursor.changes;omega
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans bal
    (Nat.add_le_add (Nat.mul_le_mul_right (T+1) change)
      (ceiling T r.clock.stable r.initial.cap r.initial.beat pos)))

-- Count checks rather than expanded layers. Even across restarts the
-- beat never decreases (Exact's floor is the one from Agenda.next_cut).
-- Each doubled miss crosses a power of two for the entire query.
private def mark (limit i : Nat) := if i ≤ limit then 1 else 0

private def remaining (T stable i : Nat) :=
  (T+1).log2 - i.log2 + (11-i) + mark stable i

private theorem mark_mono (limit : Nat) (later : i ≤ j) : mark limit j ≤ mark limit i := by
  unfold mark;split <;> split <;> omega

private theorem log_mono (pos : 0 < i) (later : i ≤ j) : i.log2 ≤ j.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) later)

private theorem remaining_mono (T stable : Nat) (pos : 0 < i) (later : i ≤ j) :
    remaining T stable j ≤ remaining T stable i := by
  have := log_mono pos later
  have := mark_mono stable later
  unfold remaining;omega

private theorem Inside.fewer (h : Inside c w cap i) (lim : w.last c cap ≤ T) :
    let j := check c (w.last c cap) i
    remaining T c.stable (j+1) + mark cap (j+1) < remaining T c.stable i + mark cap i := by
  let j := check c (w.last c cap) i
  have pos := h.shape.1
  obtain ⟨lo,hi,_⟩ := h.progress lim
  have later : i ≤ j+1 := by omega
  have logs := log_mono pos later
  have stable := mark_mono c.stable later
  have gate := mark_mono cap later
  have passed (m : Nat) (eq : j = m) : mark m (j+1) < mark m i := by
    unfold mark;split <;> split <;> omega
  change remaining T c.stable (j+1) + mark cap (j+1) < _
  unfold remaining
  rcases h.reasons with twice|eq|eq|short
  · have top : (j+1).log2 ≤ (T+1).log2 := log_mono (by omega) (by omega)
    have gain : i.log2+1 ≤ (j+1).log2 := by
      apply (Nat.le_log2 (by omega)).mpr
      rw [Nat.pow_succ]
      have := Nat.log2_self_le (show i ≠ 0 by omega)
      omega
    omega
  · have := passed _ eq;omega
  · have := passed _ eq;omega
  · omega

private def Cursor.fuel (s : Cursor) (T : Nat) (c : Clock) :=
  s.changes + remaining T c.stable s.beat + mark s.cap s.beat

-- While pending is nonempty the cap can move but survives is never
-- called. Keep one marker in reserve for the final activation. After
-- that no activation is possible and each full miss spends a marker
-- or advances the logarithm, even across hits and new slices.
private def Cursor.survivalFuel (s : Cursor) (T : Nat) (c : Clock) :=
  remaining T c.stable s.beat + if s.pending = 0 then mark s.cap s.beat else 1

private theorem Step.rounds (step : Step T c s d m) (pos : 0 < s.beat) :
    m.checks + d.fuel T c ≤ s.fuel T c ∧
    m.survivals + d.survivalFuel T c ≤ s.survivalFuel T c := by
  cases step with
  | first n skip =>
    have later : s.beat ≤ (if skip then s.beat+1 else s.beat) := by split <;> omega
    have := remaining_mono T c.stable pos later
    have := mark_mono s.cap later
    dsimp only [Cursor.fuel,Cursor.changes,Cursor.survivalFuel]
    by_cases empty : s.pending = 0 <;> simp only [empty,if_true,if_false] <;> omega
  | unlock =>
    dsimp only [Cursor.fuel,Cursor.changes,Cursor.survivalFuel];omega
  | activate t gate n added later =>
    have := remaining_mono T c.stable pos later
    have : mark gate t ≤ 1 := by unfold mark;split <;> omega
    dsimp only [Cursor.fuel,Cursor.changes,Cursor.survivalFuel]
    rw [if_neg (show s.pending ≠ 0 by omega)]
    split <;> omega
  | probe win ready limit o =>
    have progress := ready.fewer limit
    obtain ⟨lo,hi,_⟩ := ready.progress limit
    obtain ⟨later,_,_,_,miss⟩ := o.account (decide (win.last c s.cap < c.safe.val)) lo hi
    have mono := remaining_mono T c.stable pos later
    have gate := mark_mono s.cap later
    dsimp only [Cursor.fuel,Cursor.changes,Cursor.survivalFuel,expense]
    by_cases empty : o.paid = 0
    · rw [miss empty] at mono ⊢
      split <;> split <;> omega
    · rw [if_neg (show ¬(s.pending = 0 ∧ o.paid = 0) from fun h => empty h.2)]
      split <;> omega

private theorem Trace.rounds (trace : Trace T c s d m) (pos : 0 < s.beat) :
    m.checks + d.fuel T c ≤ s.fuel T c ∧
    m.survivals + d.survivalFuel T c ≤ s.survivalFuel T c := by
  induction trace with
  | stop => dsimp only;omega
  | more step _ ih =>
    have := ih (Step.paid step pos).positive
    have := Step.rounds step pos
    dsimp only [Counts.plus];omega

def rounds (T K : Nat) := min (T+K) ((T+1).log2+2*K+12)

theorem Run.rounds (r : Run T K) : r.counts.checks ≤ rounds T K := by
  have cap := (r.trace.rounds (show 0 < r.initial.beat by rw [r.first];decide)).1
  have first := r.first
  have keys := r.keys
  obtain ⟨_,cuts,checks,_⟩ := r.amortized
  unfold Cursor.fuel Cursor.changes remaining at cap
  have one (n : Nat) : mark n r.initial.beat ≤ 1 := by unfold mark;split <;> omega
  have := one r.initial.cap
  have := one r.clock.stable
  unfold QueryCost.rounds;omega

theorem Run.survivals (r : Run T K) : r.counts.survivals ≤ (T+1).log2+12 := by
  have cap := (r.trace.rounds (show 0 < r.initial.beat by rw [r.first];decide)).2
  have first := r.first
  have one (n : Nat) : mark n r.initial.beat ≤ 1 := by unfold mark;split <;> omega
  have := one r.initial.cap
  have := one r.clock.stable
  unfold Cursor.survivalFuel remaining at cap
  split at cap <;> split at cap <;> omega

theorem survival_limit (deadline : Nat) : (horizon deadline+1).log2+12 ≤ 39 := by
  have cap : horizon deadline ≤ 138082050 :=
    Nat.le_trans (Nat.min_le_right ..) (by decide : 2*(Lifetime.limit+1) ≤ 138082050)
  have small : (horizon deadline+1).log2 < 28 :=
    (Nat.log2_lt (by omega : horizon deadline+1 ≠ 0)).mpr (by omega)
  omega

-- With u16 pending timestamps a late probe has no pending keys.
-- It must either pay for a signature or call survives.
private theorem History.late {allowed : Window → Nat → Prop} (h : History c allowed s d m)
    (caps : m.pendingPeak ≤ 65535) : m.late ≤ m.settled + m.survivals := by
  induction h with
  | stop => exact Nat.zero_le _
  | @more a b d x y step _ ih =>
    dsimp only [Counts.plus] at caps ⊢
    have := ih (by omega)
    have each : x.late ≤ x.settled + x.survivals := by
      have gate : x.pendingPeak ≤ 65535 := by omega
      cases step with
      | first | activate | unlock => exact Nat.zero_le _
      | probe win ready =>
        have le : check c (win.last c a.cap) a.beat ≤ a.cap := by
          have := ready.shape
          unfold check;split <;> omega
        dsimp only [expense] at gate ⊢
        split at gate <;> split <;> split <;> omega
    omega

theorem Run.late (r : Run T K) (caps : r.counts.pendingPeak ≤ 65535) :
    r.counts.late ≤ K + r.counts.survivals := by
  have := r.trace.late caps
  obtain ⟨_,_,_,_,_,keys,_⟩ := r.amortized
  omega

-- Count candidate cuts (not calls to possible: there can be two of
-- those per candidate). In particular a tight miss followed by a sweep
-- does not rescan the beginning of the interval.
def inspected (p : Nat → Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,start => if p start then 1 else 1 + inspected p n (start+1)

theorem scan (p : Nat → Bool) (n start : Nat) :
    match Agenda.seek p n start with
    | none => inspected p n start = n
    | some k => start ≤ k ∧ k < start+n ∧ inspected p n start = k+1-start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [Agenda.seek,inspected]
    cases p start
    · have step := ih (start+1)
      cases next : Agenda.seek p n (start+1) <;> rw [next] at step <;>
        simp only [Bool.false_eq_true,if_false,next] <;> omega
    · simp only [if_true];omega

theorem rescan (p q : Nat → Bool) (k : Nat) (lo : i ≤ j)
    (hit : Agenda.seek p (j+1-i) i = some k) :
    let total := inspected p (j+1-i) i + inspected q (j-k) (k+1)
    match Agenda.seek q (j-k) (k+1) with
    | none => total = j+1-i
    | some l => total = l+1-i := by
  have first := scan p (j+1-i) i
  rw [hit] at first
  have second := scan q (j-k) (k+1)
  dsimp only at first ⊢
  cases next : Agenda.seek q (j-k) (k+1) <;> rw [next] at second <;> omega

-- The first_wait path may start with up to B boundary taps and a wait.
-- In the pass itself, group links by the time of the expanded parent,
-- including the link to a forced lock. A burst can emit 64 full taps.
inductive Link where
  | tap | slam | wait (soft : Bool)
  | charge (turns : Fin 64) (total : Fin 32) (resets : Fin 16)

def events : Link → Nat
  | .tap => 2
  | .slam => 4
  | .wait soft => if soft then 2 else 1
  | .charge turns total resets =>
    4*((max (max (63-turns.val) (31-total.val)) (15-resets.val)+1)/2)

private theorem event_limit (a : Link) : events a ≤ 128 := by
  cases a <;> simp only [events] <;> first | omega | split <;> omega

def sum (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + sum f as

theorem sum_bound (xs : List α) (f : α → Nat) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) : sum f xs ≤ xs.length*n := by
  induction xs with
  | nil => simp [sum]
  | cons a as ih =>
    rw [sum,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (h a (List.mem_cons_self ..))

-- 3 initial releases, hard drop and the prefix wait cost ≤ 7 in total.
def tape (T B : Nat) := 7 + 4*B + (T+1)*(B*128)

theorem tape_bound (B prefixTaps : Nat) (pre : prefixTaps ≤ B) (trail : List (List Link))
    (span : trail.length ≤ T+1) (parents : ∀ xs ∈ trail, xs.length ≤ B) :
    7 + 4*prefixTaps + sum (sum events) trail ≤ tape T B := by
  apply Nat.add_le_add (by omega)
  refine Nat.le_trans (sum_bound trail _ (B*128) ?_) (Nat.mul_le_mul_right _ span)
  intro xs mem
  exact Nat.le_trans (sum_bound xs events _ (fun a _ => event_limit a))
    (Nat.mul_le_mul_right _ (parents xs mem))

-- The peak clock loop starts after the current frame and the warmup.
-- In safety the final beat is excluded, so the hard case also bounds it.
theorem peak_frames (now last T : Nat) (endTime : last ≤ now+5*T) :
    last/50 - max (now/50) 7200 ≤ (T+9)/10 := by omega

inductive Item where
  | checks | candidates | sampleLayers | exactLayers | survivalLayers
  | expansions | actions | stackPops | frontierTests
  | slices | extensions | tagChecks | peakFrames | maskPops | tapeEvents

abbrev Work := Item → Nat

def Work.Within (x y : Work) := ∀ item, x item ≤ y item

-- Three words, reset budget and record heights. ReverseCost.Masks
-- pays for the initial queue and all later pushes from this same sum.
def maskWrites := 192 + 16 + 40

-- B counts distinct bodies at one physical time in one pass, before
-- projecting to the visit key. It must also cover the boundary projection
-- (slot, raw height, kick row, total). A duplicate stack pop is not an
-- expansion: charge it separately to the edge that pushed it.
--
-- Per check: two Sample + Exact pairs, one survives. Separately: Charged
-- or Unlock, two Opening layers, instant and boundary_landings. Per expansion:
-- 9 immediate, 1 burst, 20 wait edges (hard drop is a vertex test).
-- For first_wait separately try both rates from each boundary start.
-- The saved frontier has at most B entries at zero and at each first cut.
--
-- One Slice per new window, plus each safety refinement. Count extend
-- calls by the saved levels and the actual sequence of rollback tests.
-- Each Slice caches two final-turn tables. Each of the two Exact calls
-- per check may also build one table apiece for two and three beats left.
-- Time-zero record writes at most once per key; each later tape requires
-- a successful remove. Geometric witnesses are separate, including
-- the record/tape calls made inside launch's drive before scheduling.
private def charge (T B V trialLayers writes : Nat) (m : Counts) : Work
  | .checks => m.checks
  | .candidates => m.cuts
  | .sampleLayers | .exactLayers => 2*m.layers
  | .survivalLayers => m.layers
  | .expansions => (5*m.layers+trialLayers+4)*B
  | .actions => 30*((5*m.layers+trialLayers+4)*B) + 2*m.waits*B
  | .stackPops => 1+5*B + m.checks + 29*(m.layers*B)
  | .frontierTests => (2*m.cuts+2*m.checks)*(1+(m.waits+1)*B)
  | .slices => m.slices+m.refined
  | .extensions => m.extended
  | .tagChecks => m.tags
  | .peakFrames => (m.slices+m.refined)*((T+9)/10)
  | .maskPops => (2*(m.slices+m.refined) + 4*m.checks)*(maskWrites*V)
  | .tapeEvents => writes*tape T B

def Run.bill (r : Run T K) (B V : Nat) : Work :=
  charge T B V r.trialLayers
    (K+r.warm+r.counts.settled) r.counts

def budget (T K B V : Nat) : Work :=
  charge T B V (T+1) (2*K)
    { layers := layers T K, checks := rounds T K, cuts := T+K, slices := rounds T K,
      refined := K, settled := K, waits := 10, extended := (2*(T+K)+rounds T K+K)*T,
      peak := T, tags := (T+K+rounds T K)*(T-1) }

theorem budget_mono {a b : Nat} (h : a ≤ b) (K B V : Nat) :
    (budget a K B V).Within (budget b K B V) := by
  have checks : rounds a K ≤ rounds b K := by
    have := log_mono (show 0 < a+1 by omega) (show a+1 ≤ b+1 by omega)
    unfold rounds;omega
  have count : layers a K ≤ layers b K :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) (by unfold phase;omega)
  have inputs : tape a B ≤ tape b B :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _
  have nodes := Nat.mul_le_mul_right B
    (show 5*layers a K+(a+1)+4 ≤ 5*layers b K+(b+1)+4 by omega)
  intro item
  cases item with
  | checks => exact checks
  | candidates => exact Nat.add_le_add_right h _
  | sampleLayers | exactLayers => exact Nat.mul_le_mul_left 2 count
  | survivalLayers => exact count
  | expansions => exact nodes
  | actions => exact Nat.add_le_add_right (Nat.mul_le_mul_left 30 nodes) _
  | stackPops =>
    exact Nat.add_le_add (Nat.add_le_add_left checks _)
      (Nat.mul_le_mul_left 29 (Nat.mul_le_mul_right B count))
  | frontierTests =>
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h _))
      (Nat.mul_le_mul_left 2 checks))
  | slices => exact Nat.add_le_add_right checks _
  | extensions =>
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h _)) checks) K) h
  | tagChecks => exact Nat.mul_le_mul (by omega) (Nat.sub_le_sub_right h _)
  | peakFrames => exact Nat.mul_le_mul (Nat.add_le_add_right checks K) (by omega)
  | maskPops => exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right checks K)) (Nat.mul_le_mul_left 4 checks))
  | tapeEvents => exact Nat.mul_le_mul_left _ inputs

theorem Run.bound (r : Run T K) (B V : Nat) :
    (r.bill B V).Within (budget T K B V) := by
  obtain ⟨paid,cuts,_,slices,refined,writes,first⟩ := r.amortized
  have := r.rounds
  have trial := r.trial_bound
  have nodes := Nat.mul_le_mul_right B
    (show 5*r.counts.layers+r.trialLayers+4 ≤ 5*layers T K+(T+1)+4 by omega)
  intro item
  cases item <;> dsimp only [bill,budget,charge] <;> try omega
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ nodes) (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ paid))
  · exact Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · exact Nat.le_trans r.trace.extended.cold (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.le_trans r.trace.extended.tags (Nat.mul_le_mul (by omega) (by omega))
  all_goals exact Nat.mul_le_mul_right _ (by omega)

def extensionBudget (T K P : Nat) :=
  min ((2*(T+K)+rounds T K+K)*T) (layers T K + 2*(T+K)*P + 6*K)

theorem Run.extensions (r : Run T K) (B V P : Nat) (span : r.counts.peak ≤ P) :
    r.bill B V .extensions ≤ extensionBudget T K P := by
  refine Nat.le_min.mpr ⟨r.bound B V .extensions,?_⟩
  obtain ⟨paid,cuts,_,_,refined,writes,_⟩ := r.amortized
  exact Nat.le_trans r.trace.extended.shared (Nat.add_le_add
    (Nat.add_le_add paid (Nat.mul_le_mul (Nat.mul_le_mul_left _ cuts) span)) (by omega))

theorem Run.opening_only (r : Run T K) (B V : Nat) (span : r.counts.peak ≤ 1) :
    r.bill B V .extensions ≤ (2*K+6)*(T+1)+8*K+88 ∧ r.bill B V .tagChecks = 0 := by
  constructor
  · have h := r.extensions B V 1 span
    unfold extensionBudget layers phase at h
    rw [Nat.add_mul (2*K) 6];omega
  · have h := r.trace.extended.tags
    rw [Nat.sub_eq_zero_of_le (by omega : min T r.counts.peak ≤ 1),Nat.mul_zero] at h
    exact Nat.eq_zero_of_le_zero h

-- Each off-grid cut either locks, is covered by an earlier live cut,
-- or starts ONE aligned first_locks_into.
theorem opening_count (s : State) : (openings s).length ≤ 10 := by
  have aux (xs : List (Fin 10)) (f : Fin 10 → Option (List Action)) :
      (xs.filterMap f).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      cases h : f x <;> simp only [List.filterMap,h,List.length] <;> omega
  unfold openings;split
  · decide
  · exact aux _ _

-- earlier.iter().rev().any: count one advance_motion even for a trial
-- that locks. Push every live cut, including a covered one, after testing.
private def tried (test : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => 1 + if test x then 0 else tried test xs

def splitProbes (covers : α → α → Bool) : List α → List α → Nat
  | _,[] => 0
  | earlier,x::xs => tried (fun y => covers y x) earlier + splitProbes covers (x::earlier) xs

private theorem pairs (covers : α → α → Bool) (earlier xs : List α) :
    2 * splitProbes covers earlier xs + xs.length ≤
      xs.length * (2*earlier.length + xs.length) := by
  have scan (test : α → Bool) (ys : List α) : tried test ys ≤ ys.length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih => rw [tried,List.length_cons];split <;> omega
  induction xs generalizing earlier with
  | nil => simp [splitProbes]
  | cons x xs ih =>
    have := scan (fun y => covers y x) earlier
    have tail := ih (x::earlier)
    simp only [splitProbes,List.length_cons,Nat.succ_mul,Nat.mul_succ,Nat.mul_add,Nat.mul_one] at tail ⊢
    omega

-- live selects the cuts within the inclusive deadline whose first
-- advance did not lock. Failed advances never enter the earlier list.
theorem off_grid_probes (s : State) (live : List Action → Bool)
    (covers : List Action → List Action → Bool) :
    let xs := (openings s).filter live
    let probes := splitProbes covers [] xs
    probes ≤ xs.length*(xs.length-1)/2 ∧ probes ≤ 45 ∧ (openings s).length + probes ≤ 55 := by
  intro xs probes
  have h : 2*probes + xs.length ≤ xs.length*xs.length := by
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using pairs covers [] xs
  have cuts := opening_count s
  have count (ys : List (List Action)) : (ys.filter live).length ≤ ys.length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih => cases h : live y <;> simp [List.filter_cons,h] <;> omega
  have liveCount : xs.length ≤ 10 := Nat.le_trans (count _) cuts
  have bound := Nat.mul_le_mul liveCount (Nat.sub_le_sub_right liveCount 1)
  rw [Nat.mul_sub_left_distrib,Nat.mul_one] at bound ⊢;omega

def offGrid (s : State) (suffix : List Action → Option (Run T K)) (B V : Nat) : Work :=
  fun item => sum (fun init => match suffix init with
    | none => 0
    | some r => r.bill B V item) (openings s)

theorem off_grid (s : State) (suffix : List Action → Option (Run T K)) (B V : Nat) :
    (offGrid s suffix B V).Within (fun item => 10*budget T K B V item) := by
  intro item
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (opening_count s))
  apply sum_bound
  intro init _
  cases suffix init with
  | none => exact Nat.zero_le _
  | some r => exact r.bound B V item

-- Apart from the aligned calls there are at most ten initial motion
-- advances. A first-cut lock emits a single release; otherwise off_grid
-- prepends at most one event per improving row. Count copies of Search
-- tapes only (not the separate direct or projected witnesses).
theorem off_grid_merge (s : State) (T K B : Nat) (improved : List Action → Nat)
    (keys : ∀ init ∈ openings s, improved init ≤ K) :
    sum (fun init => 1 + improved init*(tape T B+1)) (openings s) ≤
      10*(1 + K*(tape T B+1)) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (opening_count s))
  exact sum_bound _ _ _ (fun init h => Nat.add_le_add_left (Nat.mul_le_mul_right _ (keys init h)) _)

end FirstLock.QueryCost
