import WorstCase
import PassVisits
import ConeCost

/- Receipts for the two attempts at each cut in Search::run. Visits are
   charged at the physical arrival, even in a sweep. The witness pass has
   a coarse key after safety ends; survives has its own clock and table. -/
namespace FirstLock.WorstCase
open Agenda QueryCost VisitCost

variable {g : World} {s : State} {deadline n : Nat}

-- A rebuilt table can have different labels from the one used to push
-- a node. ConeCost includes all these versions and the boundary bypass.
theorem Layer.pruned (q : Grid g s deadline) (r : Layer g s) (u : Agenda.Window)
    (world : u.world = g) (root : u.root.1 = s)
    (vs : List ConeCost.Version) (outside : List Target)
    (passed : ∀ x ∈ r.nodes, ConeCost.Entered u vs outside x) :
    r.nodes.length ≤ min (Capacity.atAge g s (Capacity.age s r.stamp))
      (ConeCost.width u r.stamp vs outside) := by
  subst g;subst s
  exact Nat.le_min.mpr ⟨Capacity.layer_age q.source q.aligned _ r.live r.accepted,
    ConeCost.layer q.source q.aligned _ r.live r.accepted passed⟩

private def part (first stop : Nat) (r : Layer g s) :=
  if first ≤ Capacity.age s r.stamp ∧ Capacity.age s r.stamp < stop then r.nodes.length else 0

private theorem portion (q : Grid g s deadline) (p : Pass g s n) (first stop unit : Nat)
    (bound : ∀ r ∈ p.rows, first ≤ Capacity.age s r.stamp → Capacity.age s r.stamp < stop →
      r.nodes.length ≤ unit) :
    sum (part first stop) p.rows ≤ min (stop-first) (Lifetime.liveLimit+1) * unit := by
  apply p.charge q _ first
  intro r mem positive
  unfold part at positive ⊢;split at positive
  · rename_i inside
    rw [if_pos inside]
    refine ⟨?_,inside.1,?_,bound r mem inside.1 inside.2⟩
    · intro empty;rw [empty] at positive;cases positive
    · omega
  · cases positive

-- Early and terminal rows are disjoint even for a one-beat query.
private theorem split_cost {last : Nat} (p : Pass g s (last+1)) (cut : Nat) (le : cut ≤ last) :
    p.cost = sum (part 0 cut) p.rows + sum (part cut last) p.rows +
      sum (part last (last+1)) p.rows := by
  have split (xs : List (Layer g s)) (time : ∀ r ∈ xs, Capacity.age s r.stamp ≤ last) :
      sum (fun r => r.nodes.length) xs = sum (part 0 cut) xs + sum (part cut last) xs +
        sum (part last (last+1)) xs := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      have step := ih (fun a h => time a (List.mem_cons_of_mem _ h))
      have := time r (List.mem_cons_self ..)
      rw [sum,sum,sum,sum,step]
      unfold part at *
      split <;> split <;> split <;> omega
  exact split p.rows (fun _ mem => Nat.le_of_lt_succ (p.age mem).1)

-- The terminal row has its own projection. A pressure table can replace
-- Sample only before safety expires, hence never after beat sixty.
structure Sample (g : World) (s : State) where
  last : Nat
  pass : Pass g s (last+1)
  sampled : ∀ r ∈ pass.rows, 60 < Capacity.age s r.stamp → Capacity.age s r.stamp < last →
    SampleAdmitted r.nodes
  terminal : ∀ r ∈ pass.rows, Capacity.age s r.stamp = last → TerminalAdmitted r.nodes

-- At most one initial full-charge trial. Its time comes from a pending
-- u16 key. The starting node can precede the branch filter.
structure Charged (g : World) (s : State) where
  last : Fin 65536
  pass : Pass g s (last.val+1)
  held : Bool
  charged : ∀ r ∈ pass.rows, Capacity.age s r.stamp < last.val → ChargedAdmitted held r.nodes
  terminal : ∀ r ∈ pass.rows, Capacity.age s r.stamp = last.val → TerminalAdmitted r.nodes

private theorem end_cost (q : Grid g s deadline) (p : Pass g s (n+1))
    (final : ∀ r ∈ p.rows, Capacity.age s r.stamp = n → TerminalAdmitted r.nodes) :
    sum (part n (n+1)) p.rows ≤ terminalWidth := by
  have bound := portion q p n (n+1) terminalWidth (fun r mem lo hi =>
    terminal_layer q.source r.live (final r mem (by omega)))
  exact Nat.le_trans bound (by rw [Nat.add_sub_cancel_left];exact Nat.le_of_eq (by rfl))

def sampleLimit (B : Nat) := 61*B + (Lifetime.liveLimit+1)*sampleWidth + terminalWidth

theorem Sample.bound (q : Grid g s deadline) (a : Sample g s) :
    a.pass.cost ≤ sampleLimit (Capacity.atWindow g s 60) := by
  let cut := min 61 a.last
  rw [split_cost a.pass cut (Nat.min_le_right ..)]
  have early := portion q a.pass 0 cut (Capacity.atWindow g s 60) (by
    intro r _ _ hi
    exact Nat.le_trans (Capacity.layer_age q.source q.aligned _ r.live r.accepted)
      (Capacity.age_window g s (by dsimp only [cut] at hi;omega)))
  have late := portion q a.pass cut a.last sampleWidth (by
    intro r mem lo hi
    have past : 60 < Capacity.age s r.stamp := by dsimp only [cut] at lo;omega
    apply sample_layer q.source r.live (a.sampled r mem past hi)
    intro x mx
    obtain ⟨⟨_,l,rfl⟩,stamp⟩ := r.live x mx
    apply TimerRange.unlocked
    simp only [Capacity.age,Agenda.here,stamp] at past ⊢;omega)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans early (Nat.mul_le_mul_right _ (by dsimp only [cut];omega)))
    (Nat.le_trans late (Nat.mul_le_mul_right _ (Nat.min_le_right ..))))
    (end_cost q a.pass a.terminal)

def chargedLimit := 65535*2737 + terminalWidth

theorem Charged.bound (q : Grid g s deadline) (a : Charged g s) : a.pass.cost ≤ chargedLimit := by
  rw [split_cost a.pass 0 (Nat.zero_le _)]
  have empty := portion q a.pass 0 0 0 (by intro _ _ _ bad;omega)
  have body := portion q a.pass 0 a.last.val 2737 (fun r mem _ hi =>
    charged_layer q.source r.live (a.charged r mem hi))
  rw [Nat.mul_zero] at empty
  rw [Nat.eq_zero_of_le_zero empty,Nat.zero_add]
  exact Nat.add_le_add (Nat.le_trans body (Nat.mul_le_mul_right _ (by omega))) (end_cost q a.pass a.terminal)

-- A single extra trial at the first hard-drop beat, before the Slice
-- and independently of its two attempts. Both Hold branches can enter
-- each interior Charged table. The endpoint uses Terminal, not Charged.
structure Unlock (g : World) (s : State) where
  pass : Pass g s (s.safe.val+1)
  charged : ∀ r ∈ pass.rows, Capacity.age s r.stamp < s.safe.val →
    ∃ index, AdmittedBy (.charged index) r.nodes
  terminal : ∀ r ∈ pass.rows, Capacity.age s r.stamp = s.safe.val → TerminalAdmitted r.nodes

def unlockLimit (s : State) := s.safe.val*5472 + (projectionWidth s + 1)

theorem unlock_max (s : State) : unlockLimit s ≤ 811916209 := by
  unfold unlockLimit projectionWidth PoseRange.width;omega

-- Nine immediate edges per node. Only interior nodes can offer one
-- charge and a one-beat wait at each of the two rates.
def Unlock.actions (a : Unlock g s) :=
  9*a.pass.cost + 3*sum (part 0 s.safe.val) a.pass.rows

theorem Unlock.bound (q : Grid g s deadline) (a : Unlock g s) :
    a.pass.cost ≤ unlockLimit s ∧
    a.actions ≤ 12*(s.safe.val*5472) + 9*(projectionWidth s + 1) := by
  unfold actions
  rw [split_cost a.pass 0 (Nat.zero_le _)]
  have empty := portion q a.pass 0 0 0 (by intro _ _ _ bad;omega)
  rw [Nat.mul_zero] at empty
  rw [Nat.eq_zero_of_le_zero empty,Nat.zero_add]
  have body := portion q a.pass 0 s.safe.val 5472 (by
    intro r mem _ hi
    obtain ⟨_,seen⟩ := a.charged r mem hi
    exact unlock_layer q.source r.live seen)
  have last := portion q a.pass s.safe.val (s.safe.val+1) (projectionWidth s + 1) (fun r mem lo hi =>
    terminal_root q.source r.live (a.terminal r mem (by omega)))
  rw [Nat.add_sub_cancel_left,show min 1 (Lifetime.liveLimit+1) = 1 by decide,Nat.one_mul] at last
  unfold unlockLimit;omega

-- This applies to the interior of a masked Exact pass. Leave the final
-- projection out of the mask hypothesis: its keys have another shape.
theorem masked_exact (q : Grid g s deadline) (p : Pass g s (n+1))
    (visits : ∀ r ∈ p.rows, Capacity.age s r.stamp < n →
      ∃ m, MaskedVisit.Compatible m ∧ AdmittedBy m r.nodes)
    (terminal : ∀ r ∈ p.rows, Capacity.age s r.stamp = n → TerminalAdmitted r.nodes) :
    p.cost ≤ min n (Lifetime.liveLimit+1) * Capacity.maskedWindow g s n + terminalWidth := by
  rw [split_cost p 0 (Nat.zero_le _)]
  have empty := portion q p 0 0 0 (by intro _ _ _ bad;omega)
  rw [Nat.mul_zero] at empty
  rw [Nat.eq_zero_of_le_zero empty,Nat.zero_add]
  apply Nat.add_le_add _ (end_cost q p terminal)
  apply portion q p 0 n
  intro r mem _ hi
  obtain ⟨m,ok,seen⟩ := visits r mem hi
  exact Nat.le_trans (Capacity.masked_layer q.source q.aligned _ r.live ok seen)
    (Capacity.masked_age_window g s (Nat.le_of_lt hi))

-- Time-zero warm-ups: the boundary tap closure and its immediate
-- projection. A one-beat opening has an Opening and a Terminal table.
structure Warm (g : World) (s : State) where
  initial : List (Layer g s)
  two : initial.length ≤ 2
  charged : Option (Charged g s)
  eligible : charged.isSome → s.safe.val ≤ 1
  opening : Option {r : Layer g s // OpeningAdmitted r.nodes}
  terminal : Option {r : Layer g s // TerminalAdmitted r.nodes}

def Warm.cost (a : Warm g s) :=
  sum (fun r => r.nodes.length) a.initial +
    (a.charged.map (fun c => c.pass.cost)).getD 0 +
    (a.opening.map (fun r => r.val.nodes.length)).getD 0 +
    (a.terminal.map (fun r => r.val.nodes.length)).getD 0

private def extras (B : Nat) := 2*B + chargedLimit + 402192 + terminalWidth

-- Charge all Unlock rows, even on a miss. Run.unlocks makes this bill
-- fit the old single-trial allowance without raising any global bound.
theorem Warm.trials (q : Grid g s deadline) (a : Warm g s) :
    a.cost + q.counts.unlocks * unlockLimit s ≤ extras (Capacity.atRoot g s) := by
  have guard : q.counts.unlocks ≤ 1 ∧ (0 < q.counts.unlocks → 1 < s.safe.val) :=
    ⟨q.run.unlocks.1,fun used => (q.run.unlocks.2 used).1⟩
  unfold cost
  rw [show ∀ x y z t u : Nat, x+y+z+t+u = x+(y+u)+z+t from by intros;omega]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact Nat.le_trans (sum_bound a.initial _ _ (fun r _ =>
      Capacity.layer q.source q.aligned _ r.live r.accepted)) (Nat.mul_le_mul_right _ a.two)
  · cases e : a.charged with
    | none =>
      change 0 + q.counts.unlocks * unlockLimit s ≤ chargedLimit
      rw [Nat.zero_add]
      apply Nat.le_trans (Nat.mul_le_mul_right _ guard.1)
      rw [Nat.one_mul]
      exact Nat.le_trans (unlock_max s) (by decide)
    | some c =>
      have := a.eligible (by rw [e];rfl)
      have zero : q.counts.unlocks = 0 := by omega
      rw [zero,Nat.zero_mul,Nat.add_zero]
      exact c.bound q
  · cases a.opening with
    | none => exact Nat.zero_le _
    | some r => exact opening_layer q.source r.val.live r.property
  · cases a.terminal with
    | none => exact Nat.zero_le _
    | some r => exact terminal_layer q.source r.val.live r.property

theorem Warm.bound (q : Grid g s deadline) (a : Warm g s) : a.cost ≤ extras (Capacity.atRoot g s) :=
  Nat.le_trans (Nat.le_add_right ..) (a.trials q)

-- Check j first tries the tight cut, then optionally sweeps the rest.
-- Each attempt can have one Sample and one Exact. A survival search is
-- possible only after both missed and the last pending batch is gone.
-- Its first successful pop can be *past* j; keep its own physical clock.
structure Attempts (g : World) (s : State) (j : Nat) where
  samples : List (Sample g s)
  exacts : List (Pass g s (j+1))
  sampleCount : samples.length ≤ 2
  exactCount : exacts.length ≤ 2
  survival : Option (Σ slots, Pass g s slots)

def Attempts.cost (a : Attempts g s n) :=
  sum (fun x => x.pass.cost) a.samples + sum Pass.cost a.exacts +
    (a.survival.map (fun p => p.2.cost)).getD 0

-- A second view of the same Counts as Grid.history. First-cut waits
-- and pending activations have no forward pass. Each probe consumes
-- precisely the receipt constructed by QueryCost.expense.
inductive Stages (g : World) (s : State) : Counts → Nat → Prop where
  | idle (m : Counts) (quiet : m.checks = 0) (unused : m.unlocks = 0) : Stages g s m 0
  | unlock (n : Nat) (a : Unlock g s) : Stages g s {settled:=n,unlocks:=1} a.pass.cost
  | probe (c : Cursor) (win : QueryCost.Window) {j : Nat} (o : Outcome c.beat j)
      (shared : Sharing o.scanned) (a : Attempts g s j)
      (miss : a.survival.isSome → c.pending = 0 ∧ o.paid = 0) :
      Stages g s (expense c win o shared) a.cost
  | append {x y : Counts} {i j : Nat} :
      Stages g s x i → Stages g s y j → Stages g s (x.plus y) (i+j)

private def H := Lifetime.liveLimit + 1
private def earlyRows (split : Bool) := if split then 72011 else H

-- Pay the first interval for every check. Only late probes need the
-- remaining rows. For a generic trace keep the entire interval.
def work (split : Bool) (checks late survives B witness : Nat) :=
  let early := earlyRows split
  checks * (2 * sampleLimit witness + 2 * (early*B)) +
    late * (2 * ((H-early)*B)) + survives * (H*B)

theorem Stages.paid (q : Grid g s deadline) {m : Counts} {k : Nat}
    (t : Stages g s m k) (split : Bool) :
    k ≤ m.unlocks * unlockLimit s +
      work split m.checks m.late m.survivals (Capacity.atRoot g s) (Capacity.atWindow g s 60) := by
  let B := Capacity.atRoot g s
  induction t with
  | idle => exact Nat.zero_le _
  | unlock n a =>
    simp only [Nat.one_mul]
    exact Nat.le_trans (a.bound q).1 (Nat.le_add_right ..)
  | append x y a b =>
    simp only [work,Counts.plus,Nat.add_mul] at a b ⊢;omega
  | @probe c win j o shared a miss =>
    have samples := Nat.le_trans (sum_bound a.samples _ _ (fun p _ => p.bound q))
      (Nat.mul_le_mul_right _ a.sampleCount)
    have search := Nat.le_trans (sum_bound a.exacts _ _ (fun p _ => pass_bound q p))
      (Nat.mul_le_mul_right _ a.exactCount)
    let extra := if 72010 < j then 1 else 0
    have exacts : sum Pass.cost a.exacts ≤
        2 * (earlyRows split*B) + extra * (2 * ((H-earlyRows split)*B)) := by
      have upper : min (j+1) H ≤ earlyRows split + extra*(H-earlyRows split) := by
        dsimp only [extra,earlyRows];cases split <;> simp only [if_true,Bool.false_eq_true,if_false] <;>
          split <;> omega
      apply Nat.le_trans search
      have le := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B upper)
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc extra,Nat.mul_left_comm 2 extra] at le
      exact le
    have survival : (a.survival.map (fun p => p.2.cost)).getD 0 ≤
        (if c.pending = 0 ∧ o.paid = 0 then 1 else 0) * (H*B) := by
      cases e : a.survival with
      | none => exact Nat.zero_le _
      | some p =>
        rw [if_pos (miss (by rw [e];rfl)),Nat.one_mul]
        exact Nat.le_trans (pass_bound q p.2) (Nat.mul_le_mul_right _ (Nat.min_le_right ..))
    simp only [work,expense,Nat.one_mul,Nat.zero_mul,Nat.zero_add]
    unfold Attempts.cost
    exact Nat.add_le_add (by dsimp only [extra,B] at exacts;omega) survival

private theorem work_mono (split : Bool) {a b c x y z u v p r : Nat}
    (checks : a ≤ x) (late : b ≤ y) (survive : c ≤ z) (body : u ≤ v) (witness : p ≤ r) :
    work split a b c u p ≤ work split x y z v r := by
  have cost : sampleLimit p ≤ sampleLimit r :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ witness) _) _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul checks (Nat.add_le_add
    (Nat.mul_le_mul_left _ cost) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ body))))
    (Nat.mul_le_mul late (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ body))))
    (Nat.mul_le_mul survive (Nat.mul_le_mul_left _ body))

-- Keep real goal counts, deadlines, initial counters and piece branches
-- until the last step, when a single numerical limit is required.
def stagedBudget (q : Grid g s deadline) (split : Bool) :=
  extras (Capacity.atRoot g s) + work split (rounds (horizon deadline) q.goals.length)
    (q.goals.length+39) 39 (Capacity.atRoot g s) (Capacity.atWindow g s 60)

theorem forward_stages (q : Grid g s deadline) (warm : Warm g s) {visited : Nat}
    (trace : Stages g s q.counts visited) (split : Bool)
    (caps : split → q.counts.pendingPeak ≤ 65535) :
    warm.cost + visited ≤ stagedBudget q split := by
  have rates : q.counts.checks ≤ rounds (horizon deadline) q.goals.length := q.byGoals.rounds
  have surv : q.counts.survivals ≤ 39 :=
    Nat.le_trans q.byGoals.survivals (survival_limit deadline)
  apply Nat.le_trans (Nat.add_le_add_left (trace.paid q split) _)
  rw [← Nat.add_assoc]
  apply Nat.add_le_add (warm.trials q)
  cases split
  · simp only [work,earlyRows,Bool.false_eq_true,if_false,Nat.sub_self,Nat.zero_mul,Nat.mul_zero]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ rates) _)
      (Nat.mul_le_mul_right _ surv)
  · have late := Nat.le_trans (q.byGoals.late (caps rfl)) (Nat.add_le_add_left surv _)
    exact work_mono true rates late surv (Nat.le_refl _) (Nat.le_refl _)

def stageLimit (split : Bool) (k : Nat) :=
  extras Capacity.width + work split (2*k+39) (k+39) 39 Capacity.width
    (Capacity.maxLanes (TimerRange.windowWidth false 60) (TimerRange.windowWidth true 60))

private theorem staged_limit (q : Grid g s deadline) (split : Bool) {k : Nat}
    (keys : q.goals.length ≤ k) : stagedBudget q split ≤ stageLimit split k := by
  have checks : rounds (horizon deadline) q.goals.length ≤ 2*k+39 := by
    have := survival_limit deadline
    unfold rounds;omega
  have body := Capacity.root_bound g s
  have rest : extras (Capacity.atRoot g s) ≤ extras Capacity.width := by unfold extras;omega
  exact Nat.add_le_add rest (work_mono split checks (Nat.add_le_add_right keys _)
    (Nat.le_refl 39) body (Capacity.window_bound g s 60))

theorem forward_bound (q : Grid g s deadline) (warm : Warm g s) {visited : Nat}
    (trace : Stages g s q.counts visited) (split : Bool)
    (caps : split → q.counts.pendingPeak ≤ 65535) :
    warm.cost + visited ≤ if split then 1903465109696554444504898768141
      else 3788551540861928506468306790093 := by
  apply Nat.le_trans (forward_stages q warm trace split caps)
  apply Nat.le_trans (staged_limit q split (PoseRange.length_le _ q.owned q.clear q.unique))
  cases split <;> decide

-- Generated candidates include projections, not just witnessed locks.
-- Count both first-wait rates separately from the 30 actions per node.
theorem forward_generated (q : Grid g s deadline) (warm : Warm g s) {visited : Nat}
    (trace : Stages g s q.counts visited) (caps : q.counts.pendingPeak ≤ 65535)
    (made : ∀ t ∈ q.goals, SpinRange.Candidate g s t) :
    let nodes := warm.cost + visited
    q.counts.checks ≤ 7857 ∧ q.counts.slices + q.counts.refined ≤ 11766 ∧
    q.counts.late ≤ 3948 ∧ q.counts.survivals ≤ 39 ∧
    nodes ≤ 980453301330293937450737658281 ∧
    30*nodes + 2*q.counts.waits*Capacity.atRoot g s < 3*10^31 := by
  have keys : q.goals.length ≤ 3909 := q.candidates made
  have rates : q.counts.checks ≤ 7857 := by
    have := survival_limit deadline
    have h : q.counts.checks ≤ rounds (horizon deadline) q.goals.length := q.byGoals.rounds
    unfold rounds at h;omega
  have surv : q.counts.survivals ≤ 39 := Nat.le_trans q.byGoals.survivals (survival_limit deadline)
  have late : q.counts.late ≤ q.goals.length + q.counts.survivals := q.byGoals.late caps
  have budget := Nat.le_trans (forward_stages q warm trace true (fun _ => caps))
    (staged_limit q true keys)
  have count : warm.cost + visited ≤ 980453301330293937450737658281 :=
    Nat.le_trans budget (by decide)
  obtain ⟨_,_,_,slices,updates,paid,waits⟩ := q.byGoals.amortized
  change q.counts.slices ≤ q.counts.checks at slices
  change q.counts.refined ≤ q.counts.settled at updates
  change q.warm + q.counts.settled ≤ q.goals.length at paid
  refine ⟨rates,by omega,by omega,surv,count,?_⟩
  have first : 2*q.counts.waits*Capacity.atRoot g s ≤ 2*10*Capacity.width :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ waits) (Capacity.root_bound g s)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 30 count) first) (by decide)

end FirstLock.WorstCase
