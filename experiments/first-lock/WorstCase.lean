import Capacity
import QueryCost
import ReverseCost
import ApproachCost

/- A bound on logical search work, not on instructions or wall time.
   T is derived from actual playable prefixes, K from distinct geometric
   signatures and B from the live inputs admitted by a layer. The local
   traces model the Rust loops; they are not a compiler correctness proof. -/
namespace FirstLock.WorstCase
open QueryCost

variable {g : World} {s : State} {deadline : Nat}

-- Use the largest horizon even if the caller passes u64::MAX. Shorter
-- deadlines below are relative to the snapshot, in whole replay beats.
def maxWindow := 2*(Lifetime.limit+1)

def ceiling (deadline : Nat) :=
  budget (horizon deadline) PoseRange.keyWidth Capacity.width PoseRange.width

-- The reverse graph can contain unreachable poses. Only collision,
-- ownership and a unique vertex index are needed for its size bound.
structure Geometry (g : World) (s : State) where
  vertices : List Target
  owned : ∀ t ∈ vertices, t.pose.piece = Reach.owner g s t.held
  clear : ∀ t ∈ vertices, blocked g.board t.pose = false
  unique : ∀ i j : Fin vertices.length, vertices.get i = vertices.get j → i = j

theorem Geometry.bound (m : Geometry g s) : m.vertices.length ≤ PoseRange.width := by
  apply Space.length_of_injection m.vertices PoseRange.code (fun t h => PoseRange.code_lt (m.clear t h))
  intro i j eq
  have a := List.get_mem m.vertices i.val i.isLt
  have b := List.get_mem m.vertices j.val j.isLt
  exact m.unique _ _ (PoseRange.code_inj (m.owned _ a) (m.owned _ b) (m.clear _ a) (m.clear _ b) eq)

theorem Geometry.generated (m : Geometry g s)
    (produced : ∀ t ∈ m.vertices, SpinRange.Generated g s t) : m.vertices.length ≤ SpinRange.width :=
  SpinRange.graph_length_le _ m.owned m.clear produced m.unique

def Geometry.screen (m : Geometry g s) : ApproachCost.Graph m.vertices.length :=
  ⟨g,fun i => (m.vertices.get i).pose,fun i => m.clear _ (List.get_mem _ i.val i.isLt)⟩

-- The graph filter uses a different state space from a timed search.
-- Charge even redundant Hold seeds and entries evicted before their pop.
theorem preliminary (m : Geometry g s) {a : ApproachCost.Label} {seed seen history}
    (start : ApproachCost.Seeds m.screen a seed)
    (run : ApproachCost.Trace m.screen seed seen history) :
    seed.length + history.length ≤ ApproachCost.pushBound PoseRange.width := by
  have le := m.bound
  apply Nat.le_trans (ApproachCost.pushes start run)
  unfold ApproachCost.pushBound
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ le)

-- The pending map stores u16 beats. A successful charged trial or a
-- warm-up opening spends keys from the same list as the remaining goals.
structure Grid (g : World) (s : State) (deadline : Nat) where
  source : Lifetime.Source g s
  aligned : s.now.val%5 = 0
  charged : Option (Fin 65536)
  trial : ∀ n, charged = some n → n.val ≤ deadline
  eligible : charged.isSome → s.safe.val ≤ 1
  warm : Nat
  initial : Cursor
  first : initial.beat = 1
  prefixCuts : initial.left ≤ 10
  goals : List Target
  owned : ∀ t ∈ goals, t.pose.piece = Reach.owner g s t.held
  clear : ∀ t ∈ goals, blocked g.board t.pose = false
  unique : ∀ i j : Fin goals.length, (goals.get i).key = (goals.get j).key → i = j
  partition : warm + initial.pending + initial.live = goals.length
  final : Cursor
  counts : Counts
  history : History (clock s) (fun w cap => cap ≤ deadline ∧ Launch g s w.start) initial final counts

def Grid.run (q : Grid g s deadline) : QueryCost.Run (horizon deadline) PoseRange.keyWidth := by
  refine ⟨clock s,q.charged.map Fin.val,?_,?_,q.warm,q.initial,q.first,q.prefixCuts,?_,
    q.final,q.counts,q.history.limit (fun _ _ h => h.2.bound q.source h.1)⟩
  · intro n ok
    cases e : q.charged with
    | none => rw [e] at ok;cases ok
    | some i =>
      rw [e] at ok;cases ok
      exact Nat.le_min.mpr ⟨q.trial i e,Nat.le_trans (Nat.le_of_lt i.isLt) (by decide)⟩
  · intro enabled
    apply q.eligible
    cases h : q.charged <;> rw [h] at enabled <;> exact enabled
  · rw [q.partition]
    exact PoseRange.length_le _ q.owned q.clear q.unique

-- The generic bill accepts any geometric key. When a local construction
-- is available, use the actual number of distinct candidates instead.
def Grid.byGoals (q : Grid g s deadline) : QueryCost.Run (horizon deadline) q.goals.length :=
  {q.run with keys := Nat.le_of_eq q.partition}

theorem Grid.candidates (q : Grid g s deadline)
    (made : ∀ t ∈ q.goals, SpinRange.Candidate g s t) : q.goals.length ≤ SpinRange.width :=
  SpinRange.candidate_length_le q.goals q.owned q.clear made q.unique

theorem Grid.supported (q : Grid g s deadline)
    (support : ∀ t ∈ q.goals, grounded g.board t.pose) : q.goals.length ≤ SpinRange.supportedWidth :=
  SpinRange.supported_length_le q.goals q.owned q.clear support q.unique

theorem grid (q : Grid g s deadline) :
    (q.run.bill Capacity.width PoseRange.width).Within (ceiling deadline) := q.run.bound _ _

theorem absolute (q : Grid g s deadline) :
    (q.run.bill Capacity.width PoseRange.width).Within (ceiling maxWindow) := by
  have hi : horizon deadline ≤ horizon maxWindow := by unfold horizon maxWindow;omega
  intro item
  exact Nat.le_trans (grid q item) (budget_mono hi _ _ _ item)

-- The numerical bounds reported for a single aligned query. Keep the
-- log symbolic: the horizon plus one is strictly below 2^28.
theorem uniform (q : Grid g s deadline) :
    let work := q.run.bill Capacity.width PoseRange.width
    work .checks ≤ 15327 ∧ work .slices ≤ 22971 ∧
    work .expansions ≤ 18875733713214577030202400388590 := by
  have small := survival_limit deadline
  have checks : rounds (horizon deadline) PoseRange.keyWidth ≤ 15327 := by
    unfold rounds PoseRange.keyWidth;omega
  exact ⟨Nat.le_trans (grid q .checks) checks,
    Nat.le_trans (grid q .slices) (Nat.le_trans (Nat.add_le_add_right checks PoseRange.keyWidth) (by decide)),
    Nat.le_trans (absolute q .expansions) (by decide)⟩

-- At most two attempts per check, each with a sample and an exact
-- search, plus one survival test. In this bill B=1 counts layer slots.
structure Layer (g : World) (s : State) where
  stamp : Word
  nodes : List State
  live : ∀ n ∈ nodes, Capacity.Live g s stamp n
  accepted : VisitCost.Admitted nodes

-- Different priority buckets can feed the same visits table. Index
-- each such table once by its physical timestamp within the pass.
structure Pass (g : World) (s : State) (slots : Nat) where
  rows : List (Layer g s)
  time : ∀ r ∈ rows, ∃ i < slots, r.stamp.val = s.now.val + 5*i
  single : ∀ i j : Fin rows.length, (rows.get i).stamp = (rows.get j).stamp → i = j

def Pass.cost {n : Nat} (p : Pass g s n) := sum (fun r => r.nodes.length) p.rows

-- Doubling a window reserves rows beyond the last possible live cut.
-- Empty rows contribute no expansions and need no timestamp slot.
private theorem occupied (fee : Layer g s → Nat) (rows : List (Layer g s))
    (single : ∀ i j : Fin rows.length, (rows.get i).stamp = (rows.get j).stamp → i = j) :
    let used := rows.filter (fun r => decide (0 < fee r))
    sum fee rows = sum fee used ∧
    ∀ i j : Fin used.length, (used.get i).stamp = (used.get j).stamp → i = j := by
  induction rows with
  | nil => exact ⟨rfl,fun i => Fin.elim0 i⟩
  | cons a rows ih =>
    obtain ⟨cost,unique⟩ := ih (fun i j eq => Fin.succ_inj.mp (single i.succ j.succ eq))
    let keep := fun r : Layer g s => decide (0 < fee r)
    have different (i : Fin (rows.filter keep).length) :
        a.stamp ≠ ((rows.filter keep).get i).stamp := by
      intro eq
      have mem := (List.mem_filter.mp (List.get_mem (rows.filter keep) i.val i.isLt)).1
      obtain ⟨j,hit⟩ := List.mem_iff_get.mp mem
      exact Fin.succ_ne_zero j (single j.succ ⟨0,Nat.succ_pos _⟩ ((congrArg Layer.stamp hit).trans eq.symm))
    dsimp only
    by_cases active : keep a = true
    · have add : (a::rows).filter keep = a::rows.filter keep := by rw [List.filter_cons,if_pos active]
      rw [add]
      refine ⟨by rw [sum,sum,cost],?_⟩
      intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim (different _ eq)
      · exact False.elim (different _ eq.symm)
      · exact congrArg Fin.succ (unique _ _ eq)
    · have skip : (a::rows).filter keep = rows.filter keep := by rw [List.filter_cons,if_neg active]
      rw [skip]
      have zero : fee a = 0 := by simp [keep] at active;omega
      exact ⟨by rw [sum,zero,Nat.zero_add,cost],unique⟩

variable {n : Nat}

theorem Pass.age (p : Pass g s n) {r : Layer g s} (mem : r ∈ p.rows) :
    Capacity.age s r.stamp < n ∧ r.stamp.val = s.now.val + 5*Capacity.age s r.stamp := by
  obtain ⟨i,hi,eq⟩ := p.time r mem
  unfold Capacity.age Agenda.here;omega

-- Count only the layers charged by this part of the pass. The arrival
-- time still indexes them when the agenda uses a later finish bucket.
theorem Pass.charge (q : Grid g s deadline) (p : Pass g s n)
    (fee : Layer g s → Nat) (first slots unit : Nat)
    (small : ∀ r ∈ p.rows, 0 < fee r → r.nodes ≠ [] ∧ first ≤ Capacity.age s r.stamp ∧
      Capacity.age s r.stamp < first + slots ∧ fee r ≤ unit) :
    sum fee p.rows ≤ min slots (Lifetime.liveLimit+1) * unit := by
  obtain ⟨cost,unique⟩ := occupied fee p.rows p.single
  let used := p.rows.filter fun r => decide (0 < fee r)
  have info (r) (mem : r ∈ used) := small r (List.mem_filter.mp mem).1
    (of_decide_eq_true (List.mem_filter.mp mem).2)
  rw [cost]
  apply Nat.le_trans (sum_bound used _ unit (fun r mem => (info r mem).2.2.2))
  apply Nat.mul_le_mul_right
  apply Space.length_of_injection used (fun r => Capacity.age s r.stamp - first)
  · intro r mem
    obtain ⟨nonempty,lo,hi,_⟩ := info r mem
    have live : ∃ x, x ∈ r.nodes := by
      cases e : r.nodes with
      | nil => exact False.elim (nonempty e)
      | cons x xs => exact ⟨x,List.mem_cons_self ..⟩
    obtain ⟨x,hx⟩ := live
    obtain ⟨⟨on,l,rfl⟩,stamp⟩ := r.live x hx
    have le := Lifetime.alive q.source l on
    rw [Agenda.here,stamp] at le
    unfold Capacity.age at lo hi ⊢;omega
  · intro i j eq
    have atTime (k : Fin used.length) :
        first ≤ Capacity.age s (used.get k).stamp ∧
          (used.get k).stamp.val = s.now.val + 5*Capacity.age s (used.get k).stamp := by
      have mem : used.get k ∈ used := List.get_mem used k.val k.isLt
      exact ⟨(info _ mem).2.1,(p.age (List.mem_filter.mp mem).1).2⟩
    obtain ⟨lo,a⟩ := atTime i
    obtain ⟨hi,b⟩ := atTime j
    dsimp only [used] at lo a hi b eq
    exact unique i j (Fin.ext (by omega))

theorem pass_bound (q : Grid g s deadline) (p : Pass g s n) :
    p.cost ≤ min n (Lifetime.liveLimit+1) * Capacity.atRoot g s := by
  apply p.charge q (fun r => r.nodes.length) 0 n (Capacity.atRoot g s)
  intro r mem pos
  refine ⟨?_,Nat.zero_le _,?_,Capacity.layer q.source q.aligned r.nodes r.live r.accepted⟩
  · intro empty;rw [empty] at pos;cases pos
  · simpa using (p.age mem).1

structure Check (g : World) (s : State) where
  last : Nat
  passes : List (Pass g s (last+1))
  calls : passes.length ≤ 5

def Check.cost (c : Check g s) := sum Pass.cost c.passes

-- The receipt is the sum of check+1 from the scheduling trace. The
-- one independent trial is Charged or Unlock, never both. The four
-- other slots are instant, boundary_landings and both Opening rows.
theorem forward (q : Grid g s deadline) (checks : List (Check g s))
    (receipt : sum (fun c => c.last+1) checks = q.counts.layers)
    (trial : Pass g s q.run.trialLayers)
    (warm : List (Layer g s)) (early : warm.length ≤ 4) :
    sum Check.cost checks + trial.cost + sum (fun r => r.nodes.length) warm ≤
      ceiling deadline .expansions := by
  have main (xs : List (Check g s)) :
      sum Check.cost xs ≤ 5 * sum (fun c => c.last+1) xs * Capacity.width := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      rw [sum,sum,Nat.mul_add,Nat.add_mul]
      have le (p : Pass g s (c.last+1)) : p.cost ≤ (c.last+1)*Capacity.width :=
        Nat.le_trans (pass_bound q p) (Nat.mul_le_mul (Nat.min_le_left ..) (Capacity.root_bound g s))
      refine Nat.add_le_add (Nat.le_trans (sum_bound c.passes _ _ (fun p _ => le p)) ?_) ih
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ c.calls
  have paid := main checks
  rw [receipt] at paid
  apply Nat.le_trans _ (grid q .expansions)
  change _ ≤ (5*q.counts.layers+q.run.trialLayers+4)*Capacity.width
  rw [Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add paid (Nat.le_trans (pass_bound q trial)
    (Nat.mul_le_mul (Nat.min_le_left ..) (Capacity.root_bound g s)))) ?_
  exact Nat.le_trans (sum_bound warm _ _ (fun r _ =>
    Capacity.layer q.source q.aligned r.nodes r.live r.accepted)) (Nat.mul_le_mul early (Capacity.root_bound g s))

-- Match each check to its window once. This bound needs the number of
-- receipts, independently of the sum of their padded window lengths.
theorem forward_live (q : Grid g s deadline) (checks : List (Check g s))
    (once : checks.length ≤ q.counts.checks)
    (trial : Pass g s q.run.trialLayers)
    (warm : List (Layer g s)) (early : warm.length ≤ 4) :
    let visited := sum Check.cost checks + trial.cost + sum (fun r => r.nodes.length) warm
    visited ≤ (5*q.counts.checks*(Lifetime.liveLimit+1)+65536+4)*Capacity.atRoot g s ∧
    visited ≤ 9459343004756822239919517389190 := by
  let B := Capacity.atRoot g s
  let span := Lifetime.liveLimit+1
  have per (c : Check g s) : c.cost ≤ 5*(span*B) := by
    apply Nat.le_trans (sum_bound c.passes _ (span*B) (fun p _ =>
      Nat.le_trans (pass_bound q p) (Nat.mul_le_mul_right _ (Nat.min_le_right ..))))
    exact Nat.mul_le_mul_right _ c.calls
  have charged : q.run.trialLayers ≤ 65536 := by
    unfold Run.trialLayers
    rcases Nat.eq_zero_or_pos q.run.counts.unlocks with zero|used
    · rw [zero,Nat.zero_mul,Nat.add_zero]
      change ((q.charged.map Fin.val).map Nat.succ).getD 0 ≤ 65536
      cases q.charged <;> dsimp <;> omega
    · rw [(q.run.unlocks.2 used).2.2]
      have := q.run.unlocks.1
      rw [show q.run.counts.unlocks = 1 by omega,Nat.one_mul]
      dsimp;omega
  intro visited
  have bound : visited ≤ (5*q.counts.checks*span+65536+4)*B := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm 5,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.le_trans (sum_bound checks _ _ (fun c _ => per c)) (Nat.mul_le_mul_right _ once))
      (Nat.le_trans (pass_bound q trial)
        (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_left ..) charged))))
      (Nat.le_trans (sum_bound warm _ _ (fun r _ =>
        Capacity.layer q.source q.aligned r.nodes r.live r.accepted)) (Nat.mul_le_mul_right _ early))
  refine ⟨bound,Nat.le_trans bound ?_⟩
  have count : q.counts.checks ≤ 15327 := (uniform q).1
  exact Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 count)) _) _) (Capacity.root_bound g s)) (by decide)

-- Only issued calls need an aligned run. Live cuts outside the deadline
-- or covered by an earlier split have none. QueryCost.off_grid_probes
-- and off_grid_merge account for initial motion, trials and tape copies.
def Suffixes (w : World) (p : Game) (n : Nat) :=
  ∀ init ∈ openings p.1, (after w p init).1.done = false → Option (Grid w (after w p init).1 n)

def openingWork (w : World) (p : Game) (n : Nat) (calls : Suffixes w p n) :=
  offGrid p.1 (fun init =>
    if h : init ∈ openings p.1 ∧ (after w p init).1.done = false then
      (calls init h.1 h.2).map Grid.run else none) Capacity.width PoseRange.width

theorem off_grid (w : World) (p : Game) (n : Nat) (calls : Suffixes w p n) :
    (openingWork w p n calls).Within (fun item => 10 * ceiling n item) := by
  unfold openingWork;apply QueryCost.off_grid

-- A second positive segment consumes another safety step. It need not
-- give the same descent: off_grid actually tests the two resulting bodies.
private def sooner (s : State) := {s with safe:=cap 7 (s.safe.val-1)}

private theorem descent (w : World) (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar) (s : State) :
    let q := descend w dt forced n d s
    descend w dt forced n d (sooner s) = sooner q ∧ (q.held,q.soft) = (s.held,s.soft) := by
  induction n generalizing d s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [descend,show (sooner s).body = s.body from rfl]
    split
    · exact ⟨rfl,rfl⟩
    · generalize (if d < 1 then d else 1) = step
      cases fallStep w s.body step with
      | none => dsimp only;split <;> exact ⟨rfl,rfl⟩
      | some b =>
        let next := if b.pose.y == s.body.pose.y then b else {b with spin:=Spin.plain}
        exact ih (d-step) {s with body:=next}

private theorem segment (w : World) (s : State) (d : Fin 10) :
    let q := gravity w s d
    gravity w (sooner s) d = sooner q ∧ (q.held,q.soft) = (s.held,s.soft) := by
  let f := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  let a := {sooner s with now:=Fin.ofNat' (endTick s d) (by decide)}
  have ⟨eq,same⟩ := descent w (duration s d) f 41 (fallDistance w s (duration s d) f) a
  simp only [gravity,show (sooner s).done = s.done from rfl,
    show legalCut (sooner s) d = legalCut s d from rfl,show endTick (sooner s) d = endTick s d from rfl]
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨congrArg (fun q => {q with gravity:=s.gravity+Scalar.increment}) eq,same⟩
    · exact ⟨eq,same⟩

-- Do not blindly replay disabled hard drops: one of them might now lock.
-- Omit no-op inputs, and commute every other step with the extra decrement.
private theorem earlier_path (w : World) (s : State) (l : List Action) :
    ∃ k, Agenda.play w (sooner s) k = sooner (Agenda.play w s l) := by
  induction l generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    let q := (motion w).step s a
    obtain ⟨k,tail⟩ := ih q
    by_cases noop : q = s
    · exact ⟨k,(congrArg (fun t => Agenda.play w (sooner t) k) noop.symm).trans tail⟩
    have step : (motion w).step (sooner s) a = sooner q := by
      cases a with
      | wait d => exact (segment w s d).1
      | release key =>
        cases key <;> try rfl
        simp only [q,Motion.step,motion,sooner,State.done];split <;> rfl
      | press key =>
        change press w s key ≠ s at noop
        by_cases drop : key = .drop
        · subst key
          have ready : s.safe.val = 0 :=
            Nat.eq_zero_of_not_pos (fun pos => noop (by simp [press,pos]))
          simp [q,Motion.step,motion,press,sooner,State.done,lock,ready,cap]
          split <;> simp [ready]
        cases key <;> try contradiction
        all_goals simp only [q,Motion.step,motion,press,sooner,State.done,shift,swap,rotate,World.instant]
        all_goals repeat' first | rfl | split
    exact ⟨a::k,by change Agenda.play w ((motion w).step (sooner s) a) k = _;rw [step];exact tail⟩

private theorem wait_keys (w : World) (p : Game) (i : Fin 10) :
    let q := (after w p [.wait i]).1
    (q.held,q.soft) = (p.1.held,p.1.soft) := by
  have auto (s : State) (xs : List Bool) :
      let q := (motion w).auto s xs
      (q.held,q.soft) = (s.held,s.soft) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      apply (ih (press w s (horizontal x))).trans
      cases x <;> simp only [horizontal,press,shift,Bool.false_eq_true,if_true,if_false] <;>
        repeat' first | rfl | split
  let shifts := ((repeatController w).tick p.1 p.2 i).2
  exact (segment w ((motion w).auto p.1 shifts) i).2.trans (auto _ shifts)

-- Local certificate for a successful split probe. The common timestamp
-- fixes dynamic gravity, including an increment at the end of the frame.
-- Realize releases the two directions before the new wait. No assumptions
-- on regular height, timers, Spin, Hold availability or repeat histories.
theorem off_grid_dominates (w : World) (p : Game) (i j d : Fin 10) :
    let a := after w p [.wait i]
    let b := after w p [.wait j]
    let trial := gravity w a.1 d
    trial.now = b.1.now → trial.done = false → b.1.done = false →
    trial.body = b.1.body → trial.safe.val = b.1.safe.val-1 →
    ∀ z l t, FirstLock.Run w b z l t → ∃ k, FirstLock.Run w a z k t := by
  intro a b trial time live on body safe z l t run
  let path (x : Fin 10) := normalize (motion w) (repeatController w) p [.wait x]
  have left : (path i ++ [Action.wait d]).foldl (motion w).step p.1 = trial := by
    rw [List.foldl_append,show (path i).foldl (motion w).step p.1 = a.1 from normalize_exact ..];rfl
  have rate : trial.gravity = b.1.gravity :=
    Natural.same_rate w p.1 _ (path j) left (normalize_exact ..) time
  have keys : (trial.held,trial.soft) = (b.1.held,b.1.soft) :=
    (segment w a.1 d).2.trans ((wait_keys w p i).trans (wait_keys w p j).symm)
  have gate : trial.safe = cap 7 (b.1.safe.val-1) := Fin.ext (by simp only [cap];omega)
  have eq : trial = sooner b.1 := by
    obtain ⟨held,soft⟩ := Prod.mk.inj keys
    simp only [State.done,Bool.or_eq_false_iff] at live on
    change State.mk trial.body trial.now trial.gravity trial.soft trial.held trial.safe
      trial.locked trial.dead = sooner b.1
    rw [sooner,body,time,rate,held,soft,gate,live.1,live.2,on.1,on.2]
  obtain ⟨k,hit⟩ := earlier_path w b.1 (normalize (motion w) (repeatController w) b l)
  refine ⟨realize (.wait d::k),?_⟩
  unfold FirstLock.Run Executes
  rw [realize_exact,List.foldl_cons]
  change score z (Agenda.play w trial k) = some t
  rw [eq,hit,Agenda.play,normalize_exact]
  exact run

-- Build, extend and survives use different queues. Count a scan by the
-- number of visited slots; the cost of hashing and allocation is external.
namespace Reverse
open ReverseCost

structure Row (vs : List Target) where
  run : Close.Run vs
  degree : Target → Nat
  edges : total vs degree ≤ 9*vs.length
  table : Suffix.Slice
  offers : List Target
  changes : List Target
  rows : Nat
  elapsed : Nat
  log : Writes vs Floors.Offer (fun _ => 16) changes
  levels : Layers changes rows

def Row.cost {vs : List Target} (r : Row vs) :=
  waits vs.length + scans r.table (min r.elapsed (r.rows-1)) 1 r.offers + r.run.cost r.degree

structure Check (vs : List Target) where
  degree : Target → Nat
  edges : total vs degree ≤ 9*vs.length
  rows : Nat
  changes : List Target
  levels : Layers changes rows
  log : Writes vs Turns.Offer (fun _ => 0) changes

def Check.cost {vs : List Target} (r : Check vs) :=
  work r.changes r.degree + r.rows*(43*vs.length)

-- A check can ask for a fixed point independently of how short its
-- deadline is. Each actual slice height is capped by the search horizon.
structure Tables (q : Grid g s deadline) (m : Geometry g s) where
  builds : List (Σ h, Build m.vertices h)
  limits : ∀ a ∈ builds, a.1 ≤ horizon deadline
  levels : List (Row m.vertices)
  checks : List (Check m.vertices)
  made : builds.length ≤ q.counts.slices + q.counts.refined
  extended : levels.length ≤ q.counts.extended
  survived : checks.length ≤ q.counts.checks

-- Clock iterations, rollback comparisons and last-turn mask pops have
-- their own units in the query bill. The frame ending a safety-only
-- window may be skipped, so charging its endpoint is conservative.
theorem peak {q : Grid g s deadline} {m : Geometry g s} (t : Tables q m) :
    sum (fun a => (s.now.val+5*a.1)/50 - max (s.now.val/50) 7200) t.builds ≤
      WorstCase.ceiling deadline .peakFrames := by
  apply Nat.le_trans _ (grid q .peakFrames)
  apply Nat.le_trans _ (Nat.mul_le_mul_right ((horizon deadline+9)/10) t.made)
  apply sum_bound
  intro a mem
  exact peak_frames _ _ _ (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (t.limits a mem)) _)

def Tables.cost {q : Grid g s deadline} {m : Geometry g s} (t : Tables q m) :=
  sum (fun a => a.2.cost) t.builds + sum Row.cost t.levels + sum Check.cost t.checks

def ceiling (d prefixLen k v probes : Nat) :=
  let t := horizon d
  (rounds t k + k) * slice v t + extensionBudget t k prefixLen * extend v + probes * survival v

private theorem price (q : Grid g s deadline) (m : Geometry g s) (t : Tables q m) {p k v probes : Nat}
    (shared : q.counts.peak ≤ p) (keys : q.goals.length ≤ k) (vertices : m.vertices.length ≤ v)
    (visits : t.checks.length ≤ probes) : t.cost ≤ ceiling deadline p k v probes := by
  let run : QueryCost.Run (horizon deadline) k :=
    {q.run with keys := Nat.le_trans (Nat.le_of_eq q.partition) keys}
  have n := run.bound Capacity.width v
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · refine Nat.le_trans (sum_bound t.builds _ _ ?_) (Nat.mul_le_mul_right _ (Nat.le_trans t.made (n .slices)))
      intro a mem
      exact Nat.le_trans (slice_bound a.2) (slice_mono vertices (t.limits a mem))
    · have layers := run.extensions Capacity.width v p shared
      refine Nat.le_trans (sum_bound t.levels _ _ ?_) (Nat.mul_le_mul_right _ (Nat.le_trans t.extended layers))
      intro r _
      exact Nat.le_trans (extend_bound r.run r.degree r.edges r.table r.offers r.changes
        r.rows r.elapsed r.log r.levels) (extend_mono vertices)
  · refine Nat.le_trans (sum_bound t.checks _ _ ?_) (Nat.mul_le_mul_right _ visits)
    intro a _
    apply Nat.le_trans (survival_bound a.degree a.edges a.rows a.levels a.log)
    unfold survival
    repeat' first | exact vertices | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem bound (q : Grid g s deadline) (m : Geometry g s) (t : Tables q m) (p : Nat)
    (shared : q.counts.peak ≤ p) :
    t.cost ≤ ceiling deadline p PoseRange.keyWidth PoseRange.width
      (rounds (horizon deadline) PoseRange.keyWidth) :=
  price q m t shared (PoseRange.length_le _ q.owned q.clear q.unique) m.bound
    (Nat.le_trans t.survived q.run.rounds)

-- A productive table belongs to a complete miss with no pending keys.
-- Only this table needs survival fuel; every built Slice pays separately.
theorem generated (q : Grid g s deadline) (m : Geometry g s) (t : Tables q m) (p : Nat)
    (shared : q.counts.peak ≤ p) (made : ∀ z ∈ q.goals, SpinRange.Candidate g s z)
    (inserted : ∀ z ∈ m.vertices, SpinRange.Generated g s z)
    (miss : t.checks.length ≤ q.counts.survivals) :
    t.cost ≤ ceiling deadline p SpinRange.width SpinRange.width 39 :=
  price q m t shared (q.candidates made) (m.generated inserted)
    (Nat.le_trans miss (Nat.le_trans q.byGoals.survivals (survival_limit deadline)))

end Reverse
end FirstLock.WorstCase
