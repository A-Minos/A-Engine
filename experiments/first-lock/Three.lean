import Aperture

/- Three consecutive airborne mouths. A reset buys the slower rate
   only outside the two protected rooms. Give up the inherited boost
   there, but make the return pay for one more short crossing. -/
namespace FirstLock.Three
open Scalar BoundaryFlight.Stride Aperture

variable {w : World} {root s q : State} {loss n t charge first amount : Nat} {kick : Bool}

def slow (root : State) (loss : Nat) := loss - (root.body.turns.val-30)*50000

-- Relative to the unboosted base, a retained rotation above thirty
-- supplies exactly 50000 microcells per beat. Clamp at zero deficit.
def Enough (s : State) (loss charge : Nat) := loss ≤ charge + (s.body.turns.val-30)*50000

theorem steady (loss : Nat) (kept : root.body.turns.val ≤ s.body.turns.val) :
    Enough s loss (slow root loss) := by unfold Enough slow;omega

private theorem allowance {x : Scalar} (base : Base s loss) (fund : Enough s loss charge)
    (fit : Accurate s n x) : Allowance 2 charge n x := by
  have lower := (base.lower fit).1
  let boost := ((s.body.turns.val-30:Nat):Int)
  have enough := Int.mul_le_mul_of_nonneg_left
    (show 2000000-(charge:Int) ≤ (40+boost)*50000-loss by
      unfold Enough at fund;dsimp only [boost];omega) (Int.ofNat_nonneg n)
  rw [Int.mul_sub (n:Int) ((40+boost)*50000),←Int.mul_assoc] at enough
  rw [Allowance,show stride 2 = 2 by decide]
  exact Int.le_trans enough lower

private def Cool (s : State) := rate s < 20*target 2

private theorem cost (h : Report w loss s q n kick) (base : Base s loss)
    (fund : Enough s loss charge) (mouth : Mouth w s q n) :
    Grid q.body ∧ Cool s ∧ cell s.body+1000000 ≤ cell q.body+(n:Int)*charge := by
  obtain ⟨_,_,_,_,grid,fly,fit,_⟩ := crossing h.motion mouth
  have rows := mouth.2.1
  have cool : Cool s := by
    apply Int.lt_of_not_ge;intro hot
    have := fast fly.flight fit hot
    rw [show stride 2 = 2 by decide] at this
    have := mouth.1;omega
  obtain ⟨m,span,_,paid⟩ := shortfall fly.flight fit (allowance base fund fit) cool
  rw [show stride 2 = 2 by decide] at paid
  have := mouth.1
  exact ⟨grid,cool,by omega⟩

-- The account starts at the end of a one-beat entry, including that
-- beat. No assumption on how many frame boundaries lie between gates.
private def spent (t first charge : Nat) := ((t:Int)+1-first)*charge

private structure Credit (s : State) (t first charge amount : Nat) : Prop where
  positive : 0 < first
  began : first ≤ t
  immune : 30 < s.body.total.val
  grid : Grid s.body
  balance : Cool s → (amount:Int) ≤ cell s.body + spent t first charge

private theorem enter (h : Report w loss s q n kick) (base : Base s loss)
    (cheap : loss ≤ 500000) (fund : Enough s loss charge) (mouth : Mouth w s q n)
    (immune : 30 < s.body.total.val) (positive : 0 < first) (started : first ≤ t+n) :
    Credit q (t+n) first charge 1000000 := by
  obtain ⟨grid,_,fee⟩ := cost h base fund mouth
  have time := one_beat h.motion mouth cheap
  refine ⟨positive,started,Nat.lt_of_lt_of_le immune h.total,grid,fun _ => ?_⟩
  have le := Int.mul_le_mul_of_nonneg_right
    (show (n:Int) ≤ (↑(t+n:Nat):Int)+1-first by omega) (Int.ofNat_nonneg charge)
  have := cell_range s.body;unfold spent;omega

private theorem Credit.advance {more : Nat} (old : Credit s t first charge amount)
    (h : Report w loss s q n kick) (v : Reach.Valid w s.body) (base : Base s loss)
    (fund : Enough s loss charge) (keep : signed s.body.low ≤ signed q.body.pose.y)
    (kind : more = 0 ∨ more = 1000000 ∧ Mouth w s q n) :
    Credit q (t+n) first charge (amount+more) := by
  have time := old.began
  have trans : Grid q.body ∧ (Cool s → cell s.body+more ≤ cell q.body+(n:Int)*charge) := by
    rcases kind with rfl|⟨rfl,mouth⟩
    · have same (grid : Grid q.body) (eq : cell q.body = cell s.body) :
          Grid q.body ∧ (Cool s → cell s.body+(↑(0:Nat):Int) ≤ cell q.body+(n:Int)*charge) := by
        have := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg charge)
        exact ⟨grid,fun _ => by omega⟩
      cases h.motion with
      | slide flat _ _ => exact same (flat.2.elim (fun e => old.grid.copy e.1 e.2) id) flat.1
      | twist r p i ok body _ _ =>
        have phase := turn_grid v ok (.inl old.grid)
        rw [←body,if_neg (by have := old.immune;omega)] at phase
        exact same phase.1 phase.2
      | fall _ _ _ _ _ _ fit _ fly grid =>
        refine ⟨grid,fun cool => ?_⟩
        obtain ⟨_,_,cap,paid⟩ := shortfall fly.flight fit (allowance base fund fit) cool
        omega
    · obtain ⟨grid,_,fee⟩ := cost h base fund mouth
      exact ⟨grid,fun _ => fee⟩
  refine ⟨old.positive,by omega,Nat.lt_of_lt_of_le old.immune h.total,trans.1,fun cool => ?_⟩
  have before := Int.lt_of_le_of_lt (h.speed keep) cool
  have paid := old.balance before
  have debit := trans.2 before
  have sum : spent (t+n) first charge = spent t first charge + (n:Int)*charge := by
    unfold spent;rw [←Int.add_mul];congr 1;omega
  rw [sum];omega

private theorem Credit.less (h : Credit s t first charge 2000000) :
    Credit s t first charge 1000000 :=
  ⟨h.positive,h.began,h.immune,h.grid,fun cool => by have := h.balance cool;omega⟩

-- The final mouth is charged at launch, before a possible record
-- on its destination row. Equality with the budget cannot suffice.
private theorem Credit.finish (old : Credit s t first charge amount)
    (h : Report w loss s q n kick) (base : Base s loss)
    (fund : Enough s loss charge) (mouth : Mouth w s q n) :
    0 < charge ∧ first+amount/charge ≤ t+n := by
  obtain ⟨_,cool,fee⟩ := cost h base fund mouth
  have paid := old.balance cool
  have top := cell_range q.body
  have began := old.began
  have strict : (amount:Int) < ((t:Int)+1-first+(n:Int))*charge := by
    unfold spent at paid;rw [Int.add_mul];omega
  have pos : 0 < charge := by
    apply Nat.lt_of_not_ge;intro zero
    rw [show charge = 0 by omega,Int.ofNat_zero,Int.mul_zero] at strict;omega
  refine ⟨pos,?_⟩
  have span : amount < (t+n+1-first)*charge := by
    apply Int.ofNat_lt.mp
    rw [Int.ofNat_mul,show (↑(t+n+1-first:Nat):Int) = (t:Int)+1-first+n by omega]
    exact strict
  have := (Nat.div_lt_iff_lt_mul pos).mpr span;omega

-- Truncate the reverse young() cost to 31 (including unreachable).
-- A forward zero-cost edge can only increase that value. Reversing
-- a successful turn costs one; the actual lifetime counter pays it
-- even if that turn is followed by a record.
abbrev Rank := Target → Nat

def Back (r : Rank) (a b : Target) :=
  r a ≤ r b + if b.pose.rot = a.pose.rot then 0 else 1

-- The vertical scan propagates the same value through every row,
-- including the intermediate rows skipped in one clock interval.
theorem Back.ray (r : Rank) (a : Target) (k : Nat)
    (edge : ∀ i, i < k → Back r (TurnTravel.row a i) (TurnTravel.row a (i+1))) :
    Back r a (TurnTravel.row a k) := by
  have same (n : Nat) (p : Target) : (TurnTravel.row p n).pose.rot = p.pose.rot := by
    induction n generalizing p with
    | zero => rfl
    | succ _ ih => exact ih (TurnTravel.below p)
  induction k with
  | zero => simp [Back,TurnTravel.row]
  | succ k ih =>
    have head := ih (fun i lt => edge i (by omega))
    have tail := edge k (Nat.lt_succ_self _)
    simp only [Back,same,if_true,Nat.add_zero] at head tail ⊢;omega

def Excluded (r : Rank) (root s : State) :=
  s.body.total.val ≤ 30 → 30+root.body.total.val < r s.target+s.body.total.val

theorem Excluded.step {r : Rank} (excluded : Excluded r root s)
    (step : Report w loss s q n kick) (edge : Back r s.target q.target) : Excluded r root q := by
  intro young
  have total := step.total
  have prior := excluded (Nat.le_trans total young)
  change r s.target ≤ r q.target + if q.body.pose.rot = s.body.pose.rot then 0 else 1 at edge
  split at edge
  · omega
  · have next := step.rotation.resolve_left ‹_›
    rw [next] at young ⊢;simp only [cap] at young ⊢;omega

theorem Excluded.immune {r : Rank} (excluded : Excluded r root s)
    (door : r s.target ≤ root.body.total.val) : 30 < s.body.total.val := by
  apply Nat.lt_of_not_ge;intro young
  have := excluded young;omega

inductive Zone where
  | outside | approach | chamber | terminal
  deriving DecidableEq

structure Rooms where
  zone : Target → Zone
  entry : Rank
  extra : Rank
  feeder : Target → Prop
  taps : Target → Prop
  first : Nat
  -- 0: no extra mouth, 1: possible same-cut record, 2: none.
  earliest : Nat

variable {g : Rooms}

def elapsed (root s : State) := Agenda.here s - Agenda.here root

def New (root s : State) := signed s.body.low < signed root.body.low

-- Local geometric checks for the two backwards searches. A rank
-- unused in the kick-only case can be the constant 31. The first
-- known arrival is evidence from already settled tap closures.
structure Edge (w : World) (g : Rooms) (root s q : State) (n : Nat) (kick : Bool) : Prop where
  clock : elapsed root q = elapsed root s + n
  exit : g.zone q.target = .terminal → g.zone s.target = .chamber ∧ Mouth w s q n
  high : g.zone q.target = .approach ∨ g.zone q.target = .chamber →
    signed root.body.low ≤ signed q.body.pose.y
  enter : g.zone q.target = .chamber → g.zone s.target ≠ .chamber →
    g.zone s.target = .approach ∧ Mouth w s q n ∧ g.first ≤ elapsed root q ∧
      (g.entry s.target ≤ root.body.total.val ∨ g.feeder s.target ∧ RejectKick w s n)
  extra : g.zone q.target = .approach → g.zone s.target = .outside →
    Mouth w s q n ∧ 0 < g.earliest ∧ g.extra s.target ≤ root.body.total.val ∧ g.taps s.target
  before : Back g.entry s.target q.target
  after : Back g.extra s.target q.target
  source : signed q.body.pose.y < signed root.body.low → 30 < g.extra q.target ∧
    (g.earliest = 2 → grounded w.board q.body.pose → ¬g.taps q.target)
  same : n = 0 → g.taps q.target → g.taps s.target
  kickFree : g.feeder q.target → g.zone s.target ≠ .chamber →
    kick ∨ (g.feeder s.target ∧ (n = 0 ∨ q.body.pose.y = s.body.pose.y))

structure Start (g : Rooms) (root : State) : Prop where
  outside : g.zone root.target = .outside ∨ g.zone root.target = .approach
  young : 30 < g.entry root.target
  plain : ¬g.feeder root.target
  positive : 0 < g.first
  two : g.earliest ≤ 2

-- Only the unrefreshed branch keeps the opening boost. The first
-- actual record is located at the destination of a move, not at an
-- earlier kick that happened to put the piece below the old low.
private structure History (g : Rooms) (root s : State) (t : Nat) : Prop where
  clock : elapsed root s = t
  low : signed s.body.low ≤ signed root.body.low
  total : root.body.total.val ≤ s.body.total.val
  entry : Excluded g.entry root s
  retained : ¬New root s → root.body.turns.val ≤ s.body.turns.val
  fresh : New root s → Excluded g.extra root s ∧ (g.earliest = 2 → t = 0 → ¬g.taps s.target)

private theorem History.next (pre : History g root s t) (step : Report w loss s q n kick)
    (edge : Edge w g root s q n kick) : History g root q (t+n) := by
  have total := Nat.le_trans pre.total step.total
  refine ⟨by rw [edge.clock,pre.clock],Int.le_trans step.low pre.low,total,
    pre.entry.step step edge.before,?_,?_⟩
  · intro old
    have was := pre.low
    rcases step.change with ⟨eq,up⟩|⟨lower,_⟩
    · exact Nat.le_trans (pre.retained (by unfold New at *;rwa [←eq])) up
    · unfold New at old;omega
  · intro fresh
    by_cases spent : New root s
    · obtain ⟨age,no⟩ := pre.fresh spent
      exact ⟨age.step step edge.after,fun two zero tap =>
        no two (by omega) (edge.same (by omega) tap)⟩
    unfold New at fresh spent
    rcases step.change with ⟨eq,_⟩|⟨_,eq,contact⟩
    · rw [eq] at fresh;contradiction
    obtain ⟨high,clear⟩ := edge.source (by rwa [←eq])
    exact ⟨by intro _;omega,fun two zero => clear two (contact (by omega))⟩

-- Once inside either protected room no new record can be set, even
-- in the middle of a multi-probe descent or an instantaneous shift.
private theorem History.same (pre : History g root s t) (step : Report w loss s q n kick)
    (high : signed root.body.low ≤ signed q.body.pose.y) : New root q ↔ New root s := by
  rcases step.change with ⟨eq,_⟩|⟨lower,eq,_⟩
  · unfold New;rw [eq]
  · have := pre.low;rw [eq] at lower;omega

private structure Status (g : Rooms) (root s : State) (loss t : Nat) : Prop where
  pre : History g root s t
  live : g.zone s.target ≠ .terminal
  feeder : g.feeder s.target → s.body.total.val ≤ 30 → Grid s.body ∧ cell s.body = 100000
  outer : g.zone s.target = .approach → New root s → Credit s t g.earliest loss 1000000
  inner : g.zone s.target = .chamber →
    (New root s → Credit s t g.earliest loss 2000000) ∧
    (¬New root s → Credit s t g.first (slow root loss) 1000000)

private theorem Status.outer_step (pre : Status g root s loss t) (v : Reach.Valid w s.body)
    (step : Report w loss s q n kick) (edge : Edge w g root s q n kick)
    (base : Base s loss) (cheap : loss ≤ 500000) (start : Start g root)
    (outer : g.zone q.target = .approach) (fresh : New root q) : Credit q (t+n) g.earliest loss 1000000 := by
  have high := edge.high (.inl outer)
  have keep := Int.le_trans pre.pre.low high
  have prev := (pre.pre.same step high).mp fresh
  have fund : Enough s loss loss := by unfold Enough;omega
  cases zone : g.zone s.target with
  | terminal => exact False.elim (pre.live zone)
  | chamber =>
    exact ((pre.inner zone).1 prev).less.advance step v base fund keep (.inl rfl)
  | approach => exact (pre.outer zone prev).advance step v base fund keep (.inl rfl)
  | outside =>
    obtain ⟨mouth,positive,door,tap⟩ := edge.extra outer zone
    obtain ⟨age,no⟩ := pre.pre.fresh prev
    have time : g.earliest ≤ t+n := by
      have := start.two
      have := mouth.1
      apply Nat.le_of_not_lt;intro early
      exact no (by omega) (by omega) tap
    exact enter step base cheap fund mouth (age.immune door) positive time

private theorem Status.inner_step (pre : Status g root s loss t) (v : Reach.Valid w s.body)
    (move : Move w s q n kick) (step : Report w loss s q n kick) (edge : Edge w g root s q n kick)
    (base : Base s loss) (cheap : loss ≤ 500000) (start : Start g root)
    (inner : g.zone q.target = .chamber) :
    (New root q → Credit q (t+n) g.earliest loss 2000000) ∧
    (¬New root q → Credit q (t+n) g.first (slow root loss) 1000000) := by
  have high := edge.high (.inr inner)
  have keep := Int.le_trans pre.pre.low high
  rw [pre.pre.same step high]
  have fund : Enough s loss loss := by unfold Enough;omega
  by_cases inside : g.zone s.target = .chamber
  · obtain ⟨fresh,old⟩ := pre.inner inside
    exact ⟨fun f => (fresh f).advance step v base fund keep (.inl rfl),
      fun o => (old o).advance step v base (steady loss (pre.pre.retained o)) keep (.inl rfl)⟩
  obtain ⟨outer,mouth,known,proof⟩ := edge.enter inner inside
  refine ⟨fun f => ?_,fun o => ?_⟩
  · exact (pre.outer outer f).advance (more:=1000000) step v base fund keep (.inr ⟨rfl,mouth⟩)
  · have immune : 30 < s.body.total.val := by
      rcases proof with rank|⟨feeder,skip⟩
      · exact pre.pre.entry.immune rank
      apply Nat.lt_of_not_ge;intro young
      obtain ⟨grid,eq⟩ := pre.feeder feeder young
      exact (toll v move step.motion mouth).2.2.2 skip grid eq
    rw [edge.clock,pre.pre.clock] at known
    exact enter step base cheap (steady loss (pre.pre.retained o)) mouth immune start.positive known

-- The fork is evaluated at departure from the chamber. The final
-- crossing may itself set a record; that cannot slow the flight.
def Arrival (g : Rooms) (root : State) (loss t : Nat) :=
  (0 < slow root loss ∧ g.first + 1000000 / slow root loss ≤ t) ∨
  (0 < g.earliest ∧ 0 < loss ∧ g.earliest + 2000000 / loss ≤ t)

private theorem Status.finish (pre : Status g root s loss t) (step : Report w loss s q n kick)
    (edge : Edge w g root s q n kick) (base : Base s loss) (exit : g.zone q.target = .terminal) :
    Arrival g root loss (t+n) := by
  obtain ⟨inside,mouth⟩ := edge.exit exit
  obtain ⟨fresh,old⟩ := pre.inner inside
  by_cases record : New root s
  · have paid := fresh record
    exact Or.inr ⟨paid.positive,paid.finish step base (by unfold Enough;omega) mouth⟩
  · exact Or.inl ((old record).finish step base (steady loss (pre.pre.retained record)) mouth)

theorem three_gates (sdf : w.handling.sdf = 41) (start : Start g root) (base : Base root loss)
    (cheap : loss ≤ 500000) (path : Route w (Edge w g root) root q t)
    (goal : g.zone q.target = .terminal) : Arrival g root loss t := by
  suffices Status g root q loss t ∨ Arrival g root loss t from
    this.resolve_left fun pre => pre.live goal
  clear goal
  induction path with
  | start =>
    have out := start.outside
    have never : ¬New root root := Int.lt_irrefl _
    have pre : History g root root 0 :=
      ⟨by simp [elapsed],Int.le_refl _,Nat.le_refl _,by intro _;have := start.young;omega,
        fun _ => Nat.le_refl _,fun f => False.elim (never f)⟩
    refine Or.inl ⟨pre,?_,fun f => False.elim (start.plain f),fun _ f => False.elim (never f),?_⟩ <;>
      rcases out with e|e <;> simp [e]
  | @step s q t n k before v pos move edge ih =>
    rcases ih with pre|done
    case inr => right;unfold Arrival at *;omega
    have current := before.base sdf base
    have step := report sdf v pos move current
    by_cases exit : g.zone q.target = .terminal
    · exact Or.inr (pre.finish step edge current exit)
    refine Or.inl ⟨pre.pre.next step edge,exit,?_,pre.outer_step v step edge current cheap start,
      pre.inner_step v move step edge current cheap start⟩
    intro mark young
    have was := Nat.le_trans step.total young
    have outside : g.zone s.target ≠ .chamber := by
      intro inside
      obtain ⟨fresh,old⟩ := pre.inner inside
      by_cases record : New root s
      · exact Nat.not_lt.mpr was (fresh record).immune
      · exact Nat.not_lt.mpr was (old record).immune
    apply feeder step.motion v was
    exact (edge.kickFree mark outside).imp_right fun e =>
      ⟨(pre.feeder e.1 was).1,(pre.feeder e.1 was).2,e.2⟩

-- 16.5G: use the true shortest endpoint subtraction. One extra
-- microcell from the ceiling, then the Rust guard's one-cell pad.
def span := frac 3 10 - frac 2 10
def sampleLoss := ((2-frac 33 2*span)*1000000).ceil.toNat+1

theorem sample_loss :
    (∀ i : Fin 10, span ≤ frac (i.val+1) 10 - frac i.val 10) ∧
    sampleLoss = 350002 ∧ 1000000/(sampleLoss-100000) = 3 ∧
    2000000/sampleLoss = 5 := by decide

-- An initial charge of 32, a fourth-beat chamber bound, and no
-- zero-time record path to the extra feeder rule out beat six.
-- The initial low and lifetime enter through the graph checks only.
theorem seventh (sdf : w.handling.sdf = 41) (start : Start g root)
    (speed : root.gravity = frac 33 2) (turns : root.body.turns.val = 32)
    (first : 4 ≤ g.first) (extra : g.earliest = 2)
    (path : Route w (Edge w g root) root q t) (goal : g.zone q.target = .terminal) : 7 ≤ t := by
  have base : Base root sampleLoss := by unfold Base;rw [speed,sample_loss.2.1];decide
  have arrival := three_gates sdf start base (by rw [sample_loss.2.1];decide) path goal
  have saved : slow root sampleLoss = sampleLoss-100000 := by rw [slow,turns]
  rw [Arrival,saved,sample_loss.2.2.1,sample_loss.2.2.2] at arrival
  omega

end FirstLock.Three
