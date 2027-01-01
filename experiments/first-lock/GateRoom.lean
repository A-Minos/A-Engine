import GateStep

/- Global two-door certificate. The chamber is a backward tap closure,
   not a forward invariant. Charge a new entry on each return; paths
   that have left the chamber carry no phase obligation until then. -/
namespace FirstLock.GateRoom
open Scalar Dominance Aperture GateLedger GateHeight GateStep
open Agenda (here)
open CoastWave (Layout Tap rate)
open TurnTravel (row)
open OrbitEntry (minimum rows Aligned)
open BoundaryFlight.Stride (Grid cell cell_range)
open RowBudget (unit)

variable {w : World} {root s q : State} {t n i : Nat} {kick : Bool} {d : Fin 10}
  {wanted : Spatial.Signature → Prop} {layout : Layout w root wanted}

structure Window (w : World) (root : State) where
  deadline : Nat
  stop : Nat
  sum : Scalar
  sdf : w.handling.sdf = 41
  initial : 0 ≤ root.gravity.units ∧ root.gravity < frac 7 2
  whole : 1 ≤ minimum root.gravity root.body.turns.val
  ledger : Ledger root stop sum
  finish : stop = deadline ∨ GateLoss.skip ≤ minimum (rate root stop) 63

-- All heights use signed pose coordinates. mark is the larger of the
-- starting charge and the vertex minimum. The last two fields inspect
-- *every* destination on the ray. A path need not stop at an earlier
-- occurrence of an intermediate row.
structure Geometry (layout : Layout w root wanted) (win : Window w root) where
  chamber : Target → Prop
  mark : Target → Nat
  floor : Int
  outside : ¬chamber root.target
  source : mark root.target ≤ root.body.turns.val
  member : ∃ z, chamber z ∧ blocked w.board z.pose = false ∧ floor = signed z.pose.y
  lower : ∀ z, layout.vertex z → chamber z → floor ≤ signed z.pose.y
  side : ∀ z q, layout.vertex z → ¬layout.gate z → Tap w z q → layout.productive q →
    (chamber q → chamber z) ∧
    mark q ≤ if q.pose.rot = z.pose.rot then mark z else min 63 (mark z+1)
  down : ∀ z i, layout.vertex z → i ≤ Timed.clearance w 41 z.pose → layout.productive (row z i) →
    mark (row z i) ≤ mark z
  into : ∀ z i, layout.vertex z → ¬layout.gate z → ¬chamber z →
    i ≤ Timed.clearance w 41 z.pose → chamber (row z i) →
    i = 1 ∧ 1 < Timed.clearance w 41 z.pose ∧ 30 ≤ mark z ∧
    test win.sum floor (signed z.pose.y) (mark z)
  exit : ∀ z i, layout.vertex z → ¬layout.gate z →
    i ≤ Timed.clearance w 41 z.pose → layout.gate (row z i) →
    i = 1 ∧ 1 < Timed.clearance w 41 z.pose ∧ chamber z ∧
    ((minimum root.gravity (mark z)).units ≤ (Timed.clearance w 41 z.pose:Int)*scale → mark z = 63)

variable {win : Window w root} {g : Geometry layout win}

-- The physical state before a live action. No estimated phase is
-- needed: the comparison between doors uses actual normalized cells.
structure At (g : Geometry layout win) (s : State) (t : Nat) : Prop where
  valid : Reach.Valid w s.body
  live : s.done = false
  held : s.held
  vertex : layout.vertex s.target
  low : s.body.low = root.body.low
  immune : 30 < s.body.total.val
  turns : root.body.turns.val ≤ s.body.turns.val
  aligned : s.now.val%5 = 0
  clock : here s = here root+t
  rate : s.gravity = CoastWave.rate root t
  up : root.gravity ≤ s.gravity
  openPath : layout.productive s.target → ¬layout.gate s.target ∧ g.mark s.target ≤ s.body.turns.val ∧
    (g.chamber s.target → Grid s.body ∧ (t ≤ win.stop → Credit root win.stop t g.floor s.body))

theorem At.pos (h : At g s t) : 0 ≤ s.gravity.units := Int.le_trans win.initial.1 h.up

theorem At.least (h : At g s t) : 1 ≤ minimum s.gravity s.body.turns.val :=
  Int.le_trans win.whole (RowBudget.probe_mono win.initial.1 h.up h.turns (by omega))

theorem At.one (h : At g s t) (legal : legalCut s d) : 1 ≤ distance w s d := by
  cases soft : s.soft with
  | false => exact Int.le_trans h.least (RowBudget.least h.aligned legal soft h.pos)
  | true =>
    exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
      (OrbitEntry.infinite_floor win.sdf soft h.aligned legal)

theorem At.sample (h : At g s t) (legal : legalCut s d) : Sample w s d := by
  intro plain small
  have err := OrbitEntry.travel_error (w:=w) h.aligned legal plain
    ⟨h.pos,Int.le_trans (Int.le_of_lt small) (by decide)⟩
  refine ⟨h.one legal,?_⟩
  simp only [BoundaryFlight.Stride.Accurate,Int.ofNat_succ] at err ⊢;omega

theorem At.report (h : At g s t) (move : Move w s q n kick) : Report w 2000000 s q n kick :=
  Aperture.report win.sdf h.valid h.pos move (by have := h.pos;simp only [Base,scale,Nat.reducePow];omega)

private theorem At.opened (h : At g s t) (early : t < win.stop) : minimum s.gravity 63 < GateLoss.skip := by
  rw [h.rate];exact win.ledger.opened early

private theorem At.priced (h : At g s t) (single : Aligned w s.body) (move : Move w s q n kick)
    (gate : Door w s q n) (early : t < win.stop) : FlightCost root t n s q := by
  obtain ⟨d,rfl,rfl,on',legal,align,plain,one,fit,live,_⟩ := through (h.report move).motion move gate
  have fly := (OrbitEntry.aligned_probe h.valid single on' legal one live).resolve_right
    (fun over => Int.not_le.mpr over.1 fit)
  exact flight h.pos h.clock h.rate h.least (h.opened early) align legal plain fly.2

-- A terminal row after the scan ends would already skip from cell
-- one. Earlier launches pay the two one-row deficits, including the
-- final airborne beat, against the same accumulated gravity bill.
theorem At.finish (h : At g s t) (single : Aligned w s.body) (move : Move w s q n kick)
    (gate : Door w s q n) (useful : layout.productive s.target) (inside : g.chamber s.target)
    (hot : (minimum root.gravity (g.mark s.target)).units ≤
      (Timed.clearance w 41 s.body.pose:Int)*scale → g.mark s.target = 63)
    (limit : t+n ≤ win.deadline) : False := by
  obtain ⟨_,mark,room⟩ := h.openPath useful
  obtain ⟨grid,paid⟩ := room inside
  obtain ⟨d,rfl,rfl,on',legal,align,plain,one,fit,_,next⟩ := through (h.report move).motion move gate
  have cheapest := RowBudget.probe_mono win.initial.1 h.up mark (by omega)
  have least := RowBudget.least (w:=w) align legal plain h.pos
  have forced := hot (Int.le_trans cheapest (Int.le_trans least fit))
  have full : s.body.turns.val = 63 := by omega
  have trace := Reach.step (s:=s) h.valid (.wait d)
  have same := h.held.trans (trace.held h.held).symm
  have kind := trace.kind
  rw [if_pos same] at kind
  have open' := GateLoss.gate_open h.valid grid on' legal align plain h.pos full one fit kind next gate.1.2.1
  have early : t < win.stop := by
    rcases win.finish with eq|closed
    · omega
    · apply Nat.lt_of_not_ge;intro late
      rw [h.rate] at open'
      exact Int.not_le.mpr open' (GateLoss.later win.initial.1 late closed)
  exact (paid (Nat.le_of_lt early)).finish (h.priced single move gate early) gate full early

-- Entering the room establishes a new account, with no hypothesis
-- whatsoever on a previous visit or on the incoming raw phase.
theorem At.enter (h : At g s t) (single : Aligned w s.body) (move : Move w s q n kick)
    (gate : Door w s q n) (useful : layout.productive s.target) (height : g.floor ≤ signed q.body.pose.y)
    (charged : 30 ≤ g.mark s.target)
    (permit : test win.sum g.floor (signed s.body.pose.y) (g.mark s.target))
    (turns : s.body.turns.val ≤ q.body.turns.val) :
    Grid q.body ∧ (t+n ≤ win.stop → Credit root win.stop (t+n) g.floor q.body) := by
  have label := (h.openPath useful).2.1
  obtain ⟨_,_,_,_,grid,_⟩ := crossing (h.report move).motion gate.1
  refine ⟨grid,fun before => ?_⟩
  have above : g.floor ≤ signed s.body.pose.y := by have := gate.1.2.1;omega
  have span : signed s.body.pose.y-g.floor ≤ 41 := by
    obtain ⟨z,_,clear,eq⟩ := g.member
    have := clear_y _ _ clear
    have := clear_y _ _ h.valid.free
    omega
  have enough := GateHeight.accepted win.initial.1 win.ledger ⟨above,span⟩ ⟨charged,by omega⟩ permit
  have less : left g.floor s.body ≤ reserve g.floor (signed s.body.pose.y) (g.mark s.target) :=
    lower_label above label (by omega)
  have early : t < win.stop := by have := gate.1.1;omega
  exact GateStep.enter (h.priced single move gate early) gate height turns
    (by simp only [unit,scale,Nat.reducePow] at enough ⊢;omega)

-- An overrun cannot increase the phase deficit, no matter how long
-- the piece stayed on support. A complete cut pays its real duration.
theorem At.inside (h : At g s t) (single : Aligned w s.body) (legal : legalCut s d)
    (live : (gravity w s d).done = false) (old : Grid s.body)
    (credit : t ≤ win.stop → Credit root win.stop t g.floor s.body)
    (turns : s.body.turns.val ≤ (gravity w s d).body.turns.val)
    (above : g.floor ≤ signed (gravity w s d).body.pose.y) :
    let q := gravity w s d
    Grid q.body ∧ (t+(d.val+1) ≤ win.stop → Credit root win.stop (t+(d.val+1)) g.floor q.body) := by
  let q := gravity w s d
  have one := h.one legal
  rcases OrbitEntry.aligned_probe h.valid single h.live legal one live with ⟨fits,fly⟩|⟨_,same,_⟩
  · refine ⟨fly.1,fun before => ?_⟩
    have plain : s.soft = false := by
      cases soft : s.soft
      · rfl
      · have large := OrbitEntry.infinite_floor win.sdf soft h.aligned legal
        have room : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target h.vertex
        simp only [scale,Nat.reducePow] at fits large;omega
    exact (credit (by omega)).fly (q:=q)
      (flight h.pos h.clock h.rate h.least (h.opened (by omega)) h.aligned legal plain fly) above turns
  · obtain ⟨_,stop⟩ := BoundaryFlight.Stride.carry_wait h.valid win.sdf h.live legal live h.aligned (fun _ _ => one)
    have motion : Grid q.body ∧ signed q.body.pose.y ≤ signed s.body.pose.y := by
      rcases stop with idle|⟨_,down,grid,_⟩
      · dsimp only [q];rw [idle];exact ⟨old.copy rfl rfl,Int.le_refl _⟩
      · exact ⟨grid,Int.le_of_lt down⟩
    have space := paid_rows (n:=0) (y:=signed s.body.pose.y) above
      (by have := motion.2;change signed (gravity w s d).body.pose.y ≤ _ at this;omega) turns (by omega)
    rw [Int.ofNat_zero,Int.zero_mul,Int.add_zero] at space
    exact ⟨motion.1,fun before => (credit (by omega)).slide (q:=q) same space _⟩

end FirstLock.GateRoom
