import SwingTable
import CoastEntry

/- An odd gate is screened only on the suffix where lock pressure is
   already maximal. The origin may be an earlier, less charged state.
   The scan is geometric: include every gate along each feasible ray,
   not just those attainable on a chosen simulated partition. -/
namespace FirstLock.SwingEntry
open Scalar Dominance Agenda Aperture CoastMotion CoastWave
open CoastLine (Speed)
open SwingTable (Screen)
open OrbitEntry (rows minimum Aligned)
open TurnTravel (row)
open BoundaryFlight.Stride (Grid cell cell_range lead first_cost)

variable {w : World} {root s q : State} {b c : Body} {last t n : Nat}
  {k : Bool} {d : Fin 10} {wanted : Spatial.Signature → Prop}
  {layout : Layout w root wanted}

-- A lower label can be checked against individual turn/shift edges
-- and downward rays. Only productive, record-free edges matter.
structure Scan (layout : Layout w root wanted) where
  minimumCharge : Target → Nat
  trace : SwingTable.Plan root
  tap : ∀ z q, layout.vertex z → layout.productive q → Tap w z q →
    minimumCharge q ≤ if q.pose.rot = z.pose.rot then minimumCharge z else min 63 (minimumCharge z+1)
  ray : ∀ z n, layout.vertex z → n ≤ Timed.clearance w 41 z.pose → layout.productive (row z n) →
    minimumCharge (row z n) ≤ minimumCharge z
  exit : ∀ z, layout.vertex z → ¬layout.gate z →
    let charge := max (minimumCharge z) root.body.turns.val
    (minimum root.gravity charge).units ≤ (Timed.clearance w 41 z.pose:Int)*scale →
    ∀ i, i < Timed.clearance w 41 z.pose → layout.gate (row z (i+1)) →
      i%2 = 0 ∧ (trace.full → charge = 63) ∧ (i+1,Timed.clearance w 41 z.pose) ∈ trace.exits

variable {scan : Scan layout}

-- The source row of any live flight which reaches a gate is included
-- by the minimum-probe filter. This argument uses the launch clock,
-- not the gravity at the far end of a frame-crossing cut.
theorem odd_gate (vertex : layout.vertex s.target) (outside : ¬layout.gate s.target)
    (label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val)
    (hot : scan.trace.full ∨ s.body.turns.val = 63)
    (pos : 0 ≤ root.gravity.units) (up : root.gravity ≤ s.gravity)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (space : n ≤ Timed.clearance w 41 s.body.pose) (gate : layout.gate (row s.target n)) :
    n%2 = 1 ∧ s.body.turns.val = 63 ∧ (n,Timed.clearance w 41 s.body.pose) ∈ scan.trace.exits := by
  have small := RowBudget.probe_mono pos up label (by omega)
  have now : 0 ≤ s.gravity.units := Int.le_trans pos up
  have least := RowBudget.least (w:=w) aligned legal plain now
  have room := Int.le_trans small (Int.le_trans least fits)
  cases n with
  | zero => exact False.elim (outside gate)
  | succ i =>
    obtain ⟨odd,full,member⟩ := scan.exit _ vertex outside room i space gate
    refine ⟨by omega,?_,member⟩
    rcases hot with all|already
    · have := full all;omega
    · exact already

-- Use a grid cell as-is. Before the first normalization a translation
-- can change the side of a tie: test both possible opening cells.
inductive Phase (scan : Scan layout) (last t : Nat) (b : Body) : Prop where
  | grid (norm : Grid b) (safe : Screen scan.trace last t b.turns.val (cell b))
  | raw (origin : Body) (valid : Reach.Valid w origin)
      (path : Raw origin.y origin.pose.row b.y b.pose.row)
      (low : Screen scan.trace last t b.turns.val (OrbitEntry.lower origin))
      (high : Screen scan.trace last t b.turns.val (OrbitEntry.upper origin))

theorem Phase.price (h : Phase scan last t b) (align : lead b ≤ cell b) :
    Screen scan.trace last t b.turns.val (cell b) := by
  cases h with
  | grid _ safe => exact safe
  | raw origin valid path low high =>
    have left := trial_le valid path
    have right := cell_le_trial valid path
    have gap := trial_gap valid
    have := cell_range b
    have either : cell b = OrbitEntry.lower origin ∨ cell b = OrbitEntry.upper origin := by
      unfold OrbitEntry.lower OrbitEntry.upper;omega
    rcases either with eq|eq
    · rw [eq];exact low
    · rw [eq];exact high

theorem Phase.tap (h : Phase scan last t b) (move : ∀ origin, Transfer origin b c)
    (raise : b.turns.val ≤ c.turns.val) : Phase scan last t c := by
  have cap : c.turns.val ≤ 63 := by omega
  cases h with
  | grid norm safe =>
    obtain ⟨grid,same⟩ := (move b).2 norm
    exact .grid grid (by rw [same];exact safe.tap raise cap)
  | raw origin valid path low high =>
    rcases (move origin).1 path with shifted|⟨grid,same,align⟩
    · exact .raw origin valid shifted (low.tap raise cap) (high.tap raise cap)
    · have paid := Phase.price (scan:=scan) (.raw origin valid path low high) align
      exact .grid grid (by rw [same];exact paid.tap raise cap)

-- A launch in the second twenty-beat window can see up to four
-- rises, even starting in slot nine. Keep the four rounded additions
-- in order, not a single multiplication of the gravity step.
set_option maxRecDepth 4096 in
theorem four_rises (initial : root.gravity < frac 7 2) (age : t < 40) :
    rate root t ≤ frac 7 2+increment+increment+increment+increment := by
  let top := frac 7 2
  have next {a b : Scalar} (le : a ≤ b) : a+increment ≤ b+increment :=
    TurnTravel.ordered (Int.add_le_add_right le _) (by decide)
  have zero : root.gravity ≤ top := Int.le_of_lt initial
  have one := next zero
  have two := next one
  have three := next two
  have four := next three
  unfold rate OrbitSchedule.rateAt
  let n := (here root+t)/10-max (here root/10) 7200
  have cases' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by dsimp only [n];omega
  dsimp only [n] at cases'
  rcases cases' with eq|eq|eq|eq|eq <;> rw [eq]
  · exact Int.le_trans zero (by dsimp only [top];decide)
  · exact Int.le_trans one (by dsimp only [top];decide)
  · exact Int.le_trans two (by dsimp only [top];decide)
  · exact Int.le_trans three (by dsimp only [top];decide)
  · exact four

-- Discharges the ordinary speed guard for the extended odd-gate
-- search. Whether to extend a particular scan is a runtime decision.
set_option maxRecDepth 4096 in
theorem forty_peak (initial : root.gravity < frac 7 2) (length : last ≤ 40) :
    ∀ t, t < last → rate root t < 4 := by
  have tight : frac 7 2+increment+increment+increment+increment < frac 3500234 1000000 := by decide
  exact fun t lt => Int.lt_trans (Int.lt_of_le_of_lt (four_rises (t:=t) initial (by omega)) tight) (by decide)

-- Exercise the extension on the slot-nine clock: a deficit before the
-- rises, then a gain. For the single support exit (3,3), the relaxed
-- layer-20 label (three missing lanes, twenty single beats) first
-- fits column 25. This is a price check, not a reachability claim.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem second_window :
    let b := {OrbitEntry.opening.body with pose:=Pose.make .l 3 20,y:=frac 1715 100,turns:=55,total:=31}
    let s := {OrbitEntry.opening with now:=360045,gravity:=frac 34999 10000,body:=b}
    let p : SwingTable.Plan s := ⟨40,true,[(3,3)],⟨OrbitEntry.lower b,OrbitEntry.upper b⟩,false⟩
    let delta := fun t => (SwingReach.edge s t 1).high-2000000
    let cell := (List.range 20).foldl (fun x t => max 1 ((x+delta t)%1000000)) (p.start.low-3*50000)
    let cap := fun k => SwingReach.limit (p.due 20 k) ⟨cell,cell⟩ (k-21)
    p.start.low = 150000 ∧ p.start.high = 150000 ∧
      rate s 10 < frac 7 2 ∧ frac 7 2 ≤ rate s 20 ∧
      delta 0 = -10 ∧ delta 1 = -4 ∧ delta 11 = 2 ∧ cell = 999968 ∧
      cap 21 = 0 ∧ cap 22 = 0 ∧ cap 23 = 0 ∧ cap 24 = 0 ∧ cap 25 = 63 ∧
      (SwingReach.edge s 39 1).high = 2000013 := by
  dsimp only;decide

-- Root facts for the screen. The pressure and immunity tests are made
-- on the state actually pruned, not inferred from the root turn count.
structure Window (w : World) (root : State) (last : Nat) : Prop where
  sdf : w.handling.sdf = 41
  gravity : 0 ≤ root.gravity.units ∧ root.gravity < frac 7 2
  whole : 1 ≤ minimum root.gravity root.body.turns.val
  peak : ∀ t, t < last → CoastWave.rate root t < 4

structure Ready (scan : Scan layout) (last t : Nat) (s : State) : Prop where
  valid : Reach.Valid w s.body
  live : s.done = false
  held : s.held
  vertex : layout.vertex s.target
  low : s.body.low = root.body.low
  cap : s.body.resets.val = 15
  immune : 30 < s.body.total.val
  turns : root.body.turns.val ≤ s.body.turns.val
  hot : scan.trace.full ∨ s.body.turns.val = 63
  align : s.now.val%5 = 0
  clock : here s = here root+t
  rate : s.gravity = CoastWave.rate root t
  up : root.gravity ≤ s.gravity
  within : last ≤ scan.trace.horizon
  phase : Phase scan last t s.body
  label : layout.productive s.target → ¬layout.gate s.target ∧ scan.minimumCharge s.target ≤ s.body.turns.val

private theorem Ready.pos (h : Ready scan last t s) (win : Window w root last) : 0 ≤ s.gravity.units :=
  Int.le_trans win.gravity.1 h.up

private theorem Ready.minimum (h : Ready scan last t s) (win : Window w root last) :
    1 ≤ minimum s.gravity s.body.turns.val :=
  Int.le_trans win.whole (RowBudget.probe_mono win.gravity.1 h.up h.turns (by omega))

private theorem Ready.one (h : Ready scan last t s) (win : Window w root last) (legal : legalCut s d) :
    1 ≤ distance w s d := by
  cases soft : s.soft with
  | false => exact Int.le_trans (h.minimum win) (RowBudget.least h.align legal soft (h.pos win))
  | true =>
    exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
      (OrbitEntry.infinite_floor win.sdf soft h.align legal)

-- Recover the positive first physical step, including an unnormalized
-- launch. Apply the reverse table at this exact slot and reject an
-- odd first entry even when it is several rows down the ray.
theorem Ready.flight (h : Ready scan last t s) (win : Window w root last) (single : Aligned w s.body)
    (legal : legalCut s d) (live : (gravity w s d).done = false) (limit : t+(d.val+1) ≤ last)
    (cap : (gravity w s d).body.resets.val = 15) (turns : s.body.turns.val ≤ (gravity w s d).body.turns.val) :
    let q := gravity w s d
    layout.vertex q.target ∧ Phase scan last (t+(d.val+1)) q.body ∧
      (layout.productive q.target → ¬layout.gate q.target ∧ scan.minimumCharge q.target ≤ q.body.turns.val) := by
  let q := gravity w s d
  have one := h.one win legal
  obtain ⟨fits,fly⟩ := (OrbitEntry.aligned_probe h.valid single h.live legal one live).resolve_right
    (fun over => by have := over.2.2;omega)
  have plain : s.soft = false := by
    cases soft : s.soft
    · rfl
    · have large := OrbitEntry.infinite_floor win.sdf soft h.align legal
      have small : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target h.vertex
      simp only [scale,Nat.reducePow] at fits large;omega
  have speed : Speed s.gravity := ⟨h.pos win,by rw [h.rate];exact win.peak _ (by omega)⟩
  have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
    (natural_target h.valid single h.live legal (.inr one)).1
  have down : 0 < rows s.body q.body := by
    have paid := (CoastLine.physical speed (h.minimum win) h.align legal plain fly).down
    have := cell_range s.body;have := cell_range q.body
    change (↑(d.val+1:Nat):Int)*1000000 ≤ CoastLine.displacement s.body q.body at paid
    unfold CoastLine.displacement at paid;omega
  have air : grounded w.board s.body.pose = false := by
    cases g : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos g] at room;omega
  obtain ⟨c,hit,fall⟩ := single air
  have paid := first_cost h.valid hit
  unfold rows at fall
  have safe := h.phase.price (by omega)
  have cut := SwingReach.cut h.clock legal limit
  have charged : 30 ≤ s.body.turns.val := by
    have lo := CoastLine.natural_min speed (h.minimum win)
    have hi := CoastLine.prices speed
    unfold CoastLine.boost at lo;omega
  obtain ⟨k,bump,run⟩ := SwingReach.travel speed h.align h.clock h.rate legal plain charged fly
  have next := safe.advance cut turns (by omega) run
  let n := (rows s.body q.body).toNat
  have cast : (n:Int) = rows s.body q.body := Int.toNat_of_nonneg (by omega)
  have fit : n ≤ Timed.clearance w 41 s.target.pose := by change n ≤ Timed.clearance w 41 s.body.pose;omega
  have place : q.target = row s.target n := fall_location h.live legal live cast.symm (by omega)
  change layout.vertex q.target ∧ Phase scan last (t+(d.val+1)) q.body ∧ _
  refine ⟨by rw [place];exact layout.ray _ _ h.vertex fit,.grid fly.1 next,?_⟩
  change layout.productive q.target → ¬layout.gate q.target ∧ scan.minimumCharge q.target ≤ q.body.turns.val
  rw [place];intro kept
  have src := Layout.prefix h.vertex fit kept (Nat.zero_le _)
  obtain ⟨outside,label⟩ := h.label src
  refine ⟨fun gate => ?_,Nat.le_trans (scan.ray _ _ h.vertex fit kept) (Nat.le_trans label turns)⟩
  have lower : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val := by have := h.turns;omega
  obtain ⟨_,full,member⟩ := odd_gate h.vertex outside lower h.hot win.gravity.1 h.up h.align legal plain fits fit gate
  have space : Timed.clearance w 41 s.body.pose ≤ 38 := layout.room s.target h.vertex
  have whereAt : SwingDrift.launch root t (d.val+1) ≤ int (Timed.clearance w 41 s.body.pose) := by
    rw [SwingDrift.full_speed (w:=w) h.align h.clock h.rate plain full]
    change _ ≤ (int (Timed.clearance w 41 s.body.pose)).units
    rw [integral _ (by omega) (by omega)];exact fits
  change SwingReach.Travel root t (d.val+1) s.body.turns.val (cell s.body) (cell q.body)
    (rows s.body q.body) k bump at run
  rw [full,←cast] at run
  rw [full] at safe
  exact safe (SwingTable.terminal cut member whereAt run (cell_range _))

-- Once a record is set, the state is normalized and cannot lead
-- back into the productive closure. No drift claim is made there.
def Miss (layout : Layout w root wanted) (q : State) :=
  (q.done = false ∧ layout.vertex q.target ∧ ¬(layout.gate q.target ∧ layout.productive q.target)) ∨
  (q.done ∧ ¬wanted q.target.key)

private def Gone (layout : Layout w root wanted) (s : State) :=
  ∀ l, Miss layout (play w s l)

private theorem Ready.advance (h : Ready scan last t s) (win : Window w root last)
    (live : q.done = false) (trace : Reach.Trace w s q) (move : Move w s q n k)
    (align : q.now.val%5 = 0) (time : here q = here root+(t+n)) (rate : q.gravity = CoastWave.rate root (t+n))
    (record : q.body.low ≠ s.body.low → layout.vertex q.target ∧ Grid q.body)
    (next : q.body.resets.val = 15 → s.body.turns.val ≤ q.body.turns.val →
      layout.vertex q.target ∧ Phase scan last (t+n) q.body ∧
        (layout.productive q.target → ¬layout.gate q.target ∧ scan.minimumCharge q.target ≤ q.body.turns.val)) :
    Ready scan last (t+n) q ∨ Gone layout q := by
  have base : Base s 2000000 := by have := h.pos win;simp only [Base,scale,Nat.reducePow];omega
  have data := report win.sdf h.valid (h.pos win) move base
  have held := trace.held h.held
  rcases data.change with kept|⟨lower,low,_⟩
  case inr =>
    obtain ⟨vertex,grid⟩ := record (fun eq => by rw [eq] at lower;omega)
    have active := TurnTravel.regular_active trace.valid.free (interior_regular _ grid.inside)
    have dead : ¬layout.productive q.target := by
      intro useful
      have above : signed root.body.low ≤ signed q.body.pose.y := layout.high _ vertex useful
      rw [low,h.low] at lower;omega
    right;intro l
    rcases CoastEntry.no_return active live held vertex dead l with ⟨on',v,lost⟩|done
    · exact Or.inl ⟨on',v,fun key => lost key.2⟩
    · exact Or.inr done
  have cap : q.body.resets.val = 15 := by
    have fuel := trace.cost
    change min 40 (q.body.low.val-126)*16+(15-q.body.resets.val)+(if q.held then 0 else 41*16) ≤
      min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16) at fuel
    rw [held,h.held,kept.1,h.cap] at fuel;omega
  have up : root.gravity ≤ q.gravity := by
    have high : root.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt win.gravity.2) (by decide)
    have old : root.gravity.units ≤ s.gravity.units := h.up
    have := data.base;change root.gravity.units ≤ q.gravity.units;omega
  have hot := h.hot.imp_right (fun full => by have := kept.2;exact (by omega : q.body.turns.val = 63))
  obtain ⟨vertex,phase,label⟩ := next cap kept.2
  exact Or.inl ⟨trace.valid,live,held,vertex,kept.1.trans h.low,cap,Nat.lt_of_lt_of_le h.immune data.total,
    Nat.le_trans h.turns kept.2,hot,align,time,rate,up,h.within,phase,label⟩

private theorem Ready.wait (h : Ready scan last t s) (win : Window w root last)
    (single : Aligned w s.body) (legal : legalCut s d) (live : (gravity w s d).done = false)
    (limit : t+(d.val+1) ≤ last) :
    Ready scan last (t+(d.val+1)) (gravity w s d) ∨ Gone layout (gravity w s d) := by
  let q := gravity w s d
  have one := h.one win legal
  have sample : Sample w s d := by
    intro plain small
    have bound := OrbitEntry.travel_error (w:=w) h.align legal plain
      ⟨h.pos win,Int.le_trans (Int.le_of_lt small) (by decide)⟩
    refine ⟨one,?_⟩
    simp only [BoundaryFlight.Stride.Accurate,Int.ofNat_succ] at bound ⊢;omega
  have time : here q = here root+(t+(d.val+1)) := by
    have now := h.clock
    simp only [q,here,gravity_clock _ _ _ h.live legal,endTick] at now ⊢;omega
  have rate : q.gravity = CoastWave.rate root (t+(d.val+1)) := by
    have now := h.clock
    have before : s.gravity = OrbitSchedule.rateAt root (here s) := by rw [now];exact h.rate
    have actual : q.gravity = OrbitSchedule.rateAt root (here q) :=
      OrbitSchedule.advance_rate h.live legal (by omega) before
    rw [actual,time];rfl
  have align : q.now.val%5 = 0 := by
    dsimp only [q];rw [gravity_clock _ _ _ h.live legal];unfold endTick;omega
  refine h.advance win live (Reach.step (s:=s) h.valid (.wait d))
    (.fall d h.live legal h.align live sample) align time rate ?_ (h.flight win single legal live limit)
  intro fresh
  obtain ⟨_,idle|⟨_,down,grid,_⟩⟩ := BoundaryFlight.Stride.carry_wait h.valid win.sdf h.live legal
    live h.align (fun _ _ => one)
  · exact False.elim (fresh (by rw [idle]))
  · change signed q.body.pose.y < signed s.body.pose.y at down
    have room : rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) :=
      (natural_target h.valid single h.live legal (.inr one)).1
    have moved : 0 < rows s.body q.body := Int.sub_pos_of_lt down
    have cast := Int.toNat_of_nonneg (Int.le_of_lt moved)
    have pos : 0 < (rows s.body q.body).toNat := by omega
    have whereAt := fall_location h.live legal live cast.symm pos
    refine ⟨?_,grid⟩
    rw [whereAt];exact layout.ray _ _ h.vertex (by change _ ≤ Timed.clearance w 41 s.body.pose;omega)

private theorem tap_gravity (move : Move w s q 0 k) : q.gravity = s.gravity := by
  cases move with
  | flags _ _ eq _ => exact eq
  | side => unfold shift;dsimp only;split <;> rfl
  | twist => rfl

private theorem Ready.tap (h : Ready scan last t s) (win : Window w root last)
    (probes : Probes w s.body) (a : Action) (now : ∀ d, a ≠ .wait d)
    (live : ((motion w).step s a).done = false) :
    Ready scan last t ((motion w).step s a) ∨ Gone layout ((motion w).step s a) := by
  let q := (motion w).step s a
  obtain ⟨k,move⟩ := classify a h.held h.live live (fun d eq => False.elim (now d eq))
  have stamp : q.now = s.now := by
    cases a with
    | press => exact press_clock ..
    | release key => cases key <;> simp [q,motion,Motion.step,h.live]
    | wait d => exact False.elim (now d rfl)
  have tap : Move w s q 0 k := by
    cases a with
    | press | release => exact move
    | wait d => exact False.elim (now d rfl)
  have disabled : s.body.lowerKick = false := by
    simp [Body.lowerKick,show ¬s.body.total.val ≤ 30 by have := h.immune;omega]
  have data (origin : Body) := CoastMotion.tap (root:=origin) h.valid probes disabled tap
  obtain ⟨edge,_,fresh⟩ := data s.body
  have vertex : layout.vertex q.target := by
    rcases edge with same|step
    · rw [←same];exact h.vertex
    · exact (layout.tap _ _ h.vertex step).1
  have align : q.now.val%5 = 0 := by rw [stamp];exact h.align
  have time : here q = here root+t := by rw [here,stamp];exact h.clock
  refine h.advance win live (Reach.step h.valid a) tap align time ((tap_gravity tap).trans h.rate)
    (fun record => ⟨vertex,fresh record⟩) ?_
  intro _ turns
  refine ⟨vertex,h.phase.tap (fun origin => (data origin).2.1 h.immune) turns,fun kept => ?_⟩
  rcases edge with same|step
  · rw [←same] at kept ⊢
    have old := h.label kept
    exact ⟨old.1,Nat.le_trans old.2 turns⟩
  obtain ⟨_,before,back⟩ := layout.tap _ _ h.vertex step
  obtain ⟨outside,label⟩ := h.label (back kept)
  refine ⟨fun gate => outside (before gate),Nat.le_trans (scan.tap _ _ h.vertex kept step) ?_⟩
  change (if q.body.pose.rot = s.body.pose.rot then scan.minimumCharge s.target
    else min 63 (scan.minimumCharge s.target+1)) ≤ q.body.turns.val
  split
  · exact Nat.le_trans label turns
  · rename_i changed
    have spin := ((RowBudget.change win.sdf h.valid tap).resolve_left (fun e => changed e.1)).1
    omega

-- Every real press and release is considered. A successful hard drop
-- or natural lock would already have made its predecessor productive
-- and a gate, before any proposed odd entry can be bypassed.
theorem no_goal (h : Ready scan last t s) (win : Window w root last)
    (l : List Action) (checked : Checked w s l)
    (limit : here (play w s l) ≤ here root+last) : Miss layout (play w s l) := by
  induction l generalizing s t with
  | nil => exact Or.inl ⟨h.live,h.vertex,fun key => (h.label key.2).1 key.1⟩
  | cons a l ih =>
    let q := (motion w).step s a
    change here (play w q l) ≤ _ at limit
    obtain ⟨probes,tail⟩ := checked h.live
    cases live : q.done with
    | true =>
      have end' : play w s (a::l) = q := stopped w q l live
      rw [end'];refine Or.inr ⟨live,fun paid => ?_⟩
      have exit : layout.gate s.target ∧ layout.productive s.target := by
        rcases CoastMotion.finish h.held h.live a live with drop|⟨d,rfl,cut⟩
        · change wanted ((motion w).step s a).target.key at paid
          rw [drop,hard_target h.valid probes.1] at paid
          exact layout.drop _ h.vertex paid
        · change wanted (gravity w s d).target.key at paid
          rw [(natural_target h.valid probes.1 h.live cut (.inr (h.one win cut))).2 live] at paid
          exact Layout.natural h.vertex paid
      exact (h.label exit.2).1 exit.1
    | false =>
      by_cases wait : ∃ d, a = .wait d
      · obtain ⟨d,rfl⟩ := wait
        cases legal : legalCut s d with
        | false =>
          have idle : q = s := by simp [q,motion,Motion.step,gravity,legal]
          have skip : ∀ e, Action.wait d = .wait e → ¬legalCut s e := by
            intro e eq;cases eq;rw [legal];decide
          exact ih (s:=q) (t:=t) (by rw [idle];exact h) (tail skip) limit
        | true =>
          have end' := Nat.le_trans (Agenda.lower w q l) limit
          have cost : t+(d.val+1) ≤ last := by
            change here (gravity w s d) ≤ _ at end'
            have clock := h.clock
            simp only [here,gravity_clock _ _ _ h.live legal,endTick] at clock end';omega
          rcases h.wait win probes.1 legal live cost with after|gone
          · have flight := OrbitEntry.aligned_probe h.valid probes.1 h.live legal (h.one win legal) live
            have grid := (flight.resolve_right (fun over => by have := after.cap;have := over.2.2;omega)).2.1
            have active := TurnTravel.regular_active after.valid.free (interior_regular _ grid.inside)
            exact ih after (CoastMotion.checked active l) limit
          · exact gone l
      · rcases h.tap win probes a (fun d eq => wait ⟨d,eq⟩) live with after|gone
        · exact ih after (tail (fun d eq => False.elim (wait ⟨d,eq⟩))) limit
        · exact gone l

theorem no_hit (h : Ready scan last t s) (win : Window w root last)
    (closed : ∀ z, layout.vertex z → layout.gate z → layout.productive z)
    (l : List Action) (checked : Checked w s l)
    (limit : here (play w s l) ≤ here root+last) :
    let q := play w s l
    (q.done = false ∧ ¬layout.gate q.target) ∨ (q.done ∧ ¬wanted q.target.key) := by
  rcases no_goal h win l checked limit with ⟨on',v,miss⟩|done
  · exact Or.inl ⟨on',fun gate => miss ⟨gate,closed _ v gate⟩⟩
  · exact Or.inr done

theorem lower_bound (h : Ready scan last t s) (win : Window w root last)
    (l : List Action) (checked : Checked w s l)
    (locked : (play w s l).locked) (paid : wanted (play w s l).target.key) :
    here root+last+1 ≤ here (play w s l) := by
  apply Nat.le_of_not_gt;intro early
  rcases no_goal h win l checked (by omega) with ⟨on',_⟩|⟨_,miss⟩
  · simp [State.done,locked] at on'
  · exact miss paid

-- The whole window can be pruned from the launch if both normalized
-- endpoints pass. ProbeMap is the same finite raw-prefix check used
-- by the other coast certificates. No premise quantifies over times
-- or outcomes of competing key sequences.
theorem from_launch (start : CoastEntry.Start w root last)
    (probes : ProbeMap w root) (label : scan.minimumCharge root.target ≤ root.body.turns.val)
    (hot : scan.trace.full ∨ root.body.turns.val = 63)
    (within : last ≤ scan.trace.horizon)
    (low : Screen scan.trace last 0 root.body.turns.val (OrbitEntry.lower root.body))
    (high : Screen scan.trace last 0 root.body.turns.val (OrbitEntry.upper root.body))
    (l : List Action) (locked : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here root+last+1 ≤ here (play w root l) := by
  have rate : root.gravity = CoastWave.rate root 0 := by
    unfold CoastWave.rate OrbitSchedule.rateAt
    rw [show (here root+0)/10-max (here root/10) 7200 = 0 by omega];rfl
  have ready : Ready scan last 0 root :=
    ⟨start.valid,start.live,start.held,layout.source.1,rfl,start.cap,start.immune,Nat.le_refl _,hot,
      start.aligned,rfl,rate,Int.le_refl _,within,.raw root.body start.valid .start low high,
      fun _ => ⟨layout.source.2,label⟩⟩
  exact lower_bound ready ⟨start.sdf,start.initial,start.whole,start.peak⟩ l (probes.checked l) locked paid

-- On an all-full scan the earliest feasible terminal offer itself
-- is a lower bound. The sentinel (horizon+1) excludes every lock in
-- the window; no reverse residue hypothesis is needed at launch.
theorem earliest (start : CoastEntry.Start w root last)
    (probes : ProbeMap w root) (label : scan.minimumCharge root.target ≤ root.body.turns.val)
    (all : scan.trace.full) (within : last ≤ scan.trace.horizon) (early : last < scan.trace.earliest)
    (init : scan.trace.start.low ≤ OrbitEntry.lower root.body ∧ OrbitEntry.upper root.body ≤ scan.trace.start.high)
    (l : List Action) (locked : (play w root l).locked) (paid : wanted (play w root l).target.key) :
    here root+last+1 ≤ here (play w root l) := by
  have order : OrbitEntry.lower root.body ≤ OrbitEntry.upper root.body := by
    have := trial_gap start.valid;unfold OrbitEntry.lower OrbitEntry.upper;omega
  have paidStart := Nat.le_of_lt start.charged
  exact from_launch start probes label (.inl all) within
    (fun hit => Nat.not_le_of_lt early (hit.earliest within paidStart all (.inr rfl) (by omega)))
    (fun hit => Nat.not_le_of_lt early (hit.earliest within paidStart all (.inr rfl) (by omega))) l locked paid

-- The spare-reset case concerns the prefix *before* Ready. A first
-- successful shift (including an instant slam) or turn consumes the
-- remaining reset unless a new low is reached. A blocked button,
-- release or change of flags is not such an action.
def Inherited : Aperture.Check :=
  fun s q _ _ => q.body.low = s.body.low ∧ s.gravity < 4

private theorem spend (valid : Reach.Valid w s.body) (sdf : w.handling.sdf = 41)
    (move : Move w s q n k) (same : Inherited s q n k) (old : 14 ≤ s.body.resets.val) :
    s.body.resets.val ≤ q.body.resets.val ∧
      (q.body.resets.val < 15 → q.body.turns = s.body.turns ∧
        (grounded w.board s.body.pose → q.body.pose = s.body.pose ∧ q.body.y = s.body.y)) := by
  obtain ⟨low,small⟩ := same
  cases move with
  | flags _ eq _ _ => rw [eq];exact ⟨Nat.le_refl _,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩
  | twist =>
    simp only [Body.turn,Body.resetDelay,Body.moved,cap] at low ⊢
    split <;> simp only <;> omega
  | side dx _ =>
    unfold shift at low ⊢;dsimp only at low ⊢;split
    · exact ⟨Nat.le_refl _,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩
    rename_i clear
    rw [if_neg clear] at low
    let a := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    let c := if w.instant s then slam w 41 a else a
    have v : Reach.Valid w a := by
      refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
        simp only [Reach.Band,a,Body.moved,row_side] <;> first | exact valid.band | exact valid.fresh
    have run : BoundaryFlight.Stride.Course a c := by
      dsimp only [c];split
      · exact (BoundaryFlight.Stride.slam_course v 41).2
      · exact .refl _
    change c.resetDelay.low = a.low at low
    have eq : c.low = a.low := by unfold Body.resetDelay at low;split at low <;> exact low
    have paid : c.resetDelay.resets.val = 15 := by
      obtain ⟨_,_,_,keep⟩ := run.counters.resolve_left (fun fresh => by
        have h := fresh.1;rw [←fresh.2.1,eq] at h;omega)
      have cost : a.resets.val = 15 := by simp only [a,Body.moved,cap];omega
      unfold Body.resetDelay;split <;> exact (congrArg Fin.val keep).trans cost
    change s.body.resets.val ≤ c.resetDelay.resets.val ∧ (c.resetDelay.resets.val < 15 → _)
    exact ⟨by omega,fun bad => False.elim (by omega)⟩
  | fall d on' legal align live sample =>
    have one : 1 ≤ distance w s d := by
      cases soft : s.soft with
      | false => exact (sample soft (Int.lt_trans small (by decide))).1
      | true =>
        exact Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int))
          (OrbitEntry.infinite_floor sdf soft align legal)
    obtain ⟨_,idle|⟨course,down,_,_⟩⟩ := BoundaryFlight.Stride.carry_wait valid sdf on' legal live align
      (fun _ _ => one)
    · rw [idle];exact ⟨Nat.le_refl _,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩
    obtain ⟨_,_,turns,keep⟩ := course.counters.resolve_left (fun fresh => by
      have h := fresh.1;rw [←fresh.2.1,low] at h;omega)
    refine ⟨Nat.le_of_eq (congrArg Fin.val keep.symm),fun _ => ⟨turns,fun ground => ?_⟩⟩
    have single : Aligned w s.body := by intro air;rw [ground] at air;cases air
    have room := (natural_target valid single on' legal (.inr one)).1
    rw [Timed.clearance,if_pos ground] at room
    unfold rows at room;omega

-- If the last reset is still available, there has been no effective
-- tap. A grounded root is still there with its original launch height,
-- even if the lock timer and gravity clock have advanced.
theorem untouched (sdf : w.handling.sdf = 41) (initial : root.body.resets.val = 14)
    (pre : Route w Inherited root s t) :
    14 ≤ s.body.resets.val ∧ (s.body.resets.val < 15 → s.body.turns = root.body.turns ∧
      (grounded w.board root.body.pose → s.body.pose = root.body.pose ∧ s.body.y = root.body.y)) := by
  induction pre with
  | start => exact ⟨by omega,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩
  | step _ valid _ move kept ih =>
    obtain ⟨paid,still⟩ := spend valid sdf move kept ih.1
    refine ⟨Nat.le_trans ih.1 paid,fun left => ?_⟩
    obtain ⟨turns,prior⟩ := ih.2 (Nat.lt_of_le_of_lt paid left)
    obtain ⟨next,unchanged⟩ := still left
    refine ⟨next.trans turns,fun ground => ?_⟩
    obtain ⟨pose,y⟩ := prior ground
    obtain ⟨same,height⟩ := unchanged (by rw [pose];exact ground)
    exact ⟨same.trans pose,height.trans y⟩

-- A grounded spare tests a delayed start directly, at the actual
-- departure frame. Subsequent taps can translate a half-cell tie:
-- use the normalized launch, not the raw cell on the original row.
theorem delayed {p : SwingTable.Plan root} (sdf : w.handling.sdf = 41)
    (valid : Reach.Valid w root.body) (initial : root.body.resets.val = 14)
    (ground : grounded w.board root.body.pose) (mode : p.grounded)
    (pre : Route w Inherited root s t) (left : s.body.resets.val < 15)
    (within : last ≤ p.horizon) (charged : 30 ≤ root.body.turns.val) (all : p.full)
    (start : p.start.low ≤ OrbitEntry.lower root.body ∧ OrbitEntry.upper root.body ≤ p.start.high)
    (raw : Raw s.body.y s.body.pose.row b.y b.pose.row) (align : lead b ≤ cell b)
    (hit : SwingTable.Needed p last t s.body.turns.val (cell b)) : p.earliest ≤ last := by
  obtain ⟨turns,same⟩ := (untouched sdf initial pre).2 left
  rw [(same ground).1,(same ground).2] at raw
  rw [turns] at hit
  have lo := trial_le valid raw
  have hi := cell_le_trial valid raw
  have := cell_range b
  exact hit.earliest within charged all (Or.inl ⟨by omega,mode⟩)
    (by unfold OrbitEntry.lower OrbitEntry.upper at start;omega)

-- For an airborne spare a live overrun can finish on the support.
-- The whole attempted interval then preserves the normalized cell.
-- It can be covered by a chain of copied one-beat rows in due.
theorem overrun {p : SwingTable.Plan root} (mode : p.grounded = false)
    (valid : Reach.Valid w s.body) (single : Aligned w s.body) (on' : s.done = false)
    (legal : legalCut s d) (one : 1 ≤ distance w s d) (live : (gravity w s d).done = false)
    (over : (Timed.clearance w 41 s.body.pose:Int)*scale < (distance w s d).units)
    (pressure : root.body.resets.val ≤ (gravity w s d).body.resets.val)
    (charge : s.body.turns.val ≤ (gravity w s d).body.turns.val)
    (hit : SwingTable.Needed p last (t+(d.val+1)) (gravity w s d).body.turns.val
      (cell (gravity w s d).body)) : SwingTable.Needed p last t s.body.turns.val (cell s.body) := by
  obtain ⟨_,same,spare⟩ := (OrbitEntry.aligned_probe valid single on' legal one live).resolve_left
    (fun fit => Int.not_le.mpr over fit.1)
  rw [same] at hit
  obtain ⟨k,late,within,window⟩ := hit.idle (by omega) (by omega) mode
  exact ⟨k,late,within,window.weaken ⟨Int.le_refl _,Int.le_refl _⟩ charge (by omega) (Nat.le_refl _)⟩

end FirstLock.SwingEntry
