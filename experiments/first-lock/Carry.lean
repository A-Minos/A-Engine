import Aperture

/- Graph::reachable, carry branch. Follow the original input tape and
   transfer a lower bound at the actual row. The pressure test and the
   work queue are separate from the phase and counter calculation. -/
namespace FirstLock.Carry
open Scalar Dominance BoundaryFlight.Stride Aperture

structure Label where
  low : Int
  turns : Nat
  resets : Nat
  phase : Int

variable {w : World} {root s q : State} {b c : Body} {a : Label} {d : Fin 10}

-- The two clamps in minimum_travel are inactive at the root: g < 20
-- and the turn count is at most 63. Keep binary operations in order.
def travel (g : Scalar) (i : Nat) := g/10 + frac 1 20*int (i-30:Nat)
def minimum (g : Scalar) (i : Nat) := (travel g i*1000000 + frac 4999 10000).floor

-- Allow the actual wait to be shorter than the nominal single beat
-- by 0.00004 microcell, e.g. after a subtraction of frame endpoints.
-- No upper bound or approximation of the resulting height is needed.
def Sample (w : World) (s : State) (d : Fin 10) :=
  s.soft = false → s.gravity < 400 →
    let x := distance w s d
    1 ≤ x ∧ 100000000000*((travel s.gravity s.body.turns.val).units-x.units) ≤ 4*(scale:Int)

private theorem mono {g h : Scalar} {i j : Nat} (up : g ≤ h) (turns : i ≤ j) (cap : j ≤ 63) :
    travel g i ≤ travel h j := by
  have base : (g/10).units ≤ (h/10).units :=
    TurnTravel.ordered (Int.mul_le_mul_of_nonneg_right up (by decide)) (by decide)
  have charge : (int (i-30:Nat)).units ≤ (int (j-30:Nat)).units := by
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have boost : (frac 1 20*int (i-30:Nat)).units ≤ (frac 1 20*int (j-30:Nat)).units :=
    TurnTravel.ordered (Int.mul_le_mul_of_nonneg_left charge (by decide)) (by decide)
  exact TurnTravel.ordered (Int.add_le_add base boost) (by decide)

theorem lower (start : 0 ≤ root.gravity ∧ root.gravity < 20) (up : root.gravity ≤ s.gravity)
    (turns : a.turns ≤ s.body.turns.val) (sample : Sample w s d)
    (natural : s.soft = false) (below : s.gravity < 400) :
    minimum root.gravity a.turns ≤ sharp (distance w s d).units := by
  let p := travel root.gravity a.turns
  have right : p ≤ travel 20 63 := mono (Int.le_of_lt start.2) (by omega) (by decide)
  have left : travel 0 0 ≤ p := mono start.1 (Nat.zero_le _) (by omega)
  have zero : 0 ≤ p.units := Int.le_trans (by decide) left
  have limit : p.units ≤ 4*(scale:Int) := Int.le_trans right (by decide)
  have close := (sample natural below).2
  have cap : p.units ≤ (travel s.gravity s.body.turns.val).units := mono up turns (by omega)
  have slack : (frac 4999 10000).units + 2*quantum ≤ 49991*(scale:Int)/100000 := by decide
  have upper := (Aperture.scaled p (frac 4999 10000) (by omega) (by decide)).2
  change (p*1000000 + frac 4999 10000).units/(scale:Int) ≤ _
  simp only [sharp,quantum,scale,Nat.reducePow] at close slack upper ⊢;omega

def initial (root : State) : Label :=
  ⟨signed root.body.low,root.body.turns.val,root.body.resets.val,
    max 0 (((root.body.y-int (root.body.pose.row-1))*1000000)+frac 4999 10000).floor⟩

def Label.pressed (a : Label) := {a with resets:=min 15 (a.resets+1)}

def Label.turn (a : Label) (root : State) (i : Nat) :=
  {a.pressed with
    turns := min 63 (a.turns+1)
    phase := if i > 1 ∧ root.body.total.val < 31 then min a.phase 100000 else a.phase}

-- A record is checked after the phase was computed on the old label.
def Label.land (a : Label) (y phase : Int) : Label :=
  if y < a.low then ⟨y,0,0,phase⟩ else {a with phase}

def Label.slide (a : Label) (p y : Int) : Label :=
  if y < p then a.pressed.land y (if y < p-1 then 1 else a.phase) else a.pressed

def Label.fall (a : Label) (g : Scalar) (p y : Int) (support : Bool) : Option Label :=
  let rows := p-y
  let next := max 1 (minimum g a.turns + a.phase - rows*1000000)
  if support then some (a.land y (if 1 < rows then 1 else min next a.phase))
  else if next ≥ 1000000 then none else some (a.land y next)

-- Off-grid before the first successful probe, or a normalized grid
-- cell afterwards. The raw case includes stalled restores and rotations
-- through an exact integer once the lifetime count is immune.
def Phase (root : State) (b : Body) (n : Int) :=
  (Raw root.body.y root.body.pose.row b.y b.pose.row ∧ n ≤ trial root.body (frac 4999 10000)) ∨
  (Grid b ∧ n ≤ cell b)

structure Covers (root : State) (a : Label) (b : Body) : Prop where
  low : signed b.low ≤ a.low
  turns : a.turns ≤ b.turns.val
  resets : a.resets ≤ b.resets.val
  total : root.body.total.val ≤ b.total.val
  ordinary : b.lowerKick = false
  phase : Phase root b a.phase

theorem Covers.bound (v : Reach.Valid w root.body) (h : Covers root a b) : a.phase ≤ lead b := by
  rcases h.phase with ⟨raw,lo⟩|⟨grid,lo⟩
  · exact Int.le_trans lo (trial_le v raw)
  · rwa [grid.lead_eq]

theorem start (ordinary : root.body.lowerKick = false) : Covers root (initial root) root.body := by
  refine ⟨Int.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,ordinary,Or.inl ⟨.start,?_⟩⟩
  dsimp only [initial,trial];omega

-- Any Pareto replacement with a higher available low and smaller
-- counters and phase can continue to follow the same physical suffix.
theorem Covers.weaken {z : Label} (h : Covers root a b) (low : a.low ≤ z.low)
    (turns : z.turns ≤ a.turns) (resets : z.resets ≤ a.resets) (phase : z.phase ≤ a.phase) :
    Covers root z b := by
  refine ⟨Int.le_trans h.low low,Nat.le_trans turns h.turns,Nat.le_trans resets h.resets,
    h.total,h.ordinary,?_⟩
  exact h.phase.imp (fun e => ⟨e.1,Int.le_trans phase e.2⟩) (fun e => ⟨e.1,Int.le_trans phase e.2⟩)

private theorem grid_kick (p : Grid b) : b.lowerKick = false := by
  simp [Body.lowerKick,p.inside.cell.2.2]

private theorem land {n : Int} (h : Covers root a b) (course : Course b c)
    (step : signed c.pose.y < signed b.pose.y) (grid : Grid c) (bound : n ≤ cell c) :
    Covers root (a.land (signed c.pose.y) n) c := by
  have count : root.body.total.val ≤ c.total.val := by rw [course.total];exact h.total
  have low := h.low
  have counters := course.counters
  have moved : c.pose.y ≠ b.pose.y := fun eq => by rw [eq] at step;omega
  unfold Label.land;split
  · refine ⟨?_,Nat.zero_le _,Nat.zero_le _,count,grid_kick grid,Or.inr ⟨grid,bound⟩⟩
    change signed c.low ≤ signed c.pose.y
    rcases counters with ⟨_,eq,_⟩|⟨old,eq,_⟩
    · rw [eq];omega
    · rw [eq];exact old.resolve_right moved
  · rcases counters with ⟨fresh,_⟩|⟨_,le,t,r⟩
    · omega
    · exact ⟨by rw [le];exact low,by rw [t];exact h.turns,by rw [r];exact h.resets,
        count,grid_kick grid,Or.inr ⟨grid,bound⟩⟩

private theorem copy {n : Int} (h : Phase root b n) (row : c.pose.row = b.pose.row)
    (height : c.y = b.y) : Phase root c n := by
  rcases h with raw|⟨grid,le⟩
  · left;rwa [row,height]
  · exact Or.inr ⟨grid.copy row height,by unfold cell;rw [height];exact le⟩

private theorem delay (h : Covers root a b) (t : Scalar) : Covers root a {b with locking:=t} :=
  ⟨h.low,h.turns,h.resets,h.total,h.ordinary,copy h.phase rfl rfl⟩

-- A one-row slam cannot have consumed the exceptional two-row probe.
-- A failed first probe, even in the air, is a plain lateral shift.
theorem slam (start : Reach.Valid w root.body) (v : Reach.Valid w b)
    (h : Covers root a.pressed b) :
    let c := FirstLock.slam w 41 b
    Covers root (a.slide (signed b.pose.y) (signed c.pose.y)) c := by
  have history := slam_course v 41
  dsimp only;rw [FirstLock.slam] at history ⊢
  cases hit : fallStep w b 1 with
  | none => simp only [Label.slide,Int.lt_irrefl,if_false];exact h
  | some u =>
    rw [hit] at history
    let c := FirstLock.slam w 40 u
    obtain ⟨phase,_,_⟩ := whole v hit
    obtain ⟨active,_,drop,_⟩ := BoundaryFlight.full v hit
    have tail : Course u c := (slam_course (Reach.restored active.1 phase.inside.cell.2.1) 40).2
    have step : signed c.pose.y < signed b.pose.y := by have := tail.down.1;omega
    have grid : Grid c := history.2.phase.resolve_left fun e => by
      have same : c.pose = b.pose := e.1
      rw [same] at step;omega
    change Covers root (a.slide (signed b.pose.y) (signed c.pose.y)) c
    rw [Label.slide,if_pos step]
    apply land h history.2 step grid
    have hi : a.phase ≤ lead b := Covers.bound (a:=a.pressed) start h
    have pay := first_cost v hit
    have same : cell c = cell b := history.1
    have down := tail.down.1
    have span := cell_range c
    split <;> omega

def side (w : World) (s : State) (a : Label) (dx : Int) :=
  if blocked w.board (s.body.pose.move dx 0) then a
  else a.slide (signed s.body.pose.y) (signed (shift w s dx).body.pose.y)

private theorem lateral (start : Reach.Valid w root.body) (v : Reach.Valid w s.body)
    (h : Covers root a s.body) (dx : Int) : Covers root (side w s a dx) (shift w s dx).body := by
  unfold side shift;dsimp only;split
  · exact h
  rename_i clear
  let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  have row : b.pose.row = s.body.pose.row := row_side ..
  have same : b.pose.y = s.body.pose.y := by simp [b,Pose.move,Pose.make,restore_coord]
  have valid : Reach.Valid w b :=
    ⟨Bool.eq_false_iff.mpr clear,by rw [Reach.Band,row];exact v.band,
      fun young => by rw [row];exact v.fresh young⟩
  have pressed : Covers root a.pressed b := by
    refine ⟨h.low,h.turns,?_,h.total,h.ordinary,copy h.phase row rfl⟩
    have := h.resets;simp only [Label.pressed,b,Body.moved,cap];omega
  let c := if w.instant s then FirstLock.slam w 41 b else b
  have paid : Covers root (a.slide (signed s.body.pose.y) (signed c.pose.y)) c := by
    dsimp only [c];split
    · rw [←same];exact slam start valid pressed
    · rw [Label.slide,same,if_neg (Int.lt_irrefl _)];exact pressed
  change Covers root (a.slide _ (signed c.resetDelay.pose.y)) c.resetDelay
  unfold Body.resetDelay;split
  · exact delay paid _
  · exact paid

-- The first kick while young replaces the phase with .1; subsequent
-- tests either do so again or translate the same normalized cell.
theorem turned (v : Reach.Valid w b) (h : Covers root a b) {p : Pose} {r : Rotation} {i : Nat}
    (ok : turn w.board b.pose r b.lowerKick = some (p,i)) :
    Covers root (a.turn root i) (b.turn w p i) := by
  let c := b.turn w p i
  have counts : c.low = b.low ∧ c.total = cap 31 (b.total.val+1) ∧
      c.turns = cap 63 (b.turns.val+1) ∧ c.resets = cap 15 (b.resets.val+1) := by
    dsimp only [c,Body.turn,Body.resetDelay];split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have total := h.total
  have monotone : b.total.val ≤ c.total.val := by rw [counts.2.1];simp only [cap];omega
  have next : (a.turn root i).phase ≤ a.phase := by unfold Label.turn;dsimp only;split <;> omega
  have phase : Phase root c (a.turn root i).phase := by
    by_cases reset : i > 1 ∧ b.total.val ≤ 30
    · obtain ⟨grid,eq⟩ := turn_grid v ok (.inr reset)
      right;refine ⟨grid,?_⟩
      dsimp only [c,Label.turn];rw [eq,if_pos reset,if_pos (by omega)];omega
    rcases h.phase with ⟨raw,lo⟩|⟨grid,lo⟩
    · exact Or.inl ⟨shifted v ok reset raw,Int.le_trans next lo⟩
    · obtain ⟨after,eq⟩ := turn_grid v ok (.inl grid)
      right;refine ⟨after,?_⟩
      dsimp only [c];rw [eq,if_neg reset];omega
  refine ⟨by rw [counts.1];exact h.low,?_,?_,Nat.le_trans total monotone,?_,phase⟩
  · rw [counts.2.2.1];have := h.turns;simp only [Label.turn,cap];omega
  · rw [counts.2.2.2];have := h.resets;simp only [Label.turn,Label.pressed,cap];omega
  by_cases young : c.total.val ≤ 30
  · by_cases reset : i > 1 ∧ b.total.val ≤ 30
    · exact grid_kick (turn_grid v ok (.inr reset)).1
    have row := (Reach.tests v.free ok).2.2.1 (by omega)
    have small := row_range b.pose
    have band := v.band
    have y : c.y.units = b.y.units := by
      simp only [c,Body.turn,(after_delay _).2.2,Bool.and_eq_true,decide_eq_true_eq,
        reset,false_and,if_false,row,Int.sub_self]
      exact zero_translation _ (by simp only [Reach.Band,scale,Nat.reducePow] at band;omega)
    have ord := h.ordinary
    change c.lowerKick = false
    simp only [Body.lowerKick,Scalar.isInt,y,show b.total.val ≤ 30 by omega,young] at ord ⊢
    exact ord
  · change c.lowerKick = false
    simp [Body.lowerKick,young]

def fall (w : World) (g : Scalar) (a : Label) (b c : Body) :=
  if c.pose.y = b.pose.y then some a
  else a.fall g (signed b.pose.y) (signed c.pose.y) (grounded w.board c.pose)

structure Ready (w : World) (root : State) : Prop where
  valid : Reach.Valid w root.body
  sdf : w.handling.sdf = 41
  gravity : 0 ≤ root.gravity ∧ root.gravity < 20

-- Test an airborne entrance before clearing any counters. If the
-- first row already contacted support, the blocked tail spent no
-- fraction and the bound is capped by the incoming phase.
theorem waited (ready : Ready w root) (v : Reach.Valid w s.body)
    (h : Covers root a s.body) (up : root.gravity ≤ s.gravity)
    (on' : s.done = false) (live : (gravity w s d).done = false)
    (cut : legalCut s d) (aligned : s.now.val%5 = 0) (sample : Sample w s d) :
    let q := gravity w s d
    root.gravity ≤ q.gravity ∧
    ∃ z, fall w root.gravity a s.body q.body = some z ∧ Covers root z q.body := by
  have pos : 0 ≤ s.gravity.units := Int.le_trans (by decide : 0 ≤ (0:Scalar).units)
    (Int.le_trans ready.gravity.1 up)
  obtain ⟨update,run⟩ := carry_wait v ready.sdf on' cut live aligned (fun f g => (sample f g).1)
  have rise := rising update pos
  have small : root.gravity.units ≤ 400*(scale:Int) :=
    Int.le_trans (Int.le_of_lt ready.gravity.2) (by decide)
  refine ⟨by change root.gravity.units ≤ _;change root.gravity.units ≤ s.gravity.units at up;omega,?_⟩
  rcases run with idle|⟨course,step,grid,travelled⟩
  · rw [idle]
    exact ⟨a,by simp [fall],delay h _⟩
  · let c := (gravity w s d).body
    have changed : c.pose.y ≠ s.body.pose.y := fun e => by
      change signed c.pose.y < _ at step;rw [e] at step;omega
    let rows := signed s.body.pose.y-signed c.pose.y
    let next := max 1 (minimum root.gravity a.turns + a.phase - rows*1000000)
    have low := h.bound ready.valid
    have range := cell_range c
    have safe : (grounded w.board c.pose ∧ (1 < rows ∨ a.phase ≤ cell c)) ∨ next ≤ cell c := by
      rcases travelled with ⟨_,support,many|kept⟩|⟨natural,below,_,cost⟩
      · exact Or.inl ⟨support,.inl many⟩
      · exact Or.inl ⟨support,.inr (Int.le_trans low kept)⟩
      · have enough := lower ready.gravity up h.turns sample natural below
        change Paid s.body c (distance w s d) at cost
        right;dsimp only [next,rows];unfold Paid at cost;omega
    change ∃ z, fall w root.gravity a s.body c = some z ∧ Covers root z c
    rw [fall,if_neg changed,Label.fall]
    dsimp only
    cases floor : grounded w.board c.pose with
    | true =>
      rw [if_pos rfl];refine ⟨_,rfl,land h course step grid ?_⟩
      change (if 1 < rows then 1 else min next a.phase) ≤ cell c
      split <;> omega
    | false =>
      have bound := safe.resolve_left (fun hit => by rw [floor] at hit;cases hit.1)
      have keep : ¬next ≥ 1000000 := by omega
      rw [if_neg (by decide),if_neg keep]
      exact ⟨_,rfl,land h course step grid bound⟩

-- Compute the label from the graph's ordinary turn test. A fresh
-- transported height cannot become integral before the first kick.
def angular (w : World) (root s : State) (a : Label) (r : Rotation) :=
  match turn w.board s.body.pose r with
  | none => a
  | some (_,i) => a.turn root i

private theorem rotated (v : Reach.Valid w s.body) (h : Covers root a s.body) (r : Rotation) :
    (rotate w s r).gravity = s.gravity ∧ Covers root (angular w root s a r) (rotate w s r).body := by
  rw [rotate,h.ordinary,angular]
  cases test : turn w.board s.body.pose r with
  | none => exact ⟨rfl,h⟩
  | some z =>
    obtain ⟨p,i⟩ := z
    exact ⟨rfl,turned v h (r:=r) (by rwa [h.ordinary])⟩

def button (w : World) (root s : State) (a : Label) : Key → Label
  | .left => side w s a (-1)
  | .right => side w s a 1
  | .cw => angular w root s a 1
  | .half => angular w root s a 2
  | .ccw => angular w root s a 3
  | _ => a

private theorem pressed (ready : Ready w root) (v : Reach.Valid w s.body)
    (h : Covers root a s.body) (held : s.held) (on' : s.done = false) (k : Key)
    (live : (press w s k).done = false) :
    (press w s k).gravity = s.gravity ∧ Covers root (button w root s a k) (press w s k).body := by
  have moved (dx : Int) : (shift w s dx).gravity = s.gravity ∧
      Covers root (side w s a dx) (shift w s dx).body :=
    ⟨by simp only [shift];split <;> rfl,lateral ready.valid v h _⟩
  simp only [press,on',Bool.false_eq_true,if_false] at live ⊢
  cases k with
  | cw | half | ccw => exact rotated v h _
  | left | right => exact moved _
  | soft => exact ⟨rfl,h⟩
  | hold => simp only [swap,held,if_true];exact ⟨trivial,h⟩
  | drop =>
    dsimp only at live ⊢;split at live
    · rw [if_pos ‹_›];exact ⟨rfl,h⟩
    · cases live

def advance (w : World) (root s : State) (a : Label) : Action → Option Label
  | .press k => some (button w root s a k)
  | .release _ => some a
  | .wait d => fall w root.gravity a s.body (gravity w s d).body

def follow (w : World) (root s : State) (a : Label) : List Action → Option Label
  | [] => some a
  | k::l => (advance w root s a k).bind (fun z => follow w root ((motion w).step s k) z l)

-- Inputs are ordinary presses and releases, including the expanded
-- DAS/ARR presses. Legal cuts may span any number of beats in-frame.
def Live (w : World) (s : State) : List Action → Prop
  | [] => s.done = false
  | k::l => s.done = false ∧
    (∀ d, k = .wait d → legalCut s d ∧ s.now.val%5 = 0 ∧ Sample w s d) ∧
    Live w ((motion w).step s k) l

private theorem now {l : List Action} (run : Live w s l) : s.done = false := by
  cases l with
  | nil => exact run
  | cons => exact run.1

theorem suffix (ready : Ready w root) (v : Reach.Valid w s.body)
    (held : s.held) (up : root.gravity ≤ s.gravity) (h : Covers root a s.body)
    (l : List Action) (run : Live w s l) :
    ∃ z, follow w root s a l = some z ∧ Covers root z (Agenda.play w s l).body := by
  induction l generalizing a s with
  | nil => exact ⟨a,rfl,h⟩
  | cons k l ih =>
    obtain ⟨on',clock,tail⟩ := run
    let q := (motion w).step s k
    have live := now tail
    have move : root.gravity ≤ q.gravity ∧ ∃ z, advance w root s a k = some z ∧ Covers root z q.body := by
      cases k with
      | wait d =>
        obtain ⟨cut,aligned,sample⟩ := clock d rfl
        exact waited ready v h up on' live cut aligned sample
      | press k =>
        obtain ⟨same,next⟩ := pressed ready v h held on' k live
        exact ⟨by change _ ≤ (press w s k).gravity;rwa [same],_,rfl,next⟩
      | release k =>
        cases k <;> simp only [q,motion,Motion.step,on',Bool.false_eq_true,if_false] <;>
          exact ⟨up,a,rfl,h⟩
    obtain ⟨rise,z,eq,next⟩ := move
    have trace := Reach.step v k
    rw [follow,eq,Option.bind]
    exact ih trace.valid (trace.held held) rise next tail

-- No turn-count relation is required at the restored root. The
-- lifetime cap is checked only if the original y is exactly integral.
theorem carry (ready : Ready w root) (held : root.held)
    (ordinary : root.body.y.isInt → 30 < root.body.total.val)
    (l : List Action) (run : Live w root l) :
    ∃ z, follow w root root (initial root) l = some z ∧
      Covers root z (Agenda.play w root l).body ∧ z.phase ≤ lead (Agenda.play w root l).body := by
  have first := start (root:=root) (by simp [Body.lowerKick];intro whole;exact ordinary whole)
  obtain ⟨z,eq,h⟩ := suffix ready ready.valid held (Int.le_refl _) first l run
  exact ⟨z,eq,h,h.bound ready.valid⟩

end FirstLock.Carry
