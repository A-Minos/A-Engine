import BoundaryFlight

/- Airborne one-row entrances in the reverse tap closure. Geometry is
   supplied separately; the route uses live, no-Hold game transitions.
   A wait is one clock interval, not a sequence of one-beat waits. -/
namespace FirstLock.Aperture
open Scalar Dominance BoundaryFlight.Stride

variable {w : World} {s q root : State} {b c : Body} {loss n t : Nat} {kick : Bool}

def distance (w : World) (s : State) (d : Fin 10) := fallDistance w s (duration s d) false

-- Raw distance error only, before collision, rounding or projection.
def Sample (w : World) (s : State) (d : Fin 10) :=
  s.soft = false → s.gravity < 400 →
    let x := distance w s d
    1 ≤ x ∧ Accurate s (d.val+1) x

-- An integer upper bound on the deficit from two rows per beat.
-- It suffices to check this once on the unboosted opening gravity.
def Base (s : State) (loss : Nat) :=
  (2000000-(loss:Int))*scale ≤ 100000*min s.gravity.units (400*(scale:Int))

def bands (s : State) (n : Nat) := (n:Int)*(40+((s.body.turns.val-30:Nat):Int))

theorem Base.lower {x : Scalar} (base : Base s loss) (fit : Accurate s n x) :
    bands s n*50000-(n:Int)*loss ≤ quantize x.units ∧ Allowance 2 loss n x := by
  let turns := ((s.body.turns.val-30:Nat):Int)
  have high : ((40+turns)*50000-loss)*scale ≤ 50000*rate s := by
    unfold Base at base
    simp only [turns,rate,Int.sub_mul,Int.add_mul,Int.mul_assoc,scale,Nat.reducePow] at base ⊢;omega
  have step := Int.mul_le_mul_of_nonneg_left high (Int.ofNat_nonneg n)
  rw [←Int.mul_assoc,Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm (n:Int) 50000] at step
  have low := fit.1
  have first : bands s n*50000-(n:Int)*loss ≤ quantize x.units := by
    simp only [bands,turns,quantize,scale,Nat.reducePow] at step low ⊢;omega
  have extra := Int.mul_le_mul_of_nonneg_left (show 40 ≤ 40+turns by dsimp only [turns];omega)
    (Int.ofNat_nonneg n)
  refine ⟨first,?_⟩
  rw [Allowance,show stride 2 = 2 by decide,Int.mul_sub]
  dsimp only [turns] at extra;unfold bands at first;omega

-- Releases, soft toggles and failed buttons are free changes of flags.
-- Successful shifts include a possible instant drop at the new column.
inductive Move (w : World) (s : State) : State → Nat → Bool → Prop where
  | flags (q : State) (body : q.body = s.body) (gravity : q.gravity = s.gravity)
      (used : q.held = s.held) : Move w s q 0 false
  | side (dx : Int) (key : dx = -1 ∨ dx = 1) : Move w s (shift w s dx) 0 false
  | twist (r : Rotation) (p : Pose) (i : Nat) (key : r ≠ 0)
      (ok : turn w.board s.body.pose r s.body.lowerKick = some (p,i)) :
      Move w s {s with body:=s.body.turn w p i} 0 (decide (i > 1))
  | fall (d : Fin 10) (on' : s.done = false) (cut : legalCut s d) (aligned : s.now.val%5 = 0)
      (live : (gravity w s d).done = false) (sample : Sample w s d) :
      Move w s (gravity w s d) (d.val+1) false

-- Every live action on the fixed branch supplies one such edge.
-- Hold is a no-op after use. A locking action ends the live prefix.
theorem classify (a : Action) (held : s.held) (on' : s.done = false)
    (live : ((motion w).step s a).done = false)
    (clock : ∀ d, a = .wait d → legalCut s d ∧ s.now.val%5 = 0 ∧ Sample w s d) :
    ∃ k, Move w s ((motion w).step s a) (match a with | .wait d => d.val+1 | _ => 0) k := by
  cases a with
  | wait d =>
    obtain ⟨cut,aligned,sample⟩ := clock d rfl
    exact ⟨false,.fall d on' cut aligned live sample⟩
  | release k =>
    cases k <;> simp only [motion,Motion.step,on',Bool.false_eq_true,if_false] <;>
      exact ⟨false,.flags _ rfl rfl rfl⟩
  | press k =>
    have rotated (r : Rotation) (key : r ≠ 0) : ∃ f, Move w s (rotate w s r) 0 f := by
      unfold rotate;split
      · exact ⟨false,.flags _ rfl rfl rfl⟩
      · exact ⟨_,.twist _ _ _ key ‹_›⟩
    simp only [motion,Motion.step,press,on',Bool.false_eq_true,if_false] at live ⊢
    cases k with
    | left | right => exact ⟨false,.side _ (by decide)⟩
    | cw | half | ccw => exact rotated _ (by decide)
    | soft => exact ⟨false,.flags _ rfl rfl rfl⟩
    | hold => simp only [swap,held,if_true];exact ⟨false,.flags _ rfl rfl rfl⟩
    | drop =>
      dsimp only at live ⊢;split at live
      · rw [if_pos ‹_›];exact ⟨false,.flags _ rfl rfl rfl⟩
      · cases live

abbrev Check := State → State → Nat → Bool → Prop

inductive Route (w : World) (check : Check) (root : State) : State → Nat → Prop where
  | start : Route w check root root 0
  | step {s q : State} {t n : Nat} {k : Bool} (pre : Route w check root s t)
      (valid : Reach.Valid w s.body) (pos : 0 ≤ s.gravity.units)
      (move : Move w s q n k) (edge : check s q n k) : Route w check root q (t+n)

-- On a blocked wait or slam only whole probes succeed. Off-grid raw
-- heights survive only without a probe, or by an integer translation.
def Slide (b c : Body) :=
  cell c = cell b ∧ ((c.pose.row = b.pose.row ∧ c.y = b.y) ∨ Grid c)

inductive Motion (w : World) (loss : Nat) (s q : State) (n : Nat) (k : Bool) : Prop where
  | slide (flat : Slide s.body q.body) (plain : k = false)
      (stopped : n = 0 ∨ q.body.pose.y = s.body.pose.y ∨ grounded w.board q.body.pose)
  | twist (r : Rotation) (p : Pose) (i : Nat)
      (ok : turn w.board s.body.pose r s.body.lowerKick = some (p,i))
      (body : q.body = s.body.turn w p i) (test : k = decide (i > 1)) (now : n = 0)
  | fall (d : Fin 10) (time : n = d.val+1) (plain : k = false)
      (natural : s.soft = false) (low : s.gravity < 400)
      (one : 1 ≤ distance w s d) (fit : Accurate s n (distance w s d))
      (allow : Allowance 2 loss n (distance w s d)) (fly : Measured s.body q.body (distance w s d))
      (normalized : Grid q.body)

-- A kick can move below the old low without resetting anything.
-- Only recordFall can spend the inherited charge. At zero elapsed
-- time such a record comes from a slam and ends on real support.
def Change (w : World) (s q : State) (n : Nat) :=
  (q.body.low = s.body.low ∧ s.body.turns.val ≤ q.body.turns.val) ∨
  (signed q.body.low < signed s.body.low ∧ q.body.low = q.body.pose.y ∧
    (n = 0 → grounded w.board q.body.pose))

private theorem bottom (active : TurnTravel.Active w b) (n : Nat)
    (fits : Timed.clearance w 41 b.pose < n) : grounded w.board (slam w n b).pose := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [slam]
    cases floor : grounded w.board b.pose with
    | true => rw [supported _ _ active.good floor];exact floor
    | false =>
      obtain ⟨c,hit,next,_⟩ := TurnTravel.clear_step active floor 1 (by decide) (by decide)
      have v := Reach.restored active.1 (Window.cell active.good).2.1
      obtain ⟨_,_,rows,space⟩ := BoundaryFlight.full v hit
      rw [hit];exact ih next (by omega)

private theorem on_floor (v : Reach.Valid w b) (low : (slam w 41 b).low ≠ b.low) :
    grounded w.board (slam w 41 b).pose := by
  rw [slam] at low ⊢
  cases hit : fallStep w b 1 with
  | none => rw [hit] at low;exact False.elim (low rfl)
  | some c =>
    obtain ⟨active,_,rows,space⟩ := BoundaryFlight.full v hit
    have size := TurnTravel.room _ v.free
    exact bottom active 40 (by omega)

structure Report (w : World) (loss : Nat) (s q : State) (n : Nat) (k : Bool) : Prop where
  low : signed q.body.low ≤ signed s.body.low
  total : s.body.total.val ≤ q.body.total.val
  speed : signed s.body.low ≤ signed q.body.pose.y → rate s ≤ rate q
  base : min s.gravity.units (400*(scale:Int)) ≤ min q.gravity.units (400*(scale:Int))
  motion : Motion w loss s q n k
  change : Change w s q n
  rotation : q.body.pose.rot = s.body.pose.rot ∨ q.body.total = cap 31 (s.body.total.val+1)

private theorem slide (v : Reach.Valid w s.body) (dx : Int) :
    Report w loss s (shift w s dx) 0 false := by
  rw [shift];dsimp only;split
  · exact ⟨Int.le_refl _,Nat.le_refl _,fun _ => Int.le_refl _,Int.le_refl _,
      .slide ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl (.inl rfl),Or.inl ⟨rfl,Nat.le_refl _⟩,.inl rfl⟩
  rename_i clear
  let a := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  have valid : Reach.Valid w a := by
    refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
      simp only [Reach.Band,a,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
  let c := if w.instant s then slam w 41 a else a
  have run : cell c = cell a ∧ Course a c := by
    dsimp only [c];split
    · exact slam_course valid 41
    · exact ⟨rfl,Course.refl _⟩
  have flat : Slide s.body c := by
    refine ⟨run.1,run.2.phase.imp_left fun h => ⟨?_,h.2⟩⟩
    rw [h.1];exact row_side ..
  have up (old : signed s.body.low ≤ signed c.pose.y) : rate s ≤ rate {s with body:=c} := by
    have boost : s.body.turns.val ≤ c.turns.val := (run.2.down.2 old).2
    unfold rate;dsimp only
    exact Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))
  have total : s.body.total.val ≤ c.total.val := by rw [run.2.total];exact Nat.le_refl _
  have record : Change w s {s with body:=c} 0 := by
    rcases run.2.counters with ⟨fresh,eq,_⟩|⟨_,low,turns,_⟩
    · have lower : signed c.low < signed a.low := by rwa [eq]
      refine Or.inr ⟨lower,eq,fun _ => ?_⟩
      have diff : c.low ≠ a.low := fun same => by rw [same] at lower;omega
      dsimp only [c] at diff ⊢;split at diff <;> rename_i atOnce
      · rw [if_pos atOnce];exact on_floor valid diff
      · exact False.elim (diff rfl)
    · exact Or.inl ⟨low,Nat.le_of_eq (congrArg Fin.val turns.symm)⟩
  change Report w loss s {s with body:=c.resetDelay} 0 false
  unfold Body.resetDelay;split <;>
    refine ⟨run.2.low,total,up,Int.le_refl _,.slide ?_ rfl (.inl rfl),record,.inl run.2.rot⟩ <;>
    exact ⟨flat.1,flat.2.imp_right fun g => g.copy rfl rfl⟩

private theorem moved {x : Scalar} (one : 1 ≤ x) (fly : Measured b c x) :
    signed c.pose.y < signed b.pose.y := by
  obtain ⟨m,rows,lo,_⟩ := fly.flight
  have a := cell_range b
  have z := cell_range c
  change (1:Scalar).units ≤ x.units at one
  simp only [unit_one,quantize,scale,Nat.reducePow] at lo one;omega

private theorem descend_change (down : Course s.body q.body) (time : 0 < n) : Change w s q n := by
  rcases down.counters with ⟨fresh,eq,_⟩|⟨_,low,turns,_⟩
  · exact Or.inr ⟨by rwa [eq],eq,fun h => by omega⟩
  · exact Or.inl ⟨low,Nat.le_of_eq (congrArg Fin.val turns.symm)⟩

theorem report (sdf : w.handling.sdf = 41) (v : Reach.Valid w s.body)
    (pos : 0 ≤ s.gravity.units) (move : Move w s q n kick) (base : Base s loss) :
    Report w loss s q n kick := by
  cases move with
  | flags q eq same _ =>
    refine ⟨by simp [eq],by simp [eq],fun _ => by simp [rate,same,eq],by simp [same],
      .slide ?_ rfl (.inl rfl),Or.inl (by simp [eq]),.inl (by rw [eq])⟩
    rw [eq];exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | side dx _ => exact slide v dx
  | twist r p i _ ok =>
    refine ⟨?_,?_,fun _ => ?_,Int.le_refl _,.twist r p i ok rfl rfl rfl,Or.inl ?_,.inr ?_⟩
    · dsimp only [Body.turn,Body.resetDelay];split <;> exact Int.le_refl _
    · dsimp only [Body.turn,Body.resetDelay,cap];split <;> dsimp only <;> omega
    · unfold rate;dsimp only
      apply Int.add_le_add (Int.le_refl _)
      apply Int.mul_le_mul_of_nonneg_right _ (by decide)
      dsimp only [Body.turn,Body.resetDelay,cap];split <;> dsimp only <;> omega
    · dsimp only [Body.turn,Body.resetDelay,cap];split <;> dsimp only <;> exact ⟨rfl,by omega⟩
    · dsimp only [Body.turn,Body.resetDelay];split <;> rfl
  | fall d on' cut aligned live sample =>
    obtain ⟨course,update,rest|⟨natural,low,fly⟩⟩ :=
      live_wait v sdf on' cut live aligned (fun a b => (sample a b).1)
    · refine ⟨course.low,Nat.le_of_eq (congrArg Fin.val course.total.symm),
        fun old => increasing course.down old update pos,rising update pos,.slide ⟨rest.1,?_⟩ rfl (.inr rest.2),
        descend_change course (Nat.succ_pos _),.inl course.rot⟩
      exact course.phase.imp_left fun h => ⟨by rw [h.1],h.2⟩
    · obtain ⟨one,fit⟩ := sample natural low
      have allow := (base.lower fit).2
      refine ⟨course.low,Nat.le_of_eq (congrArg Fin.val course.total.symm),
        fun old => increasing course.down old update pos,rising update pos,.fall d rfl rfl natural low one fit allow fly ?_,
        descend_change course (Nat.succ_pos _),.inl course.rot⟩
      exact course.phase.resolve_left fun h => by have := moved one fly;rw [h.1] at this;omega

theorem Route.base {check : Check} (path : Route w check root q t)
    (sdf : w.handling.sdf = 41) (initial : Base root loss) : Base q loss := by
  induction path with
  | start => exact initial
  | step _ v pos move _ ih =>
    have up := (report sdf v pos move ih).base
    unfold Base at *;omega

def Mouth (w : World) (s q : State) (n : Nat) :=
  0 < n ∧ signed s.body.pose.y-signed q.body.pose.y = 1 ∧ grounded w.board q.body.pose = false

-- A one-row airborne entrance can never be a tap, a blocked final
-- probe or an instant fall. Its rate is strictly below two per beat.
theorem crossing (h : Motion w loss s q n kick) (mouth : Mouth w s q n) :
    ∃ d, n = d.val+1 ∧ s.soft = false ∧ s.gravity < 400 ∧ Grid q.body ∧
      Measured s.body q.body (distance w s d) ∧ Accurate s n (distance w s d) ∧
      Allowance 2 loss n (distance w s d) := by
  obtain ⟨time,rows,air⟩ := mouth
  cases h with
  | slide _ _ stopped =>
    rcases stopped with idle|same|ground
    · omega
    · rw [same] at rows;omega
    · rw [air] at ground;cases ground
  | twist => omega
  | fall d eq _ natural low _ fit allow fly grid => exact ⟨d,eq,natural,low,grid,fly,fit,allow⟩

-- At a half-cell tie the conservative lower endpoint can be one
-- microcell too low. Test the actual absolute row after the first
-- whole step, as in free_fall_y(row - 1 + .1, minimum_probe).
def Skip (w : World) (b : Body) (x : Scalar) :=
  let y := int (b.pose.row*1000000+100000) / 1000000
  grounded w.board b.pose = false ∧ grounded w.board (b.pose.move 0 (-1)) = false ∧
  0 < x-1 ∧ x-1 < 1 ∧ (b.pose.row+1)*1000000 ≤ ((y+(x-1))*1000000 + frac 1 2).floor

theorem skip {d : Fin 10} (v : Reach.Valid w s.body) (on' : s.done = false)
    (cut : legalCut s d) (g : Grid s.body) (eq : cell s.body = 100000)
    (test : Skip w s.body (distance w s d)) :
    signed s.body.pose.y-signed (gravity w s d).body.pose.y = 2 := by
  let x := distance w s d
  obtain ⟨air,open',pos,small,check⟩ := test
  have act := TurnTravel.regular_active v.free (interior_regular _ g.inside)
  obtain ⟨a,hit,active,_,loc⟩ := TurnTravel.clear_step act air 1 (by decide) (by decide)
  have place := (loc.resolve_left (fun h => h.1 rfl)).1
  let t := Timed.erased s.body a
  have whereAt : t.pose = s.body.pose.move 0 (-1) := by dsimp only [t,Timed.erased];split <;> exact place
  have valid : TurnTravel.Active w t := by dsimp only [t,Timed.erased];split <;> exact active
  have row := (row_below s.body.pose (clear_y _ _ v.free).1).1
  have level : t.pose.row = s.body.pose.row+1 := by rw [whereAt,row]
  have height : t.y = advanceY s.body.y 1 := by
    have h := (Reach.normalized v.band (by decide) (by decide) hit).2.1
    dsimp only [t,Timed.erased];split <;> exact h
  have floor := BoundaryFlight.residual_floor v 100000 (by decide) (by
    obtain ⟨_,_,_,full⟩ := BoundaryFlight.projection v 1 (by decide) (by decide)
    have := full rfl
    change max 1 ((((s.body.y+1)*1000000 + frac 1 2).floor)%1000000) = _ at eq
    have span := (BoundaryFlight.projection v 1 (by decide) (by decide)).1
    change _ = ((s.body.y+1)*1000000 + frac 1 2).floor/1000000+1 at span;omega) (x-1)
  obtain ⟨b,last,endAt,_,land⟩ := TurnTravel.clear_step valid (by rwa [whereAt]) (x-1) pos (Int.le_of_lt small)
  have lower := Int.le_trans check floor
  rw [←height] at lower
  have after : b.pose = t.pose.move 0 (-1) := by
    rcases land with ⟨_,same⟩|⟨go,_⟩
    · have u := Reach.restored valid.1 (Window.cell valid.good).2.1
      have ceil := (BoundaryFlight.projection u (x-1) pos (Int.le_of_lt small)).1
      change _ = ((t.y+(x-1))*1000000+frac 1 2).floor/1000000+1 at ceil
      have real := (Window.cell endAt.good).2.1
      rw [(Reach.normalized u.band pos (Int.le_of_lt small) last).2.1,same] at real
      change (advanceY t.y (x-1)).ceil = t.pose.row at real;omega
    · exact go
  have big : ¬x < 1 := by
    intro lt
    have le := TurnTravel.ordered (Int.sub_nonpos_of_le (Int.le_of_lt lt)) (by decide : 0 < 1)
    exact Int.not_lt.mpr (Int.le_trans le (by decide)) pos
  have nonzero : ¬x ≤ 0 := fun le => big (Int.lt_of_le_of_lt le (by decide))
  have empty : (x-1)-(x-1) ≤ 0 := by
    change (round ((x-1).units-(x-1).units) 1).units ≤ (0:Scalar).units
    rw [Int.sub_self];decide
  have endPose : (gravity w s d).body.pose = b.pose := by
    simp only [gravity,on',cut,air,Bool.and_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    rw [show fallDistance w s (duration s d) false = x from rfl]
    rw [descend,if_neg nonzero]
    dsimp only;rw [if_neg big,hit]
    dsimp only
    have nz : ¬x-1 ≤ 0 := Int.not_le.mpr pos
    rw [descend,if_neg nz];dsimp only;rw [if_pos small]
    rw [show (if (a.pose.y == s.body.pose.y) then a else {a with spin:=Spin.plain}) = t from rfl,last]
    dsimp only;rw [descend,if_pos empty]
    split <;> dsimp only <;> split <;> rfl
  have bottom := (row_below t.pose (clear_y _ _ valid.1).1).1
  rw [endPose,after]
  simp only [Pose.row,Pose.move,Pose.make] at level bottom ⊢
  have kind : t.pose.piece = s.body.pose.piece := by rw [whereAt];rfl
  rw [kind] at level;omega

def RejectKick (w : World) (s : State) (n : Nat) :=
  ∀ d : Fin 10, n = d.val+1 → s.soft = false → s.gravity < 400 →
    1900000 ≤ quantize (distance w s d).units ∨ Skip w s.body (distance w s d)

theorem toll (v : Reach.Valid w s.body) (mv : Move w s q n kick)
    (h : Motion w loss s q n kick) (mouth : Mouth w s q n) :
    Grid q.body ∧ rate s < 20*target 2 ∧
    cell s.body+1000000 ≤ cell q.body+(n:Int)*loss ∧
    (RejectKick w s n → Grid s.body → cell s.body ≠ 100000) := by
  obtain ⟨d,eq,natural,low,grid,fly,fit,allow⟩ := crossing h mouth
  obtain ⟨_,rows,_⟩ := mouth
  have two : stride 2 = 2 := by decide
  have cool : rate s < 20*target 2 := by
    apply Int.lt_of_not_ge;intro hot
    have := fast fly.flight fit hot;rw [two] at this;omega
  obtain ⟨m,span,_,paid⟩ := shortfall fly.flight fit allow cool
  rw [two] at paid
  refine ⟨grid,cool,by omega,?_⟩
  intro test g reset
  rcases test d eq natural low with limit|hit
  · obtain ⟨j,dist,lower,_⟩ := fly.flight
    have top := cell_range q.body
    omega
  · cases mv with
    | fall a on' cut _ _ _ =>
      have same : d = a := by omega
      subst a
      have := skip v on' cut g reset hit;omega
    | _ => omega

-- Entrance to the feeder without an ordinary tap or an idle wait
-- requires a kick. Until immunity, this forces the .1 reset.
theorem feeder (h : Motion w loss s q n kick) (v : Reach.Valid w s.body)
    (young : s.body.total.val ≤ 30)
    (entry : kick ∨ (Grid s.body ∧ cell s.body = 100000 ∧
      (n = 0 ∨ q.body.pose.y = s.body.pose.y))) : Grid q.body ∧ cell q.body = 100000 := by
  cases h with
  | slide flat plain _ =>
    obtain ⟨g,eq,_⟩ := entry.resolve_left (by simp [plain])
    exact ⟨flat.2.elim (fun e => g.copy e.1 e.2) id,flat.1.trans eq⟩
  | twist r p i ok body test _ =>
    rw [body]
    by_cases extra : i > 1
    · simpa [extra,young] using turn_grid v ok (.inr ⟨extra,young⟩)
    · obtain ⟨g,eq,_⟩ := entry.resolve_left (by simp [test,extra])
      simpa [extra,eq] using turn_grid v ok (.inl g)
  | fall d time plain _ _ one _ _ fly _ =>
    have down := moved one fly
    rcases (entry.resolve_left (by simp [plain])).2.2 with zero|same
    · omega
    · rw [same] at down;omega

inductive Zone where
  | outside | feeder | chamber | terminal
  deriving DecidableEq

abbrev Map := Target → Zone

-- Each premise is local to a graph edge. If the root is immune the
-- feeder scan may be omitted. The chamber need not be forward closed.
def Two (w : World) (z : Map) (root : State) : Check := fun s q n k =>
  (z q.target = .terminal → z s.target = .chamber ∧ Mouth w s q n) ∧
  (z q.target = .chamber → signed root.body.low ≤ signed q.body.pose.y ∧
    (z s.target ≠ .chamber → Mouth w s q n ∧
      (root.body.total.val ≤ 30 → z s.target = .feeder ∧ RejectKick w s n))) ∧
  (z q.target = .feeder → z s.target ≠ .chamber →
    k ∨ (z s.target = .feeder ∧ (n = 0 ∨ q.body.pose.y = s.body.pose.y)))

-- With at most half a row of loss per beat, a one-row entrance
-- cannot span two beats. Each of the two gates costs exactly one.
theorem one_beat (h : Motion w loss s q n kick) (mouth : Mouth w s q n)
    (cheap : loss ≤ 500000) : n = 1 := by
  obtain ⟨_,_,_,_,_,fly,_,allow⟩ := crossing h mouth
  obtain ⟨m,span,lower,_⟩ := fly.flight
  have least := Int.mul_le_mul_of_nonneg_left
    (show 1500000 ≤ (stride 2:Int)*1000000-loss by rw [show stride 2 = 2 by decide];omega)
    (Int.ofNat_nonneg n)
  have cost := Int.le_trans least allow
  have a := cell_range s.body
  have b := cell_range q.body
  obtain ⟨_,rows,_⟩ := mouth
  omega

theorem gate (sdf : w.handling.sdf = 41) (v : Reach.Valid w s.body) (pos : 0 ≤ s.gravity.units)
    (move : Move w s q n kick) (base : Base s loss) (cheap : loss ≤ 500000) (mouth : Mouth w s q n) :
    n = 1 ∧ rate s < 20*target 2 ∧ cell s.body + 1000000 ≤ cell q.body + loss := by
  have h := (report sdf v pos move base).motion
  have time := one_beat h mouth cheap
  obtain ⟨_,cool,fee,_⟩ := toll v move h mouth
  exact ⟨time,cool,by simpa [time] using fee⟩

-- A cool flight cannot lose more phase than its completed row pairs
-- pay for. When it crosses fewer than 2*n rows, each missing pair
-- saves at least one row, more than the corresponding beat's loss.
theorem row_pairs {x : Scalar} (fly : Flight s.body q.body x) (fit : Accurate s n x)
    (allow : Allowance 2 loss n x) (cool : rate s < 20*target 2)
    (cheap : loss ≤ 500000) :
    cell s.body ≤ cell q.body + ((gap s.body q.body/2 : Nat):Int)*loss := by
  obtain ⟨m,span,cap,lower⟩ := shortfall fly fit allow cool
  let k := gap s.body q.body/2
  change _ ≤ _ + (k:Int)*loss
  by_cases enough : n ≤ k
  · have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr enough) (Int.ofNat_nonneg loss)
    omega
  have short : m ≤ 2*(k:Int)+1 := by
    by_cases pos : 0 ≤ signed s.body.pose.y-signed q.body.pose.y
    · have := Int.toNat_of_nonneg pos
      dsimp only [k,gap];omega
    · omega
  have save := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr cheap)
    (show 0 ≤ (n:Int)-k by omega)
  rw [Int.sub_mul] at save
  rw [show stride 2 = 2 by decide] at lower
  omega

-- Blocked remainders and instant drops spend no phase at all. An
-- unblocked flight landing exactly on support still pays its pairs.
def pairs (s q : State) (n : Nat) :=
  if n = 0 ∨ cell s.body = cell q.body then 0 else gap s.body q.body/2

-- Strictly below two rows per beat even the largest possible boost
-- at the exit has room for at most 39 total local turns. The lifetime
-- counter is separate; it has already reached immunity.
def limit (loss : Nat) := 30 + (loss-1)/50000

theorem turn_limit (base : Base s loss) (cool : rate s < 20*target 2) :
    s.body.turns.val ≤ limit loss := by
  have charge : ((s.body.turns.val-30:Nat):Int)*50000 < (loss:Int) := by
    simp only [Base,rate,target,show stride 2 = 2 by decide,scale,Nat.reducePow] at base cool
    omega
  unfold limit;omega

-- Project chamber edges to targets. The two weights are rotations
-- spent and pairs charged. Neither elapsed time nor a lock timer
-- appears in the resulting graph.
inductive Arc (w : World) : Target → Target → Nat → Nat → Prop where
  | idle (p : Target) : Arc w p p 0 0
  | side (p : Target) (dx : Int) (key : dx = -1 ∨ dx = 1) :
      Arc w p (Spatial.side w p dx) 0 0
  | slam (p : Target) (dx : Int) (key : dx = -1 ∨ dx = 1)
      (free : blocked w.board (p.pose.move dx 0) = false) :
      Arc w p (Spatial.bottom w (Spatial.side w p dx)) 0 0
  | twist (p : Target) (r : Rotation) (key : r ≠ 0) : Arc w p (Spatial.twist w p r) 1 0
  | fall (p : Target) (rows fee : Nat) (room : rows ≤ Timed.clearance w 41 p.pose)
      (cost : fee ≤ rows/2) : Arc w p (TurnTravel.row p rows) 0 fee

def Opening (w : World) (a : Target) :=
  grounded w.board a.pose = false ∧ grounded w.board (TurnTravel.below a).pose = false

def Inlet (w : World) (z : Map) (a : Target) :=
  z a ≠ .terminal ∧ z a ≠ .chamber ∧ z (TurnTravel.below a) = .chamber ∧ Opening w a

def Outlet (w : World) (z : Map) (a : Target) :=
  z a = .chamber ∧ z (TurnTravel.below a) = .terminal ∧ Opening w a

-- Start at the most recent entry. The middle index is the number
-- of turns still available and the last index sums flight costs.
inductive Trail (w : World) (z : Map) (cap : Nat) : Target → Nat → Nat → Prop where
  | enter {a : Target} {left : Nat} (gate : Inlet w z a) (room : left ≤ cap) :
      Trail w z cap (TurnTravel.below a) left 0
  | step {p q : Target} {left cost turns fee : Nat}
      (pre : Trail w z cap p (left+turns) cost) (edge : Arc w p q turns fee)
      (inside : z q = .chamber) : Trail w z cap q left (cost+fee)

-- The graph's forward best labels use zero for unreachable and one
-- at each inlet. Only outlet labels must fit the final budget.
-- A turn consumes one layer; other edges stay within their layer.
structure Potential (w : World) (z : Map) (cap budget : Nat) (p : Target → Nat → Nat) : Prop where
  entry : ∀ {a left}, Inlet w z a → left ≤ cap → 1 ≤ p (TurnTravel.below a) left
  edge : ∀ {a b left turns fee}, z a = .chamber → z b = .chamber →
    left+turns ≤ cap → Arc w a b turns fee → 0 < p a (left+turns) →
    p a (left+turns) + fee ≤ p b left
  exit : ∀ {a left}, Outlet w z a → left ≤ cap → p a left ≤ budget+1

theorem Potential.bound {z : Map} {cap budget available left cost : Nat} {p : Target → Nat → Nat}
    {b : Target} (h : Potential w z cap budget p) (room : available ≤ cap)
    (path : Trail w z available b left cost) (out : Outlet w z b) : cost ≤ budget := by
  have best : z b = .chamber ∧ left ≤ cap ∧ cost+1 ≤ p b left := by
    clear out
    induction path with
    | enter gate fit =>
      have max := Nat.le_trans fit room
      exact ⟨gate.2.2.1,max,h.entry gate max⟩
    | step _ edge inside ih =>
      have := h.edge ih.1 inside ih.2.1 edge (by omega)
      exact ⟨inside,by omega,by omega⟩
  have := h.exit out best.2.1
  omega

private theorem unchanged (course : Course b c) (old : signed b.low ≤ signed c.pose.y) :
    c.turns = b.turns := by
  rcases course.counters with ⟨fresh,_⟩|⟨_,_,eq,_⟩
  · omega
  · exact eq

-- The entry itself may start on a restored height. Even before
-- normalization a live change of row is vertical and erases Spin.
private def Vertical (a b : Target) :=
  b = a ∨ b = {a with pose:={a.pose with y:=b.pose.y},spin:=.plain}

private theorem vertical_step {x : Scalar} (hit : fallStep w s.body x = some b) :
    Vertical s.target ({s with body:=Timed.erased s.body b} : State).target := by
  have form : ∃ y, b = s.body.recordFall (s.body.pose.project y) y := by
    let y := advanceY s.body.y x
    let probe := if (s.body.y+1).isInt then s.body.y+1-frac 2 1000000 else s.body.y+1
    by_cases stop : blocked w.board (s.body.pose.project y) || blocked w.board (s.body.pose.project probe)
    · have bad : fallMotion w s.body.pose s.body.y x = none := if_pos stop
      rw [fallStep,bad] at hit;cases hit
    · have yes : fallMotion w s.body.pose s.body.y x = some (s.body.pose.project y,y) := if_neg stop
      rw [fallStep,yes] at hit
      exact ⟨y,(Option.some.inj hit).symm⟩
  obtain ⟨y,eq⟩ := form
  rw [eq]
  by_cases same : (s.body.pose.project y).y = s.body.pose.y
  · have pose : s.body.pose.project y = s.body.pose := by simp only [Pose.project] at same ⊢;rw [same]
    left;rw [pose];unfold Body.recordFall;split <;> simp [Timed.erased,State.target]
  · simp only [Pose.project] at same
    right;unfold Body.recordFall;split <;>
      simp only [Timed.erased,State.target,(beq_eq_false_iff_ne ..).mpr same,Bool.false_eq_true,if_false,
        Pose.project]

private theorem vertical (w : World) (s : State) (dt : Scalar) (force : Bool)
    (fuel : Nat) (x : Scalar) (live : (descend w dt force fuel x s).done = false) :
    Vertical s.target (descend w dt force fuel x s).target := by
  induction fuel generalizing s x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [descend] at live ⊢
    by_cases zero : x ≤ 0
    · rw [if_pos zero];exact Or.inl rfl
    rw [if_neg zero] at live ⊢;dsimp only at live ⊢
    let y := if x < 1 then x else (1:Scalar)
    cases hit : fallStep w s.body y with
    | none =>
      rw [hit] at live;dsimp only at live ⊢;split at live
      · cases live
      · rw [if_neg ‹_›];exact Or.inl rfl
    | some b =>
      rw [hit] at live
      let t := {s with body:=Timed.erased s.body b}
      have step : Vertical s.target t.target := vertical_step hit
      have rest := ih t (x-y) live
      change Vertical s.target (descend w dt force n (x-y) t).target
      rcases step with same|moved
      · rwa [←same]
      rcases rest with same|next
      · rw [same];exact Or.inr moved
      · right;rw [next,moved]

-- Unlike fall_ray, identifying a positive vertical displacement needs
-- no regularity margin. The ray length is checked separately.
private theorem vertical_row (a b : Target) (step : Vertical a b)
    (drop : signed a.pose.y-signed b.pose.y = (n:Int)) (pos : 0 < n) :
    b = TurnTravel.row a n := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have move := step.resolve_left (fun eq => by rw [eq] at drop;omega)
    have y : signed (TurnTravel.below a).pose.y = signed a.pose.y-1 := by
      have bounds (z : Coord) : -128 ≤ signed z ∧ signed z ≤ 127 := by
        change -128 ≤ (z.val:Int)-128 ∧ (z.val:Int)-128 ≤ 127;omega
      have := bounds a.pose.y
      have := bounds b.pose.y
      simp only [TurnTravel.below,Pose.move,Pose.make]
      rw [signed_coord _ (by omega) (by omega)];omega
    rw [TurnTravel.row]
    by_cases last : n = 0
    · have same : coord (signed a.pose.y + -1) = b.pose.y := by
        rw [show signed a.pose.y + -1 = signed b.pose.y by omega,restore_coord]
      rw [last,TurnTravel.row]
      simpa only [TurnTravel.below,Pose.move,Pose.make,Int.add_zero,restore_coord,same] using move
    apply ih _ _ (by omega) (by omega)
    right;simpa only [TurnTravel.below,Pose.move,Pose.make,Int.add_zero,restore_coord] using move

theorem fall_location {d : Fin 10} (on' : s.done = false) (cut : legalCut s d)
    (live : (gravity w s d).done = false)
    (drop : signed s.body.pose.y-signed (gravity w s d).body.pose.y = (n:Int)) (pos : 0 < n) :
    (gravity w s d).target = TurnTravel.row s.target n := by
  apply vertical_row s.target (gravity w s d).target _ drop pos
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  simp only [gravity,on',cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false] at live ⊢
  split at live <;> rename_i cond
  · rw [if_pos cond];exact vertical w t _ _ _ _ live
  · rw [if_neg cond];exact vertical w t _ _ _ _ live

private theorem opening (v : Reach.Valid w s.body) (move : Move w s q n kick)
    (mouth : Mouth w s q n) : q.target = TurnTravel.below s.target ∧ Opening w s.target := by
  obtain ⟨time,rows,air⟩ := mouth
  cases move with
  | fall d on' cut _ live _ =>
    have step : (gravity w s d).target = TurnTravel.below s.target :=
      fall_location (n:=1) on' cut live rows (by decide)
    have free : blocked w.board (gravity w s d).target.pose = false := (Reach.step v (.wait d)).valid.free
    exact ⟨step,by unfold Opening;rw [←step];exact ⟨by rwa [step] at free,air⟩⟩
  | _ => omega

-- After the entrance every wait starts on the normalized grid.
-- Project all of its probes to one ray edge, keeping Spin on a stall
-- and erasing it exactly on the first row crossing.
private def Column (w : World) (s q : State) (fuel : Nat) :=
  ∃ rows : Nat, rows ≤ Timed.clearance w fuel s.body.pose ∧
    q.target = TurnTravel.row s.target rows ∧
    signed s.body.pose.y-signed q.body.pose.y = (rows:Int)

private theorem column (v : TurnTravel.Active w s.body) (dt : Scalar) (force : Bool)
    (fuel : Nat) (x : Scalar) (live : (descend w dt force fuel x s).done = false) :
    Column w s (descend w dt force fuel x s) fuel := by
  induction fuel generalizing s x with
  | zero => exact ⟨0,Nat.zero_le _,rfl,Int.sub_self _⟩
  | succ n ih =>
    rw [descend] at live ⊢
    by_cases zero : x ≤ 0
    · rw [if_pos zero];exact ⟨0,Nat.zero_le _,rfl,Int.sub_self _⟩
    rw [if_neg zero] at live ⊢;dsimp only at live ⊢
    cases ground : grounded w.board s.body.pose with
    | true =>
      rw [supported _ _ v.good ground] at live ⊢
      dsimp only at live ⊢;split at live
      · cases live
      · rw [if_neg ‹_›];exact ⟨0,Nat.zero_le _,rfl,Int.sub_self _⟩
    | false =>
      let y := if x < 1 then x else (1:Scalar)
      have size : 0 < y ∧ y ≤ 1 := by
        dsimp only [y];split
        · exact ⟨Int.lt_of_not_ge zero,Int.le_of_lt ‹_›⟩
        · decide
      obtain ⟨b,hit,active,spin,loc⟩ := TurnTravel.clear_step v ground y size.1 size.2
      rw [hit] at live ⊢
      let t := {s with body:=Timed.erased s.body b}
      change Column w s (descend w dt force n (x-y) t) (n+1)
      rcases loc with ⟨part,same⟩|⟨down,diff⟩
      · have short : x < 1 := by dsimp only [y] at part;split at part <;> first | assumption | contradiction
        have empty : x-y ≤ 0 := by
          dsimp only [y];rw [if_pos short]
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        have stop : descend w dt force n (x-y) t = t := by
          cases n with
          | zero => rfl
          | succ => rw [descend,if_pos empty]
        rw [stop]
        refine ⟨0,Nat.zero_le _,?_,?_⟩ <;>
          simp [t,Timed.erased,State.target,TurnTravel.row,same,spin]
      · have next : TurnTravel.Active w t.body := by
          dsimp only [t,Timed.erased];split <;> exact active
        obtain ⟨k,room,arrive,span⟩ := ih next (x-y) live
        have nextRow : t.target = TurnTravel.below s.target := by
          rw [down] at diff
          simp only [t,Timed.erased,State.target,TurnTravel.below,down,
            (beq_eq_false_iff_ne ..).mpr diff,Bool.false_eq_true,if_false]
        have place : t.body.pose = s.body.pose.move 0 (-1) := congrArg Target.pose nextRow
        have step := (row_below s.body.pose (clear_y _ _ v.1).1).1
        rw [place] at room span
        refine ⟨k+1,?_,by rw [arrive,nextRow];rfl,?_⟩
        · rw [Timed.clearance,if_neg (Bool.eq_false_iff.mp ground)];omega
        · simp only [Pose.row,Pose.move,Pose.make] at span step;omega

-- The vertical closure is indexed by rows actually crossed, not by
-- the number of clock beats or successful probes.
theorem fall_ray {d : Fin 10} (active : TurnTravel.Active w s.body)
    (on' : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false) :
    let q := gravity w s d
    ∃ n : Nat, n ≤ Timed.clearance w 41 s.body.pose ∧ q.target = TurnTravel.row s.target n ∧
      signed s.body.pose.y-signed q.body.pose.y = (n:Int) := by
  change Column w s (gravity w s d) 41
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  simp only [gravity,on',cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false] at live ⊢
  split at live <;> rename_i cond
  · rw [if_pos cond];exact column (s:=t) active _ _ _ _ live
  · rw [if_neg cond];exact column (s:=t) active _ _ _ _ live

private theorem fall_arc {d : Fin 10} (v : Reach.Valid w s.body) (g : Grid s.body)
    (on' : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false) :
    Arc w s.target (gravity w s d).target 0 (pairs s (gravity w s d) (d.val+1)) := by
  have active := TurnTravel.regular_active v.free (interior_regular _ g.inside)
  obtain ⟨rows,fits,pose,span⟩ := fall_ray active on' cut live
  rw [pose]
  refine Arc.fall s.target rows _ fits ?_
  simp only [pairs,gap,span,Int.toNat_ofNat,Nat.succ_ne_zero,false_or]
  split <;> omega

private theorem project (sdf : w.handling.sdf = 41) (v : Reach.Valid w s.body)
    (move : Move w s q n kick) (old : signed s.body.low ≤ signed q.body.pose.y)
    (immune : 30 < s.body.total.val) (g : Grid s.body) (room : q.body.turns.val < 63) :
    ∃ i, Arc w s.target q.target i (pairs s q n) ∧ q.body.turns.val = s.body.turns.val+i := by
  cases move with
  | flags q eq _ held =>
    have same : q.target = s.target := by simp only [State.target,eq,held]
    exact ⟨0,by rw [same];exact .idle _,by rw [eq,Nat.add_zero]⟩
  | side dx key =>
    simp only [shift] at old ⊢
    split
    · exact ⟨0,.idle _,rfl⟩
    rename_i clear
    let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    have valid : Reach.Valid w b := by
      refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
        simp only [Reach.Band,b,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
    let c := if w.instant s then slam w 41 b else b
    have course : Course b c := by
      dsimp only [c];split
      · exact (slam_course valid _).2
      · exact Course.refl _
    rw [if_neg clear] at old
    have same := unchanged course (by
      change signed b.low ≤ signed c.resetDelay.pose.y at old;rwa [(after_delay _).1] at old)
    refine ⟨0,?_,?_⟩
    · change Arc w s.target ({s with body:=c.resetDelay} : State).target 0 0
      dsimp only [c];split
      · have grid : Grid b := g.copy (row_side ..) rfl
        have active := TurnTravel.regular_active valid.free (interior_regular _ grid.inside)
        obtain ⟨pose,spin⟩ := Agenda.ray w b active 41
        have edge := Arc.slam (w:=w) s.target dx key valid.free
        simp only [State.target,Spatial.side,Spatial.bottom,if_neg clear,(after_delay _).1,
          (after_delay _).2.1] at edge ⊢
        change Arc w _ ⟨(slam w 41 b).pose,(slam w 41 b).spin,s.held⟩ 0 0
        rw [pose,spin];exact edge
      · simpa only [State.target,Spatial.side,if_neg clear,(after_delay _).1,(after_delay _).2.1]
          using Arc.side (w:=w) s.target dx key
    · change c.resetDelay.turns.val = _
      unfold Body.resetDelay;split <;> exact congrArg Fin.val same
  | twist r p i key ok =>
    rw [show s.body.lowerKick = false by simp [Body.lowerKick,immune]] at ok
    refine ⟨1,?_,?_⟩
    · simpa only [pairs,or_true,true_or,if_true,State.target,Spatial.twist,ok,Body.turn,
        (after_delay _).1,(after_delay _).2.1] using Arc.twist (w:=w) s.target r key
    have e : (s.body.turn w p i).turns = cap 63 (s.body.turns.val+1) := by
      dsimp only [Body.turn,Body.resetDelay];split <;> rfl
    simp only [e,cap] at room ⊢;omega
  | fall d on' cut aligned live sample =>
    have course := (live_wait v sdf on' cut live aligned (fun a b => (sample a b).1)).1
    exact ⟨0,fall_arc v g on' cut live,congrArg Fin.val (unchanged course old)⟩

private def Paid (w : World) (z : Map) (loss t : Nat) (s : State) :=
  rate s < 20*target 2 →
    1000000 ≤ cell s.body + (t:Int)*loss ∧
    (loss ≤ 500000 → ∃ k, Trail w z (limit loss) s.target (limit loss-s.body.turns.val) k ∧
      1000000 ≤ cell s.body + ((k:Int)+1)*loss)

-- No record between the entrances: rate can only increase. If the
-- final rate is still cool, charge *every* intervening flight at most
-- its shortfall, including across frame updates and blocked remainders.
private theorem retain {z : Map} (sdf : w.handling.sdf = 41)
    (v : Reach.Valid w s.body) (move : Move w s q n kick)
    (h : Report w loss s q n kick) (base : Base q loss) (inside : z q.target = .chamber)
    (old : signed s.body.low ≤ signed q.body.pose.y)
    (immune : 30 < s.body.total.val) (g : Grid s.body) (paid : Paid w z loss t s) :
    Grid q.body ∧ Paid w z loss (t+n) q := by
  have motion : Grid q.body ∧ (cell q.body = cell s.body ∨
      ∃ x, n ≠ 0 ∧ Flight s.body q.body x ∧ Accurate s n x ∧ Allowance 2 loss n x) := by
    cases h.motion with
    | slide flat _ _ => exact ⟨flat.2.elim (fun e => g.copy e.1 e.2) id,.inl flat.1⟩
    | twist r p i ok body _ _ =>
      have phase := turn_grid v ok (.inl g)
      rw [←body,if_neg (by omega)] at phase
      exact ⟨phase.1,.inl phase.2⟩
    | fall _ time _ _ _ _ fit allow fly grid => exact ⟨grid,.inr ⟨_,by omega,fly.flight,fit,allow⟩⟩
  refine ⟨motion.1,fun cool => ?_⟩
  have before := Int.lt_of_le_of_lt (h.speed old) cool
  obtain ⟨credit,trail⟩ := paid before
  constructor
  · rw [Int.ofNat_add,Int.add_mul]
    rcases motion.2 with same|⟨_,_,fly,fit,allow⟩
    · have := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg loss);omega
    obtain ⟨m,_,cap,lower⟩ := shortfall fly fit allow before
    omega
  intro cheap
  obtain ⟨k,pre,saved⟩ := trail cheap
  have room := turn_limit base cool
  obtain ⟨i,edge,spent⟩ := project sdf v move old immune g
    (by unfold limit at room;omega)
  have turn : limit loss-s.body.turns.val = limit loss-q.body.turns.val+i := by omega
  rw [turn] at pre
  refine ⟨k+pairs s q n,.step pre edge inside,?_⟩
  rw [Int.ofNat_add,Int.add_right_comm,Int.add_mul]
  by_cases same : cell q.body = cell s.body
  · rw [pairs,if_pos (.inr same.symm),same];omega
  obtain ⟨_,time,fly,fit,allow⟩ := motion.2.resolve_left same
  have slow := row_pairs fly fit allow before cheap
  rw [pairs,if_neg (by exact fun e => same (e.resolve_left time).symm)]
  omega

-- A terminal hit would have to exceed both the elapsed-time budget
-- and, for small loss, the budget of some chamber walk ending at
-- that last entrance. No cap on the total route length is needed.
private def Required (w : World) (z : Map) (loss t : Nat) :=
  1000000 < (t:Int)*loss ∧
  (loss ≤ 500000 → ∃ a left k, Trail w z (limit loss) a left k ∧ Outlet w z a ∧
    1000000 < ((k:Int)+2)*loss)

private structure Status (w : World) (z : Map) (root : State) (loss t : Nat) (q : State) : Prop where
  low : signed q.body.low ≤ signed root.body.low
  total : root.body.total.val ≤ q.body.total.val
  feeder : z q.target = .feeder → q.body.total.val ≤ 30 → Grid q.body ∧ cell q.body = 100000
  chamber : z q.target = .chamber → 30 < q.body.total.val ∧ Grid q.body ∧ Paid w z loss t q
  outside : z q.target ≠ .terminal

-- Re-entry starts a fresh account: use the last visit to the
-- chamber, not an assumption that the very first visit persists.
private theorem status {z : Map} (sdf : w.handling.sdf = 41) (start : z root.target = .outside)
    (base : Base root loss) (path : Route w (Two w z root) root q t) :
    Status w z root loss t q ∨ Required w z loss t := by
  induction path with
  | start => exact .inl ⟨Int.le_refl _,Nat.le_refl _,by simp [start],by simp [start],by simp [start]⟩
  | @step s q t n k pre v pos move edge ih =>
    rcases ih with prev|hit
    case inr =>
      have := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg loss)
      exact .inr ⟨by rw [Int.ofNat_add,Int.add_mul];have := hit.1;omega,hit.2⟩
    have current := pre.base sdf base
    have step := report sdf v pos move current
    have low := step.low
    have total := step.total
    by_cases finish : z q.target = .terminal
    · obtain ⟨inside,mouth⟩ := edge.1 finish
      obtain ⟨_,cool,fee,_⟩ := toll v move step.motion mouth
      obtain ⟨paid,trail⟩ := (prev.chamber inside).2.2 cool
      have top := cell_range q.body
      refine .inr ⟨by rw [Int.ofNat_add,Int.add_mul];omega,fun cheap => ?_⟩
      obtain ⟨k,path,credit⟩ := trail cheap
      obtain ⟨below,air⟩ := opening v move mouth
      rw [one_beat step.motion mouth cheap] at fee
      exact ⟨_,_,k,path,⟨inside,by rwa [←below],air⟩,by rw [Int.add_mul] at credit ⊢;omega⟩
    refine .inl ⟨Int.le_trans low prev.low,Nat.le_trans prev.total total,?_,?_,finish⟩
    · intro zone young
      have was : s.body.total.val ≤ 30 := by omega
      apply feeder step.motion v was
      have out : z s.target ≠ .chamber := fun a => Nat.not_lt.mpr was (prev.chamber a).1
      exact (edge.2.2 zone out).imp_right fun e => ⟨(prev.feeder e.1 was).1,(prev.feeder e.1 was).2,e.2⟩
    · intro zone
      obtain ⟨high,enter⟩ := edge.2.1 zone
      by_cases inside : z s.target = .chamber
      · obtain ⟨immune,g,paid⟩ := prev.chamber inside
        have after : Base q loss := by have up := step.base;unfold Base at *;omega
        exact ⟨by omega,retain sdf v move step after zone (Int.le_trans prev.low high) immune g paid⟩
      obtain ⟨mouth,source⟩ := enter inside
      obtain ⟨g,_,fee,reset⟩ := toll v move step.motion mouth
      have immune : 30 < s.body.total.val := by
        apply Nat.lt_of_not_ge;intro young
        obtain ⟨pre,skip⟩ := source (Nat.le_trans prev.total young)
        exact reset skip (prev.feeder pre young).1 (prev.feeder pre young).2
      refine ⟨by omega,g,fun _ => ?_⟩
      have a := cell_range s.body
      constructor
      · rw [Int.ofNat_add,Int.add_mul]
        have := Int.mul_nonneg (Int.ofNat_nonneg t) (Int.ofNat_nonneg loss);omega
      intro cheap
      rw [one_beat step.motion mouth cheap] at fee
      obtain ⟨below,air⟩ := opening v move mouth
      have inlet : Inlet w z s.target := ⟨prev.outside,inside,by rwa [←below],air⟩
      exact ⟨0,by rw [below];exact .enter inlet (Nat.sub_le ..),by simp;omega⟩

theorem double_gap {z : Map} (sdf : w.handling.sdf = 41) (start : z root.target = .outside)
    (base : Base root loss) (path : Route w (Two w z root) root q t) (budget : (t:Int)*loss ≤ 1000000) :
    z q.target ≠ .terminal :=
  (status sdf start base path).elim Status.outside fun hit => False.elim (Int.not_lt.mpr budget hit.1)

theorem double_pairs {z : Map} {budget : Nat} (sdf : w.handling.sdf = 41)
    (start : z root.target = .outside) (base : Base root loss)
    (bound : ∀ {a left k}, Trail w z (limit loss) a left k → Outlet w z a → k ≤ budget)
    (small : ((budget:Int)+2)*loss ≤ 1000000) (path : Route w (Two w z root) root q t) :
    z q.target ≠ .terminal := by
  intro hit
  have cheap : loss ≤ 500000 := by
    have := Int.mul_nonneg (Int.ofNat_nonneg budget) (Int.ofNat_nonneg loss)
    rw [Int.add_mul] at small;omega
  have required := (status sdf start base path).resolve_left fun outside => outside.outside hit
  obtain ⟨_,_,k,trail,out,need⟩ := required.2 cheap
  have := Int.mul_le_mul_of_nonneg_right (show (k:Int)+2 ≤ (budget:Int)+2 by have := bound trail out;omega)
    (Int.ofNat_nonneg loss)
  omega

-- Rust grants one extra turn at exact .05 multiples and compares
-- the one-based best score strictly against floor(ROW/loss).
theorem certified {z : Map} {p : Target → Nat → Nat}
    (sdf : w.handling.sdf = 41) (start : z root.target = .outside) (base : Base root loss)
    (pos : 0 < loss) (cheap : loss ≤ 500000)
    (table : Potential w z (30+loss/50000) (1000000/loss-2) p)
    (path : Route w (Two w z root) root q t) : z q.target ≠ .terminal := by
  have cap : limit loss ≤ 30+loss/50000 := by unfold limit;omega
  refine double_pairs sdf start base (fun trail out => table.bound cap trail out) ?_ path
  have enough : 2 ≤ 1000000/loss := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have bound := Int.ofNat_le.mpr (Nat.div_mul_le_self 1000000 loss)
  rw [Int.ofNat_mul] at bound
  rw [show ((1000000/loss-2:Nat):Int)+2 = (↑(1000000/loss):Int) by omega]
  exact bound

-- An exact multiple represents the *top* of its band. In particular
-- .1 after a new kick has a full band of credit, not zero credit.
def residue (i : Int) := (i-1)%50000+1

-- At zero drift a grid-aligned boost can wrap to cell one. In that
-- regime the base speed alone rules out every later one-row entrance,
-- even after a new record clears the boost. Use a one-microcell split.
def Hot (s : State) := 1999999*(scale:Int) ≤ 100000*min s.gravity.units (400*(scale:Int))

private theorem over {x : Scalar} (fit : Accurate s n x) (hot : Hot s) (time : 0 < n)
    (fly : Measured s.body q.body x) : 1 < signed s.body.pose.y-signed q.body.pose.y := by
  have extra := Int.mul_nonneg (Int.ofNat_nonneg (s.body.turns.val-30)) (show 0 ≤ (scale:Int) by decide)
  have high : 1999999*(scale:Int) ≤ 50000*rate s := by unfold Hot at hot;unfold rate;omega
  have move := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (n:Int) by omega) (show 0 ≤ rate s by omega)
  obtain ⟨m,rows,lower,_⟩ := fly.flight
  have start := cell_range s.body
  have stop := cell_range q.body
  have := fit.1
  simp only [quantize,scale,Nat.reducePow] at high lower this;omega

-- Outside that regime every unblocked flight drifts *strictly*
-- backwards from the integral number of bands, including a long wait.
private theorem ceiling {x : Scalar} (fit : Accurate s n x) (cool : ¬Hot s) (time : 0 < n) :
    -quantize (-x.units) < bands s n*50000 := by
  have high : 50000*rate s + (scale:Int) ≤ 50000*((40+((s.body.turns.val-30:Nat):Int))*scale) := by
    unfold Hot at cool;rw [rate,Int.add_mul];omega
  have step := Int.mul_le_mul_of_nonneg_left high (Int.ofNat_nonneg n)
  rw [Int.mul_add,Int.mul_left_comm,Int.mul_left_comm (n:Int) 50000,←Int.mul_assoc
    (n:Int) (40+_)] at step
  have := fit.2
  simp only [bands,quantize,scale,Nat.reducePow] at step this ⊢;omega

-- If the residue is out of reach, the unnudged carry cannot land
-- on a row boundary. This rules out the nudge *before* taking mod.
theorem drift {x : Scalar} {z : Int} (fly : Measured s.body q.body x)
    (fit : Accurate s n x) (cool : ¬Hot s) (time : 0 < n)
    (lower : bands s n*50000-(n:Int)*loss ≤ quantize x.units)
    (room : 0 ≤ z) (outside : (n:Int)*loss+z < residue (cell s.body)) :
    1 < signed s.body.pose.y-signed q.body.pose.y ∧ z < residue (cell q.body) := by
  have upper := ceiling fit cool time
  have speed : 40 ≤ bands s n := by
    have h := Int.mul_le_mul_of_nonneg_left
      (show 40 ≤ 40+((s.body.turns.val-30:Nat):Int) by omega) (Int.ofNat_nonneg n)
    unfold bands;omega
  obtain ⟨k,m,lo,hi,rows,rem⟩ := fly
  dsimp only at rem
  have a := cell_range s.body
  let u := (cell s.body-1)/50000 + bands s n - m*20
  have unnudged : u*50000+z < cell s.body+k-m*1000000 ∧
      cell s.body+k-m*1000000 < (u+1)*50000 := by
    unfold residue at outside;dsimp only [u];omega
  have whole : cell q.body = cell s.body+k-m*1000000 := by omega
  rw [whole];unfold residue;dsimp only [u] at *;omega

-- Before the first successful probe, even a regular imported height
-- can be off-grid. Keep all binary64 translations, not just its
-- opening rounded cell: the absolute row can flip a half-cell tie.
inductive Raw (y : Scalar) (r : Int) : Scalar → Int → Prop where
  | start : Raw y r y r
  | add {x : Scalar} {a : Int} (h : Raw y r x a) (j : Int)
      (row : -2 ≤ a+j ∧ a+j ≤ 41) : Raw y r (x+int j) (a+j)

def trial (b : Body) (pad : Scalar) :=
  max 1 (((b.y-int (b.pose.row-1))*1000000)+pad).floor

-- Sole raw-height numerical check. Independent of speed, duration,
-- taps and board: enclose a whole probe at every translated row.
def Bracket (b : Body) :=
  ∀ x r, Raw b.y b.pose.row x r →
    let k := max 1 (((x+1)*1000000 + frac 1 2).floor % 1000000)
    k = trial b (frac 4999 10000) ∨ k = trial b (frac 5001 10000)

-- Same coarsest translated upper endpoint as TurnRows. In particular
-- a raw turn cannot turn the padded trial 1000000 into cell one.
private def rim (r : Int) := r*scale - (margin.units.toNat - 2^1020 : Nat)

private theorem clipped (r : Int) (valid : -2 ≤ r ∧ r ≤ 42) :
    (round (rim r) 1).units ≤ rim r ∧
    (round (rim r) 1*1000000 + frac 1 2).floor < r*1000000 := by
  have test : ∀ i : Fin 5, ∀ j : Fin 9, let k := (i.val:Int)*9+j.val-2
      (round (rim k) 1).units ≤ rim k ∧
      (round (rim k) 1*1000000 + frac 1 2).floor < k*1000000 := by decide
  have := Int.toNat_of_nonneg (show 0 ≤ r+2 by omega)
  let a : Fin 5 := ⟨(r+2).toNat/9,by omega⟩
  let b : Fin 9 := ⟨(r+2).toNat%9,by omega⟩
  simpa only [show (a.val:Int)*9+b.val-2 = r by dsimp only [a,b];omega] using test a b

-- Bracket the unrounded fractional part once on the 2^-36 lattice.
-- Translation does not widen the interval, even for arbitrarily many
-- kicks. The two trial pads cover that interval and the final products.
private def Band (k r : Int) (y : Scalar) :=
  ((r-1)*68719476736+k)*Micro.fine ≤ y.units ∧
  y.units ≤ ((r-1)*68719476736+k+1)*Micro.fine

private theorem extend {k r : Int} {y : Scalar} (h : Band k r y)
    (small : 0 ≤ k ∧ k ≤ 68719476736) (j : Int) (bounds : -2 ≤ r+j ∧ r+j ≤ 42) :
    Band k (r+j) (round (y.units+j*scale) 1) := by
  unfold Band at *
  apply round_lattice 1038 (by decide) _ _ _ _ (by decide) <;>
    simp only [scale,Micro.fine,Nat.reducePow] at * <;> omega

theorem scaled (x p : Scalar) (sx : x.units.natAbs ≤ 64*scale) (sp : p.units.natAbs ≤ scale) :
    1000000*x.units+p.units-2*quantum ≤ (x*1000000+p).units ∧
    (x*1000000+p).units ≤ 1000000*x.units+p.units+2*quantum := by
  have prod := precision (x.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at sx ⊢;omega)
  change _ ≤ (x*1000000).units*_ ∧ (x*1000000).units*_ ≤ _ at prod
  rw [million] at prod
  have sum := precision ((x*1000000).units+p.units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at *;omega)
  change _ ≤ (x*1000000+p).units*_ ∧ (x*1000000+p).units*_ ≤ _ at sum
  simp only [scale,quantum,Nat.reducePow] at *;omega

private theorem bracketed {k r : Int} {x y : Scalar} (small : 0 ≤ k ∧ k ≤ 68719476736)
    (row : -2 ≤ r ∧ r ≤ 41) (a : Band k 1 y) (b : Band k (r+1) x) :
    let m := (x*1000000+frac 1 2).floor-r*1000000
    let lo := (y*1000000+frac 4999 10000).floor
    let hi := (y*1000000+frac 5001 10000).floor
    0 ≤ lo ∧ lo ≤ m ∧ m ≤ hi ∧ hi ≤ lo+1 := by
  have sx : x.units.natAbs ≤ 64*scale := by simp only [Band,Micro.fine,scale,Nat.reducePow] at b ⊢;omega
  have sy : y.units.natAbs ≤ 64*scale := by simp only [Band,Micro.fine,scale,Nat.reducePow] at a ⊢;omega
  have lo := scaled y (frac 4999 10000) sy (by decide)
  have hi := scaled y (frac 5001 10000) sy (by decide)
  have actual := scaled x (frac 1 2) sx (by decide)
  clear sx sy
  have pads : (frac 4999 10000).units + 100*quantum ≤ (frac 1 2).units ∧
      (frac 1 2).units + 100*quantum ≤ (frac 5001 10000).units ∧
      (frac 5001 10000).units ≤ 600000*(quantum:Int) ∧
      400000*(quantum:Int) ≤ (frac 4999 10000).units := by decide
  let u := (x*1000000+frac 1 2).units
  let l := (y*1000000+frac 4999 10000).units
  let h := (y*1000000+frac 5001 10000).units
  change 0 ≤ l/(scale:Int) ∧ l/(scale:Int) ≤ u/(scale:Int)-r*1000000 ∧
    u/(scale:Int)-r*1000000 ≤ h/(scale:Int) ∧ h/(scale:Int) ≤ l/(scale:Int)+1
  simp only [u,l,h,Band,Micro.fine,scale,quantum,Nat.reducePow] at a b lo hi actual pads ⊢
  omega

private theorem unwrapped {x : Scalar} {r : Int} (v : Reach.Valid w b)
    (path : Raw b.y b.pose.row x r) :
    let f := (b.y-int (b.pose.row-1))*1000000
    let m := ((x+1)*1000000+frac 1 2).floor-r*1000000
    let lo := (f+frac 4999 10000).floor
    let hi := (f+frac 5001 10000).floor
    0 ≤ lo ∧ lo ≤ m ∧ m ≤ hi ∧ hi ≤ lo+1 := by
  let k := (b.y.units-(b.pose.row-1)*scale)/(Micro.fine:Int)
  have row : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41 := by
    have := clear_y _ _ v.free;simp only [Pose.row,Kind.origin];split <;> omega
  have small : 0 ≤ k ∧ k ≤ 68719476736 := by
    have bounds := v.band
    simp only [Reach.Band,k,scale,Micro.fine,Nat.reducePow] at bounds ⊢;omega
  have start : Band k b.pose.row b.y := by
    simp only [Band,k,scale,Micro.fine,Nat.reducePow];omega
  have phase : Band k 1 (b.y-int (b.pose.row-1)) := by
    change Band _ _ (round (b.y.units-(int _).units) 1)
    rw [integral _ (by omega) (by omega),Int.sub_eq_add_neg,←Int.neg_mul]
    have h := extend start small (-(b.pose.row-1)) (by omega)
    rwa [show b.pose.row + -(b.pose.row-1) = 1 by omega] at h
  have live : (-2 ≤ r ∧ r ≤ 41) ∧ Band k r x := by
    induction path with
    | start => exact ⟨row,start⟩
    | @add y a _ j bounds ih =>
      change _ ∧ Band _ _ (round (y.units+(int j).units) 1)
      rw [integral _ (by omega) (by omega)]
      exact ⟨bounds,extend ih.2 small j (by omega)⟩
  apply bracketed small live.1 phase
  have h := extend live.2 small 1 (by omega)
  change Band _ _ (round (x.units+(1:Scalar).units) 1)
  rwa [unit_one,←Int.one_mul (scale:Int)]

-- The lower trial remains valid even when the upper endpoint is
-- an exact integer. Its extra row will be debited on the first fall.
theorem trial_le (v : Reach.Valid w b) (path : Raw b.y b.pose.row c.y c.pose.row) :
    trial b (frac 4999 10000) ≤ lead c := by
  have h := (unwrapped v path).2.1
  unfold trial lead
  change _ ≤ ((c.y+1)*1000000+frac 1 2).floor-c.pose.row*1000000 at h
  change max 1 _ ≤ max 1 (((c.y+1)*1000000+frac 1 2).floor-c.pose.row*1000000)
  omega

theorem trial_gap (v : Reach.Valid w b) :
    trial b (frac 4999 10000) ≤ trial b (frac 5001 10000) ∧
    trial b (frac 5001 10000) ≤ trial b (frac 4999 10000)+1 := by
  have h := unwrapped v .start
  dsimp only [trial] at h ⊢;omega

-- On a raw shift the first whole probe can be evaluated in another
-- column. The upper trial covers every translation, even when the raw
-- height could have taken a double probe in an unrelated column.
theorem cell_le_trial (v : Reach.Valid w b) (path : Raw b.y b.pose.row c.y c.pose.row) :
    cell c ≤ trial b (frac 5001 10000) := by
  have h := unwrapped v path
  change max 1 ((((c.y+1)*1000000+frac 1 2).floor)%1000000) ≤ _
  dsimp only [trial] at h ⊢;omega

theorem bracket (reg : Regular b) (free : blocked w.board b.pose = false) : Bracket b := by
  have valid := TurnTravel.regular_active free reg
  have v := Reach.restored free (Window.cell valid.good).2.1
  intro x r path
  have live : (-2 ≤ r ∧ r ≤ 41) ∧ x.units ≤ rim r := by
    induction path with
    | start =>
      have := clear_y _ _ free
      exact ⟨by simp only [Pose.row,Kind.origin];split <;> omega,valid.2.2⟩
    | @add y a _ j bounds ih =>
      change _ ∧ (round (y.units+(int j).units) 1).units ≤ _
      rw [integral _ (by omega) (by omega)]
      refine ⟨bounds,Int.le_trans (TurnTravel.ordered ?_ (by decide)) (clipped _ (by omega)).1⟩
      simp only [rim,Int.add_mul] at ih ⊢;omega
  have cap : ((x+1)*1000000+frac 1 2).floor < (r+1)*1000000 := by
    apply Int.lt_of_le_of_lt _ (clipped _ (by omega)).2
    apply TurnTravel.quantize_le
    apply TurnTravel.ordered _ (by decide)
    simp only [unit_one,rim,Int.add_mul,Int.one_mul] at live ⊢;omega
  have bounds := unwrapped v path
  dsimp only [trial] at bounds ⊢;omega

def One (w : World) (terminal : Target → Prop) : Check := fun s q n _ =>
  terminal q.target → Mouth w s q n

private def Credit (root : Body) (left : Int) (s : State) :=
  Hot s ∨ Raw root.y root.pose.row s.body.y s.body.pose.row ∨
    Grid s.body ∧ left < residue (cell s.body)

theorem shifted {r : Rotation} {p : Pose} {i : Nat}
    (v : Reach.Valid w b) (ok : turn w.board b.pose r b.lowerKick = some (p,i))
    (same : ¬(i > 1 ∧ b.total.val ≤ 30))
    {y : Scalar} {a : Int} (raw : Raw y a b.y b.pose.row) :
    Raw y a (b.turn w p i).y (b.turn w p i).pose.row := by
  obtain ⟨free,kind,_⟩ := Reach.tests v.free ok
  let j := signed b.pose.y-signed p.y
  have row : b.pose.row+j = p.row := by simp only [Pose.row,j,kind];omega
  have bound : -2 ≤ p.row ∧ p.row ≤ 41 := by
    have := clear_y _ _ free;simp only [Pose.row,Kind.origin];split <;> omega
  have h := raw.add j (by rwa [row])
  rw [row] at h
  simp only [Body.turn,(after_delay _).1,(after_delay _).2.2,Bool.and_eq_true,decide_eq_true_eq,
    same,false_and,if_false]
  exact h

-- Use a fixed deadline, including routes finishing earlier. A fresh
-- kick refills the .05 band. A record may clear any accumulated boost;
-- only the monotonicity of unboosted gravity is used here.
theorem narrow {terminal : Target → Prop} {budget : Int}
    (sdf : w.handling.sdf = 41) (outside : ¬terminal root.target)
    (reg : Regular root.body) (free : blocked w.board root.body.pose = false)
    (base : Base root loss) (small : budget < 50000) (path : Route w (One w terminal) root q t)
    (limit : (t:Int)*loss ≤ budget) (arrived : terminal q.target) :
    residue (trial root.body (frac 4999 10000)) ≤ budget ∨
    residue (trial root.body (frac 5001 10000)) ≤ budget := by
  have rounding := bracket reg free
  apply Classical.byContradiction;intro miss
  suffices ¬terminal q.target ∧ Credit root.body (budget-(t:Int)*loss) q from this.1 arrived
  clear arrived
  induction path with
  | start => exact ⟨outside,.inr (.inl .start)⟩
  | @step s q t n k pre v pos move edge ih =>
    rw [Int.ofNat_add,Int.add_mul] at limit ⊢
    have before := Int.mul_nonneg (Int.ofNat_nonneg t) (Int.ofNat_nonneg loss)
    have cost := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg loss)
    have prev := (ih (by omega)).2
    have current := pre.base sdf base
    have step := report sdf v pos move current
    by_cases hot : Hot s
    · refine ⟨fun finish => ?_,.inl ?_⟩
      · have mouth := edge finish
        obtain ⟨_,_,_,_,_,fly,fit,_⟩ := crossing step.motion mouth
        have := over fit hot mouth.1 fly
        have := mouth.2.1;omega
      · have up := step.base;unfold Hot at *;omega
    have prior := prev.resolve_left hot
    have room : budget-(t:Int)*loss < residue (cell s.body) := by
      rcases prior with raw|g
      · have eq : cell s.body = trial root.body (frac 4999 10000) ∨
            cell s.body = trial root.body (frac 5001 10000) := rounding _ _ raw
        rcases eq with e|e <;> rw [e] <;> omega
      · exact g.2
    cases step.motion with
    | slide flat _ stop =>
      refine ⟨fun finish => ?_,.inr ?_⟩
      · obtain ⟨_,rows,air⟩ := edge finish
        rcases stop with idle|same|ground
        · have := (edge finish).1;omega
        · rw [same] at rows;omega
        · rw [air] at ground;cases ground
      rcases flat.2 with ⟨row,y⟩|grid
      · rcases prior with raw|g
        · left;rwa [row,y]
        · exact .inr ⟨g.1.copy row y,by rw [flat.1];omega⟩
      · exact .inr ⟨grid,by rw [flat.1];omega⟩
    | twist r p i ok body _ now =>
      refine ⟨fun finish => by have := (edge finish).1;omega,.inr ?_⟩
      rw [body]
      by_cases fresh : i > 1 ∧ s.body.total.val ≤ 30
      · obtain ⟨grid,eq⟩ := turn_grid v ok (.inr fresh)
        exact .inr ⟨grid,by rw [eq,if_pos fresh,show residue 100000 = 50000 by decide];omega⟩
      rcases prior with raw|g
      · exact .inl (shifted v ok fresh raw)
      · obtain ⟨grid,eq⟩ := turn_grid v ok (.inl g.1)
        exact .inr ⟨grid,by rw [eq,if_neg fresh];omega⟩
    | fall _ time _ _ _ _ fit _ fly grid =>
      obtain ⟨far,retained⟩ := drift (z:=budget-((t:Int)*loss+(n:Int)*loss)) fly fit hot
        (by omega) (current.lower fit).1 (by omega) (by omega)
      exact ⟨fun finish => by have := (edge finish).2.1;omega,.inr (.inr ⟨grid,retained⟩)⟩

end FirstLock.Aperture
