import CreditGrid

/- A lane is zero when absent and otherwise twice the spare reset count
   plus one. This dominance is for the relaxed entrance graph: the timer
   can still reject a candidate on replay. -/
namespace FirstLock.CreditGrid
open Scalar Dominance
open BoundaryFlight.Stride (cell Grid Course slam_course turn_grid)
open OrbitEntry (offset rows)

abbrev Lanes := Nat → Nat

def credit (b : Body) := 2*(15-b.resets.val)+1
def tap (a : Nat) := if 3 ≤ a then a-2 else a
def overrun (a : Nat) := if 3 ≤ a then a else 0
def merge (a b : Lanes) : Lanes := fun i => max (a i) (b i)

def best (f : Lanes) : Nat → Nat
  | 0 => 0
  | n+1 => max (best f n) (f n)

def afterKick (f : Lanes) : Lanes := fun i => if i = 2 then best f 20 else 0

theorem best_ge (f : Lanes) {i n : Nat} (lt : i < n) : f i ≤ best f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    by_cases eq : i = n
    · rw [eq];exact Nat.le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

theorem best_source (f : Lanes) {n : Nat} (pos : 0 < best f n) :
    ∃ i, i < n ∧ f i = best f n := by
  induction n with
  | zero => rw [best] at pos;omega
  | succ n ih =>
    rw [best] at pos ⊢
    by_cases more : best f n ≤ f n
    · exact ⟨n,by omega,by omega⟩
    · obtain ⟨i,lt,eq⟩ := ih (by omega)
      exact ⟨i,by omega,by omega⟩

-- Merging at fixed time, pose and charge neither borrows a reset
-- from another band nor loses a source for a backward trace.
theorem merge_sources (a b : Lanes) (i need : Nat) :
    need ≤ merge a b i ↔ need ≤ a i ∨ need ≤ b i := by unfold merge;omega

variable {w : World} {r b c : Body} {s q : State} {f : Lanes} {base drift t n : Nat}

theorem tap_budget {a : Nat} (bound : credit b ≤ a) : credit b.moved ≤ tap a := by
  simp only [credit,Body.moved,cap,tap] at bound ⊢
  -- The test at three keeps a capped source alive.
  split <;> omega

theorem overrun_budget {a : Nat} (bound : credit b ≤ a) (spare : b.resets.val < 15) :
    credit b ≤ overrun a ∧ overrun (overrun a) = overrun a := by
  have large : 3 ≤ a := by unfold credit at bound;omega
  simp [overrun,large,bound]

-- A fresh kick uses the pre-turn total, not the post-turn total.
abbrev fresh (r b : Body) := r.total.val + (b.turns.val-r.turns.val) ≤ 30

structure Charge (r b : Body) : Prop where
  lo : r.turns.val ≤ b.turns.val
  total : b.total.val = min 31 (r.total.val+(b.turns.val-r.turns.val))

theorem Charge.fresh (h : Charge r b) : CreditGrid.fresh r b ↔ b.total.val ≤ 30 := by
  have := h.total;unfold CreditGrid.fresh;omega

private theorem Charge.kept (h : Charge r b) (turns : c.turns = b.turns) (total : c.total = b.total) :
    Charge r c := by
  constructor
  · rw [turns];exact h.lo
  · rw [turns,total];exact h.total

private theorem Charge.turn (h : Charge r b) (room : b.turns.val < 63) (p : Pose) (i : Nat) :
    Charge r (b.turn w p i) := by
  obtain ⟨lo,eq⟩ := h
  dsimp only [Body.turn,Body.resetDelay];split <;> constructor <;> simp only [cap] <;> omega

-- Repeating the support-overrun edge pays no additional resets. This
-- represents a soft first beat followed by waits on support.
def stalled : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => stalled n (overrun a)

theorem stalled_eq (n a : Nat) : stalled (n+1) a = overrun a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [stalled,ih];unfold overrun;split <;> simp_all

-- Inverse of the ordinary shift. Check the room before subtracting;
-- a true overrun instead uses the unchanged lane at the ray bottom.
def waitOffer (w : World) (b c : Body) (speed n : Nat) (f : Lanes) : Lanes := fun i =>
  let advance := n*speed
  let height := (rows b c).toNat*20+i
  let earlier := height-advance
  let ordinary := if advance ≤ min height (gap w b*20) ∧ earlier < 20 then f earlier else 0
  let soft := if gap w c = 0 then stalled n (f i) else 0
  max ordinary soft

theorem Segment.wait_budget {x : Scalar} {v budget : Nat}
    (seg : Segment w b c x ((n+1)*v) budget) (bound : credit b ≤ f (band b)) :
    credit c ≤ waitOffer w b c v (n+1) f (band c) := by
  have eq : credit c = credit b := by rw [credit,credit,seg.kept.2.1]
  rw [eq];dsimp only [waitOffer]
  rcases seg.move with move|⟨_,floor,same,spare⟩
  · apply Nat.le_trans _ (Nat.le_max_left ..)
    have lo := band_lt b
    have fits := move.fits
    have cost := move.travel
    rw [if_pos (by omega),show (rows b c).toNat*20+band c-(n+1)*v = band b by omega]
    exact bound
  · apply Nat.le_trans _ (Nat.le_max_right ..)
    have phase : band c = band b := by unfold band;rw [same]
    rw [if_pos floor,phase,stalled_eq];exact (overrun_budget bound spare).1

-- The tape already identifies the target pose and cut. Project just
-- the credit operands of that edge; no empty lane is a witness.
def turnOffer (w : World) (r b : Body) (rot : Rotation) (f : Lanes) :=
  match turn w.board b.pose rot b.lowerKick with
  | none => f
  | some (_,i) => if i > 1 ∧ fresh r b then afterKick (tap ∘ f) else tap ∘ f

def sideOffer (w : World) (b : Body) (dx : Int) (f : Lanes) :=
  if blocked w.board (b.pose.move dx 0) then f else tap ∘ f

def offer (w : World) (r : Body) (base : Nat) (s : State) (a : Action) (f : Lanes) : Lanes :=
  match a with
  | .press .left => sideOffer w s.body (-1) f
  | .press .right => sideOffer w s.body 1 f
  | .press .cw => turnOffer w r s.body 1 f
  | .press .half => turnOffer w r s.body 2 f
  | .press .ccw => turnOffer w r s.body 3 f
  | .wait d => waitOffer w s.body (gravity w s d).body (speed base s.body) (d.val+1) f
  | _ => f

structure Visible (r b : Body) (drift t : Nat) (f : Lanes) : Prop where
  grid : Grid b
  charge : Charge r b
  residue : offset (cell b) ≤ offset (cell r)+↑(t*drift)
  bound : credit b ≤ f (band b)

private theorem Visible.side (src : Visible r s.body drift t f) (v : Reach.Valid w s.body)
    (dx : Int) (old : (shift w s dx).body.low = s.body.low) :
    Visible r (shift w s dx).body drift t (sideOffer w s.body dx f) := by
  unfold shift at old ⊢;unfold sideOffer;dsimp only at old ⊢;split at old <;> rename_i test
  · rw [if_pos test,if_pos test];exact src
  rw [if_neg test,if_neg test]
  let a := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  have valid : Reach.Valid w a := by
    refine ⟨Bool.eq_false_iff.mpr test,?_,?_⟩ <;>
      simp only [Reach.Band,a,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
  let z := if w.instant s then slam w 41 a else a
  have go : cell z = cell a ∧ Course a z := by
    dsimp only [z];split
    · exact slam_course valid 41
    · exact ⟨rfl,Course.refl _⟩
  have grid : Grid a := src.grid.copy (row_side ..) rfl
  have endGrid := go.2.grid grid
  change z.resetDelay.low = a.low at old
  have same : z.low = a.low := by unfold Body.resetDelay at old;split at old <;> exact old
  have counters : z.turns = a.turns ∧ z.resets = a.resets := by
    rcases go.2.counters with ⟨low,eq,_⟩|⟨_,_,kept⟩
    · rw [←eq,same] at low;omega
    · exact kept
  have cost : credit z ≤ tap (f (band z)) := by
    have pay := tap_budget src.bound
    change credit z ≤ tap (f (band z))
    unfold band;rw [go.1];unfold credit;rw [counters.2];exact pay
  have step : Charge r z := src.charge.kept counters.1 go.2.total
  have track : offset (cell z) ≤ offset (cell r)+↑(t*drift) := by rw [go.1];exact src.residue
  change Visible r z.resetDelay drift t (tap ∘ f)
  unfold Body.resetDelay;split <;> exact ⟨endGrid.copy rfl rfl,⟨step.lo,step.total⟩,track,cost⟩

private theorem Visible.rotate (src : Visible r s.body drift t f) (v : Reach.Valid w s.body)
    (rot : Rotation) (room : s.body.turns.val < 63) :
    Visible r (FirstLock.rotate w s rot).body drift t (turnOffer w r s.body rot f) := by
  unfold FirstLock.rotate turnOffer
  cases ok : turn w.board s.body.pose rot s.body.lowerKick with
  | none => exact src
  | some pair =>
    obtain ⟨p,i⟩ := pair
    obtain ⟨grid,cellEq⟩ := turn_grid v ok (.inl src.grid)
    have price : credit (s.body.turn w p i) = credit s.body.moved := by
      dsimp only [Body.turn,Body.resetDelay];split <;> rfl
    have pay := tap_budget src.bound
    refine ⟨grid,src.charge.turn room _ _,?_,?_⟩
    · dsimp only;rw [cellEq];split
      · have nonneg := Int.ofNat_nonneg (t*drift)
        unfold offset;omega
      · exact src.residue
    · dsimp only;rw [price]
      simp only [src.charge.fresh,band,cellEq];split
      · rw [afterKick,if_pos (by decide)]
        exact Nat.le_trans pay (best_ge (tap ∘ f) (band_lt s.body))
      · exact pay

def beats : Action → Nat
  | .wait d => d.val+1
  | _ => 0

-- Physical premises only. In particular there is no premise about
-- which table entries were reached or which prefix won a merge.
structure Legal (w : World) (base drift : Nat) (s : State) (a : Action) : Prop where
  on' : s.done = false
  live : ((motion w).step s a).done = false
  old : ((motion w).step s a).body.low = s.body.low
  branch : a = .press .hold → s.held
  room : s.body.turns.val < 63
  wait : ∀ d, a = .wait d → legalCut s d ∧ s.now.val%5 = 0 ∧
    Speed s.gravity base drift ∧ (s.soft → w.handling.sdf = 41 ∧ gap w s.body ≤ 38)

variable {a : Action}

theorem Visible.step (src : Visible r s.body drift t f) (v : Reach.Valid w s.body)
    (legal : Legal w base drift s a)
    (fits : offset (cell r)+↑((t+beats a)*drift) < 50000) :
    Visible r ((motion w).step s a).body drift (t+beats a) (offer w r base s a f) := by
  obtain ⟨on',live,old,branch,room,wait⟩ := legal
  cases a with
  | wait d =>
    obtain ⟨cut,aligned,speed,soft⟩ := wait d rfl
    simp only [beats] at fits
    rw [Nat.add_mul,Int.ofNat_add] at fits
    have track := src.residue
    have single := OrbitEntry.aligned (TurnTravel.regular_active v.free (interior_regular _ src.grid.inside))
    have seg := segment v single on' cut aligned live old (.inl src.grid) speed (by omega) soft
    refine ⟨seg.grid src.grid,src.charge.kept seg.kept.1 seg.kept.2.2,?_,seg.wait_budget src.bound⟩
    have next := seg.residue
    change offset (cell (gravity w s d).body) ≤ offset (cell r)+↑((t+(d.val+1))*drift)
    rw [Nat.add_mul,Int.ofNat_add];omega
  | release k =>
    cases k <;> simp only [motion,Motion.step,on',Bool.false_eq_true,if_false] <;> exact src
  | press k =>
    simp only [motion,Motion.step,press,on',Bool.false_eq_true,if_false] at live old ⊢
    cases k with
    | left => exact src.side v (-1) old
    | right => exact src.side v 1 old
    | cw => exact src.rotate v 1 room
    | half => exact src.rotate v 2 room
    | ccw => exact src.rotate v 3 room
    | soft => exact src
    | hold => simp only [swap,branch rfl,if_true];exact src
    | drop =>
      dsimp only at live ⊢;split at live
      · rw [if_pos ‹_›];exact src
      · cases live

def Checked (w : World) (base drift : Nat) : State → List Action → Prop
  | _,[] => True
  | s,a::tail => Legal w base drift s a ∧ Checked w base drift ((motion w).step s a) tail

def elapsed : List Action → Nat
  | [] => 0
  | a::tail => beats a + elapsed tail

abbrev Table := Nat → Target → Nat → Lanes

-- Replay the relaxed credit transfers along any actual input tape.
-- Any additional offers may be present at the same time, pose and
-- charge. This does not require replaying their timers or histories.
def follow (w : World) (r : Body) (base : Nat) (extra : Table) :
    State → Nat → Lanes → List Action → Lanes
  | _,_,f,[] => f
  | s,t,f,a::tail =>
    let q := (motion w).step s a
    let u := t+beats a
    let dst := merge (offer w r base s a f) (extra u q.target q.body.turns.val)
    follow w r base extra q u dst tail

private theorem suffix (extra : Table) (keys : List Action) (v : Reach.Valid w s.body)
    (src : Visible r s.body drift t f) (checked : Checked w base drift s keys)
    (limit : offset (cell r)+↑((t+elapsed keys)*drift) < 50000) :
    Visible r (keys.foldl (motion w).step s).body drift (t+elapsed keys)
      (follow w r base extra s t f keys) := by
  induction keys generalizing s t f with
  | nil => exact src
  | cons a tail ih =>
    obtain ⟨legal,next⟩ := checked
    rw [elapsed,←Nat.add_assoc] at limit
    have fit : offset (cell r)+↑((t+beats a)*drift) < 50000 :=
      Int.lt_of_le_of_lt (Int.add_le_add_left (Int.ofNat_le.mpr
        (Nat.mul_le_mul_right drift (Nat.le_add_right ..))) _) limit
    have edge := src.step v legal fit
    rw [elapsed,←Nat.add_assoc,follow,List.foldl_cons]
    apply ih (Reach.step v a).valid _ next limit
    exact ⟨edge.grid,edge.charge,edge.residue,(merge_sources ..).mpr (.inl edge.bound)⟩

def seed (b : Body) : Lanes := fun i => if i = band b then credit b else 0

theorem path (extra : Table) (keys : List Action) (v : Reach.Valid w s.body) (grid : Grid s.body)
    (checked : Checked w base drift s keys)
    (limit : offset (cell s.body)+↑(elapsed keys*drift) < 50000) :
    Visible s.body (keys.foldl (motion w).step s).body drift (elapsed keys)
      (follow w s.body base extra s 0 (seed s.body) keys) := by
  have src : Visible s.body s.body drift 0 (seed s.body) :=
    ⟨grid,⟨Nat.le_refl _,by omega⟩,by simp,by simp [seed]⟩
  simpa only [Nat.zero_add] using suffix extra keys v src checked (by rwa [Nat.zero_add])

-- A wall kick on test three, a shift, then a four-beat overrun.
-- The input count reaches 31 on that very kick; the last remaining
-- reset is a permission to survive contact, not a fee for contact.
def wall : State :=
  ⟨⟨Pose.make .i (-2) 6 1,frac 3093 100,coord 4,.plain,12,30,30,0⟩,
    0,frac 17 2,false,true,0,false,false⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem kick_and_overrun (extra : Table) :
    let keys := [Action.press .ccw,.press .right,.wait 3]
    let last := keys.foldl (motion well).step wall
    turn well.board wall.body.pose 3 wall.body.lowerKick = some (Pose.make .i 0 6,3) ∧
    last.done = false ∧ gap well last.body = 0 ∧ last.body.turns.val = 31 ∧
    last.body.resets.val = 14 ∧ cell last.body = 100000 ∧
    Visible wall.body last.body 1 4 (follow well wall.body 17 extra wall 0 (seed wall.body) keys) := by
  have grid : Grid wall.body := by unfold Grid;decide
  have valid : Reach.Valid well wall.body := Reach.restored (by decide) (by decide)
  have checked : Checked well 17 1 wall [.press .ccw,.press .right,.wait 3] := by
    simp only [Checked]
    refine ⟨⟨by decide,by decide,by decide,by simp,by decide,by simp⟩,
      ⟨by decide,by decide,by decide,by simp,by decide,by simp⟩,
      ⟨by decide,by decide,by decide,by simp,by decide,?_⟩,trivial⟩
    intro d eq;cases eq
    exact ⟨by decide,by decide,⟨by decide,by decide,by decide,by decide⟩,by decide⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    path extra _ valid grid checked (by decide)⟩

end FirstLock.CreditGrid
