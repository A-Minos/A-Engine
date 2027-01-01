import CoastOpening
import OrbitFrame

/- The coast search is a relaxation. A path in it need not be an
   executable input tape. Each retained label only has to cover the
   true cell and charge; omitted labels are priced through a cheaper
   one at the same pose and time. -/
namespace FirstLock.CoastWave
open Scalar CoastLine Agenda
open OrbitEntry (rows)
open BoundaryFlight.Stride (cell cell_range)
open TurnTravel (row)

variable {w : World} {root : State} {t n i j charge last : Nat} {z q : Target}
  {b c : Body} {a l : Label} {wanted : Spatial.Signature → Prop}

def rate (root : State) (t : Nat) := OrbitSchedule.rateAt root (here root+t)

def band (root : State) : Nat → CoastLine.Band
  | 0 => opening root.body
  | t+1 => (band root t).next (rate root t)

-- The usual 20-beat prefix can see at most two additions to its
-- binary64 gravity, even when the first beat ends on a frame boundary.
theorem two_rises (initial : root.gravity < frac 7 2) (age : t < 20) :
    rate root t < frac 3501 1000 := by
  let g := frac 7 2
  have one : (root.gravity+increment).units ≤ (g+increment).units :=
    TurnTravel.ordered (Int.add_le_add_right (Int.le_of_lt initial) _) (by decide)
  have two : (root.gravity+increment+increment).units ≤ (g+increment+increment).units :=
    TurnTravel.ordered (Int.add_le_add_right one _) (by decide)
  unfold rate OrbitSchedule.rateAt
  let n := (here root+t)/10-max (here root/10) 7200
  have choices : n = 0 ∨ n = 1 ∨ n = 2 := by dsimp only [n];omega
  dsimp only [n] at choices
  rcases choices with eq|eq|eq <;> rw [eq]
  · exact Int.lt_trans initial (by decide)
  · exact Int.lt_of_le_of_lt one (by dsimp only [g];decide)
  · exact Int.lt_of_le_of_lt two (by dsimp only [g];decide)

-- This bound alone suffices if the third row is scanned whenever
-- indicated. Guard describes the special case of a two-row prefix.
theorem twenty_peak (initial : root.gravity < frac 7 2) (length : last ≤ 20) :
    ∀ t, t < last → rate root t < 4 :=
  fun t lt => Int.lt_trans (two_rises (t:=t) initial (by omega)) (by decide)

def Guard (root : State) (last : Nat) :=
  ∀ t, t < last → rate root t < 4 ∧ (band root t).allows (rate root t)

theorem Guard.narrow (old : ∀ t, t < last → rate root t < frac 7 2) : Guard root last :=
  fun t lt => ⟨Int.lt_trans (old t lt) (by decide),Or.inl (old t lt)⟩

theorem Guard.twenty (initial : root.gravity < frac 7 2) (length : last ≤ 20)
    (accepted : ∀ t, t < last → (band root t).allows (rate root t)) : Guard root last :=
  fun t lt => ⟨twenty_peak initial length t lt,accepted t lt⟩

-- Slot nine, 3.4999G: the second rise is visible after eleven beats.
-- Increasing the initial phase by one microcell makes the guard tight.
def seam (i : Nat) : State :=
  let b := {OrbitEntry.opening.body with y:=frac (17500000+i) 1000000,turns:=63,total:=31}
  {OrbitEntry.opening with now:=360045,gravity:=frac 34999 10000,body:=b}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rise_sample :
    rate (seam 34) 10 < frac 7 2 ∧ frac 7 2 < rate (seam 34) 11 ∧
    (band (seam 34) 11).residue + (band (seam 34) 11).spread + upper (rate (seam 34) 11) + 1650000 = 2049999 ∧
    (band (seam 35) 11).residue + (band (seam 35) 11).spread + upper (rate (seam 35) 11) + 1650000 = 2050000 ∧
    Guard (seam 34) 12 ∧ ¬Guard (seam 35) 12 := by
  refine ⟨by decide,by decide,by decide,by decide,Guard.twenty (by decide) (by decide) ?_,?_⟩
  · intro i early
    by_cases last : i = 11
    · subst i;right;decide
    · left
      have before : ∀ j : Fin 11, rate (seam 34) j.val < frac 7 2 := by decide
      exact before ⟨i,by omega⟩
  · intro accepted
    have closed : ¬(band (seam 35) 11).allows (rate (seam 35) 11) := by unfold CoastLine.Band.allows;decide
    exact closed (accepted 11 (by decide)).2

-- The branch is necessary: launch one cell short of an integer just
-- before a frame boundary. Beat one pays two rows and beat two three.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem third_sample :
    let w : World := ⟨[1048576,0,0,0,0,0,0,0,0,0],none,false,⟨2,10,0,41,true,true,false⟩⟩
    let s := {seam 499999 with gravity:=frac 3499999 1000000}
    let a := gravity w s 0
    let b := gravity w a 0
    s.gravity < frac 7 2 ∧ frac 7 2 ≤ a.gravity ∧
      (band s 0).limit (rate s 0) = 2 ∧ (band s 1).limit (rate s 1) = 3 ∧
      a.done = false ∧ b.done = false ∧ cell a.body = 999999 ∧
      rows s.body a.body = 2 ∧ rows a.body b.body = 3 := by
  dsimp only;decide

-- At most one cell for the raw endpoints, and three more per beat:
-- the two padded integer conversions and the possible nudge. Thus
-- even at the end of the twenty-beat scan the spread is at most 61.
theorem band_width (valid : Reach.Valid w root.body) (speed : ∀ i, i < t → Speed (rate root i)) :
    let r := band root t
    0 ≤ r.residue ∧ r.residue < 50000 ∧ 0 ≤ r.spread ∧ r.spread ≤ 1+3*(t:Int) := by
  induction t with
  | zero =>
    have initial := Aperture.trial_gap valid
    dsimp only [band,opening,OrbitEntry.upper,OrbitEntry.lower];omega
  | succ i ih =>
    have prior := ih (fun j early => speed j (by omega))
    have prices := CoastLine.prices (speed i (by omega))
    rw [band];dsimp only [CoastLine.Band.next] at prior ⊢;omega

def bottom (w : World) (z : Target) := row z (Timed.clearance w 41 z.pose)

def hard (w : World) (z : Target) := {bottom w z with spin:=z.spin}

def side (z : Target) (dx : Int) := {z with pose:=z.pose.move dx 0,spin:=Spin.plain}

-- Same-tick moves in the input graph. The branch is held, with both
-- kinds of shift enabled and lifetime immunity already established.
inductive Tap (w : World) (z : Target) : Target → Prop where
  | shift (dx : Int) (key : dx = -1 ∨ dx = 1) (free : blocked w.board (z.pose.move dx 0) = false) :
      Tap w z (side z dx)
  | slam (dx : Int) (key : dx = -1 ∨ dx = 1) (free : blocked w.board (z.pose.move dx 0) = false) :
      Tap w z (hard w (side z dx))
  | turn (r : Rotation) (p : Pose) (i : Nat) (key : r ≠ 0)
      (ok : FirstLock.turn w.board z.pose r = some (p,i)) :
      Tap w z ⟨p,verdict w.board p i,z.held⟩

-- The forward graph still includes dead ends. Only the reverse
-- closure of hard-drop goals needs the high-water check. With instant
-- SDF enabled, finite productive costs propagate through every incoming
-- tap and the immediate predecessor on each ray, regardless of charge.
structure Layout (w : World) (root : State) (wanted : Spatial.Signature → Prop) where
  vertex : Target → Prop
  gate : Target → Prop
  productive : Target → Prop
  source : vertex root.target ∧ ¬gate root.target
  room : ∀ z, vertex z → Timed.clearance w 41 z.pose ≤ 38
  high : ∀ z, vertex z → productive z → signed root.body.low ≤ signed z.pose.y
  ray : ∀ z n, vertex z → n ≤ Timed.clearance w 41 z.pose → vertex (row z n)
  tap : ∀ z q, vertex z → Tap w z q → vertex q ∧ (gate q → gate z) ∧ (productive q → productive z)
  above : ∀ z, vertex z → 0 < Timed.clearance w 41 z.pose → productive (TurnTravel.below z) → productive z
  drop : ∀ z, vertex z → wanted (hard w z).key → gate z ∧ productive z
  support : ∀ z, vertex z → 0 < Timed.clearance w 41 z.pose → wanted (bottom w z).key → gate z

variable {layout : Layout w root wanted}

-- Building the zero-wait gate by closing hard-drop seeds under taps
-- discharges the extra gate inclusion used by CoastEntry.no_hit.
inductive ToDrop (w : World) (wanted : Spatial.Signature → Prop) : Target → Prop where
  | drop {z} (paid : wanted (hard w z).key) : ToDrop w wanted z
  | before {z q} (move : Tap w z q) (tail : ToDrop w wanted q) : ToDrop w wanted z

theorem Layout.to_drop (vertex : layout.vertex z) (path : ToDrop w wanted z) :
    layout.gate z ∧ layout.productive z := by
  induction path with
  | drop paid => exact layout.drop _ vertex paid
  | before move _ ih =>
    obtain ⟨next,gate,back⟩ := layout.tap _ _ vertex move
    have paid := ih next
    exact ⟨gate paid.1,back paid.2⟩

-- A path reaching the lower endpoint pays through every intermediate
-- vertex in the reverse closure. The forward tape does not need to
-- have stopped at any of them.
theorem Layout.prefix (vertex : layout.vertex z) (space : n ≤ Timed.clearance w 41 z.pose)
    (end' : layout.productive (row z n)) (start : i ≤ n) : layout.productive (row z i) := by
  induction start with
  | refl => exact end'
  | @step k _ ih =>
    have valid := layout.ray z k vertex (by omega)
    have air : 0 < Timed.clearance w 41 (row z k).pose :=
      OrbitFrame.remainder z k 0 41 (Nat.le_refl _) (by omega)
    have front : layout.productive (row z k) := by
      apply layout.above _ valid air
      change layout.productive (row (row z k) 1)
      rw [OrbitFrame.row_add];exact end'
    exact ih (by omega) front

private theorem support_at (z : Target) (fuel : Nat) (fits : Timed.clearance w fuel z.pose < fuel) :
    Timed.clearance w 41 (row z (Timed.clearance w fuel z.pose)).pose = 0 := by
  induction fuel generalizing z with
  | zero => omega
  | succ n ih =>
    rw [Timed.clearance.eq_2 w z.pose n] at fits ⊢
    split at fits
    · rename_i ground
      rw [if_pos ground,row,Timed.clearance,if_pos ground]
    · rename_i air
      rw [if_neg air,row]
      exact ih (TurnTravel.below z) (by change Timed.clearance w n (z.pose.move 0 (-1)) < n;omega)

-- A natural lock on a nonempty ray erases Spin. Its support is itself
-- a hard-drop seed. On a zero-length ray both projections are identical.
theorem Layout.natural (vertex : layout.vertex z) (paid : wanted (bottom w z).key) :
    layout.gate z ∧ layout.productive z := by
  have rest : layout.vertex (bottom w z) := layout.ray z _ vertex (Nat.le_refl _)
  have empty : Timed.clearance w 41 (bottom w z).pose = 0 :=
    support_at z 41 (by have := layout.room z vertex;omega)
  have same : hard w (bottom w z) = bottom w z := by
    have fixed : bottom w (bottom w z) = bottom w z := by rw [bottom,empty,row]
    rw [hard,fixed]
  have seed := layout.drop _ rest (by rwa [same])
  refine ⟨?_,Layout.prefix vertex (Nat.le_refl _) seed.2 (Nat.zero_le _)⟩
  by_cases room : 0 < Timed.clearance w 41 z.pose
  · exact layout.support _ vertex room paid
  · have eq : bottom w z = z := by rw [bottom,show Timed.clearance w 41 z.pose = 0 by omega,row]
    rw [←eq];exact seed.1

abbrev Marks := Nat → Target → Label → Prop

def Covered (marks : Marks) (last t : Nat) (z : Target) (a : Label) :=
  t < last → ∃ l, marks t z l ∧ l.covers a

-- Certificate up to and including the last beat without a hit. That
-- beat's seeds need not be expanded. An unproductive destination need
-- not enter a queue at all; its successors cannot become productive.
structure Wave (layout : Layout w root wanted) (last : Nat) where
  marks : Marks
  source : layout.productive root.target →
    Covered marks last 0 root.target ⟨OrbitEntry.lower root.body,root.body.turns.val⟩
  press : ∀ t z q l, t < last → marks t z l → layout.productive q →
    Tap w z q → Covered marks last t q (l.tap z q)
  wait : ∀ t z l j, t < last → marks t z l → layout.productive (row z j) →
    (1 ≤ j ∧ j ≤ (band root t).limit (rate root t)) → j ≤ Timed.clearance w 41 z.pose →
    let v := (CoastOpening.charge root t z l).fall (rate root t) (band root t) j
    v.phase < 1000000 → ¬layout.gate (row z j) ∧ Covered marks last (t+1) (row z j) v

variable {p : Wave layout last}

-- One charge array per beat. Record the offers and popped slots as
-- sets: the deque can push a zero-turn neighbor at either end. What
-- matters is that the flood of one seed finishes before a higher
-- phase starts, and that only a strictly cheaper charge is enqueued.
abbrev Slots := Target → Label → Prop

structure Bucket where
  cursor : Int
  charge : Target → Nat
  pending : Slots
  offered : Slots
  expanded : Slots

def Bucket.empty : Bucket :=
  ⟨0,fun _ => 64,fun _ _ => False,fun _ _ => False,fun _ _ => False⟩

def Bucket.push (b : Bucket) (z : Target) (l : Label) : Bucket :=
  {b with cursor:=l.phase
          charge:=fun q => if z = q then min (b.charge q) l.turns else b.charge q
          pending:=fun q x => b.pending q x ∨ z = q ∧ l = x ∧ l.turns < b.charge z
          offered:=fun q x => b.offered q x ∨ z = q ∧ l = x}

def Bucket.pop (b : Bucket) (z : Target) (l : Label) : Bucket :=
  {b with pending:=fun q x => b.pending q x ∧ ¬(z = q ∧ l = x)
          expanded:=fun q x => b.expanded q x ∨ z = q ∧ l = x ∧ l.turns ≤ b.charge z}

inductive Flood : Bucket → Prop where
  | start : Flood .empty
  | push {b z l} (run : Flood b) (order : b.cursor*64 ≤ l.key) (cap : l.turns ≤ 63) :
      Flood (b.push z l)
  | pop {b z l} (run : Flood b) (queued : b.pending z l) (same : l.phase = b.cursor) :
      Flood (b.pop z l)

private def Visible (b : Bucket) (z : Target) (l : Label) :=
  b.expanded z l ∨ b.pending z l

-- The final charge at a pose need not belong to its lowest phase.
-- Retain every expansion which already propagated that earlier phase.
private structure Sound (b : Bucket) : Prop where
  small : ∀ z l, b.pending z l → l.turns ≤ 63
  current : ∀ z, b.charge z < 64 →
    ∃ x, Visible b z x ∧ x.phase ≤ b.cursor ∧ x.turns ≤ b.charge z
  price : ∀ z l, b.offered z l → ∃ x, Visible b z x ∧ x.covers l

private theorem price {b : Bucket} (run : Flood b) : Sound b := by
  induction run with
  | start =>
    constructor
    · intro z l bad;cases bad
    · intro z small;change 64 < 64 at small;omega
    · intro z l bad;cases bad
  | @push b z l _ order cap ih =>
    have monotone : b.cursor ≤ l.phase :=
      (Label.sorted (a:=⟨b.cursor,0⟩) (l:=l) (by simpa [Label.key] using order) (Nat.zero_le _) cap).1
    have keep (q : Target) (x : Label) (old : Visible b q x) : Visible (b.push z l) q x :=
      old.imp id Or.inl
    have add (fresh : l.turns < b.charge z) : Visible (b.push z l) z l :=
      Or.inr (Or.inr ⟨rfl,rfl,fresh⟩)
    constructor
    · intro q x pending
      rcases pending with old|⟨_,eq,_⟩
      · exact ih.small q x old
      · rwa [←eq]
    · intro q small
      by_cases changed : z = q ∧ l.turns < b.charge z
      · obtain ⟨rfl,fresh⟩ := changed
        exact ⟨l,add fresh,Int.le_refl _,by simp [Bucket.push];omega⟩
      have unchanged : (b.push z l).charge q = b.charge q := by
        dsimp only [Bucket.push];split
        · rename_i eq;subst q
          exact Nat.min_eq_left (Nat.le_of_not_lt fun lt => changed ⟨rfl,lt⟩)
        · rfl
      rw [unchanged] at small ⊢
      obtain ⟨x,live,prior,less⟩ := ih.current _ small
      exact ⟨x,keep _ _ live,Int.le_trans prior monotone,less⟩
    · intro q x offer
      rcases offer with old|⟨eq,ident⟩
      · obtain ⟨y,live,paid⟩ := ih.price _ _ old
        exact ⟨y,keep _ _ live,paid⟩
      subst q x
      by_cases fresh : l.turns < b.charge z
      · exact ⟨l,add fresh,Int.le_refl _,Nat.le_refl _⟩
      obtain ⟨y,live,prior,less⟩ := ih.current z (by omega)
      exact ⟨y,keep _ _ live,Int.le_trans prior monotone,by omega⟩
  | @pop b z l _ queued same ih =>
    have keep (q : Target) (x : Label) (old : Visible b q x)
        (best : z = q → l = x → l.turns ≤ b.charge z) : Visible (b.pop z l) q x := by
      rcases old with prior|pending
      · exact Or.inl (Or.inl prior)
      by_cases current : z = q ∧ l = x
      · exact Or.inl (Or.inr ⟨current.1,current.2,best current.1 current.2⟩)
      · exact Or.inr ⟨pending,current⟩
    constructor
    · exact fun q x pending => ih.small q x pending.1
    · intro q small
      obtain ⟨x,live,early,low⟩ := ih.current q small
      exact ⟨x,keep q x live (by rintro rfl rfl;exact low),early,low⟩
    · intro q x offer
      obtain ⟨y,live,paid⟩ := ih.price q x offer
      by_cases stale : z = q ∧ l = y ∧ b.charge z < l.turns
      · obtain ⟨eq,ident,cheaper⟩ := stale
        subst q y
        -- This very pop was obsolete. Its replacement has the same
        -- or an earlier phase because no later seed has begun.
        have limit : b.charge z < 64 := by have := ih.small z l queued;omega
        obtain ⟨best,active,prior,less⟩ := ih.current z limit
        refine ⟨best,keep z best active (by intro _ eq;rw [eq];exact less),?_⟩
        exact Label.covers.trans (l:=l) ⟨by omega,by omega⟩ paid
      · exact ⟨y,keep _ _ live (fun eq ident => Nat.le_of_not_lt (fun low => stale ⟨eq,ident,low⟩)),paid⟩

theorem Flood.drained {b : Bucket} (run : Flood b) (empty : ∀ z x, ¬b.pending z x)
    (offer : b.offered z l) : ∃ x, b.expanded z x ∧ x.covers l := by
  obtain ⟨x,live,low⟩ := (price run).price z l offer
  exact ⟨x,live.resolve_right (empty _ _),low⟩

-- Alternative certificate from the actual queue events. Only offers
-- are checked on the outgoing edges; no assumption is made that a
-- dropped seed, or a stale queued item, was itself expanded.
def Wave.of_flood (b : Nat → Bucket)
    (run : ∀ t, t < last → Flood (b t) ∧ ∀ z l, ¬(b t).pending z l)
    (seed : layout.productive root.target → 0 < last →
      (b 0).offered root.target ⟨OrbitEntry.lower root.body,root.body.turns.val⟩)
    (taps : ∀ t z q l, t < last → (b t).expanded z l → layout.productive q →
      Tap w z q → (b t).offered q (l.tap z q))
    (falls : ∀ t z l j, t < last → (b t).expanded z l → layout.productive (row z j) →
      (1 ≤ j ∧ j ≤ (band root t).limit (rate root t)) → j ≤ Timed.clearance w 41 z.pose →
      let v := (CoastOpening.charge root t z l).fall (rate root t) (band root t) j
      v.phase < 1000000 → ¬layout.gate (row z j) ∧ (t+1 < last → (b (t+1)).offered (row z j) v)) :
    Wave layout last := by
  have covered (t z l) (early : t < last) (offer : (b t).offered z l) :
      ∃ x, (b t).expanded z x ∧ x.covers l :=
    (run t early).1.drained (run t early).2 offer
  refine ⟨fun t => (b t).expanded,fun useful early => covered _ _ _ early (seed useful early),
    fun t z q l early hit kept edge _ => covered _ _ _ early (taps t z q l early hit kept edge),?_⟩
  intro t z l j early hit kept length space v below
  obtain ⟨outside,next⟩ := falls t z l j early hit kept length space below
  exact ⟨outside,fun later => covered _ _ _ later (next later)⟩

def Outside (p : Wave layout last) (t : Nat) (z : Target) (a : Label) :=
  ¬layout.gate z ∧ Covered p.marks last t z a

theorem Outside.weaken (h : Outside p t z a) (order : a.covers l) : Outside p t z l := by
  refine ⟨h.1,fun early => ?_⟩
  obtain ⟨x,mark,cheap⟩ := h.2 early
  exact ⟨x,mark,cheap.trans order⟩

theorem Outside.press (h : Outside p t z a) (vertex : layout.vertex z)
    (kept : layout.productive q) (edge : z = q ∨ Tap w z q) :
    Outside p t q (a.tap z q) := by
  rcases edge with rfl|edge
  · simpa [Label.tap] using h
  refine ⟨fun gate => h.1 ((layout.tap z q vertex edge).2.1 gate),fun early => ?_⟩
  obtain ⟨x,mark,cheap⟩ := h.2 early
  obtain ⟨y,paid,price⟩ := p.press t z q x early mark kept edge early
  exact ⟨y,paid,price.trans (cheap.tap z q)⟩

-- Allow all geometric successors in the row budget. A smaller charge
-- may pay a lower phase on the same ray than the faster real piece.
theorem Outside.wait {x y : Int} (h : Outside p t z ⟨x,charge⟩) (time : t < last)
    (kept : layout.productive (row z j)) (track : (band root t).tracks x) (range : 0 ≤ y ∧ y < 1000000)
    (distance : 1 ≤ j ∧ j ≤ (band root t).limit (rate root t)) (fits : j ≤ Timed.clearance w 41 z.pose)
    (step : Bounds (rate root t) charge 1 (y-x+(j:Int)*1000000))
    (surcharge : natural (rate root t)+boost charge+CoastOpening.bonus root t z ⟨x,charge⟩ ≤
      y-x+(j:Int)*1000000) :
    Outside p (t+1) (row z j) ⟨y,charge⟩ ∧ (band root (t+1)).tracks y := by
  obtain ⟨l,mark,low⟩ := h.2 time
  obtain ⟨next,upper⟩ := CoastLine.project track range.1 step _ surcharge
  have cost := (CoastOpening.ordered low root t z (rate root t) (band root t) j).trans upper
  have keep := p.wait t z l j time mark kept distance fits (Int.lt_of_le_of_lt cost.1 range.2)
  exact ⟨Outside.weaken (p:=p) keep cost,next⟩

private def crossed (b c : Body) (n i : Nat) := (point b c n i/1000000).toNat
private def phase (b c : Body) (n i : Nat) := point b c n i%1000000

private theorem point_le (bound : Bounds (rate root t) charge n (displacement b c))
    (size : 0 < n) (order : i ≤ j) : point b c n i ≤ point b c n j := by
  induction order with
  | refl => exact Int.le_refl _
  | @step j _ ih =>
    have down := (interpolate bound size j).down
    change point b c n i ≤ point b c n (j+1);omega

private theorem index (bound : Bounds (rate root t) charge n (displacement b c))
    (size : 0 < n) (i : Nat) : (crossed b c n i:Int) = point b c n i/1000000 := by
  have start := point_le bound size (Nat.zero_le i)
  rw [(endpoints b c size).1] at start
  have := cell_range b
  exact Int.toNat_of_nonneg (by omega)

-- Every virtual cut before the end of a legal uncut wait still sees
-- the same gravity, including the last beat before a frame update.
private theorem rate_inside (frame : (here root+t)%10+n ≤ 10) (early : i < n) :
    rate root (t+i) = rate root t := by
  unfold rate OrbitSchedule.rateAt
  rw [show (here root+(t+i))/10 = (here root+t)/10 by omega]

theorem Outside.uncut (h : Outside p t z ⟨cell b,charge⟩) (track : (band root t).tracks (cell b))
    (size : 0 < n) (end' : t+n ≤ last) (frame : (here root+t)%10+n ≤ 10)
    (bound : Bounds (rate root t) charge n (displacement b c)) (cap : charge ≤ 63)
    (opening : natural (rate root t)+boost charge+CoastOpening.bonus root t z ⟨cell b,charge⟩ ≤
      point b c n 1-cell b) (speed : Speed (rate root t))
    (room : rows b c ≤ (Timed.clearance w 41 z.pose:Int)) (vertex : layout.vertex z)
    (paid : layout.productive (row z (rows b c).toNat)) :
    Outside p (t+n) (row z (rows b c).toNat) ⟨cell c,charge⟩ ∧ (band root (t+n)).tracks (cell c) := by
  have start := (endpoints b c size).1
  have stop := (endpoints b c size).2
  have x := cell_range b
  have y := cell_range c
  have atTop : crossed b c n 0 = 0 := by have := index bound size 0;omega
  have initial : phase b c n 0 = cell b := by unfold phase;omega
  have all (i : Nat) (early : i ≤ n) :
      Outside p (t+i) (row z (crossed b c n i)) ⟨phase b c n i,charge⟩ ∧
      (band root (t+i)).tracks (phase b c n i) := by
    induction i with
    | zero =>
      rw [atTop,initial];exact ⟨h,track⟩
    | succ i ih =>
      obtain ⟨pre,banded⟩ := ih (by omega)
      let first := crossed b c n i
      let next := crossed b c n (i+1)
      let count := next-first
      have ix : (first:Int) = point b c n i/1000000 := index bound size i
      have iy : (next:Int) = point b c n (i+1)/1000000 := index bound size _
      have price := interpolate bound size i
      have moved := CoastLine.Band.tracks.reaches (p:=point b c n i) banded speed cap price
      have length : 1 ≤ count ∧ count ≤ (band root (t+i)).limit (rate root (t+i)) := by
        rw [rate_inside frame (show i < n by omega)];dsimp only [count];omega
      have rowsEq : first+count = next := by dsimp only [count];omega
      have enough := point_le bound size (show i+1 ≤ n by omega)
      have fit : count ≤ Timed.clearance w 41 (row z first).pose := by
        have less := OrbitFrame.remainder (w:=w) z first (count-1) 41 (Nat.le_refl _) (by omega)
        omega
      have shift : phase b c n (i+1)-phase b c n i+(count:Int)*1000000 =
          point b c n (i+1)-point b c n i := by unfold phase;omega
      rw [←shift,←rate_inside frame (show i < n by omega)] at price
      have cast := Int.toNat_of_nonneg (show 0 ≤ rows b c by omega)
      have kept : layout.productive (row (row z first) count) := by
        rw [OrbitFrame.row_add,rowsEq]
        exact Layout.prefix vertex (by omega) paid (by omega)
      have surcharge : natural (rate root (t+i))+boost charge+
          CoastOpening.bonus root (t+i) (row z first) ⟨phase b c n i,charge⟩ ≤
          phase b c n (i+1)-phase b c n i+(count:Int)*1000000 := by
        by_cases begin : i = 0
        · rw [shift];dsimp only [first];rw [begin,atTop,initial,Nat.add_zero,row,start];exact opening
        · have base := price.lo
          simp only [CoastOpening.bonus,show t+i ≠ 0 by omega,false_and,if_false,Int.add_zero]
          simpa only [Int.ofNat_one,Int.one_mul] using base
      have nextStep := pre.wait (by omega) kept banded (by unfold phase;omega) length fit price surcharge
      rw [OrbitFrame.row_add] at nextStep
      change Outside p (t+i+1) (row z (first+count)) _ ∧ _ at nextStep
      rw [rowsEq] at nextStep;exact nextStep
  have lastStep := all n (Nat.le_refl _)
  have target : crossed b c n n = (rows b c).toNat := by
    unfold crossed;rw [show point b c n n/1000000 = rows b c by omega]
  have exact : phase b c n n = cell c := by unfold phase;omega
  rwa [target,exact] at lastStep

end FirstLock.CoastWave
