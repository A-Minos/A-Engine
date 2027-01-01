import OrbitEntry

/- Integer projection used by coast_entry. The virtual cuts exist only
   in the lower-bound graph: the physical wait subtracts its actual
   frame endpoints and rounds just one fractional movement. -/
namespace FirstLock.CoastLine
open Scalar Aperture OrbitEntry
open BoundaryFlight.Stride (cell cell_range sharp rate)

variable {w : World} {s : State} {b c : Body} {g x : Scalar} {d : Fin 10}
  {n i j charge : Nat} {z y p : Int}

-- A positive bias of .0499 microcell can be spent up to ten times
-- before the last fractional probe rounds once. For the upper price
-- reserve one full extra microcell for a nudge off an exact integer.
def natural (g : Scalar) := max 0 (g*100000+frac 499 10000).floor
def upper (g : Scalar) := (g*100000+frac 1 10000).ceil+1
def boost (charge : Nat) := ((charge-30:Nat):Int)*50000

-- The numerical envelope allows a rise through 3.5G. Above that
-- threshold the incoming residue band can still rule out row three.
def Speed (g : Scalar) := 0 ≤ g.units ∧ g < 4

private theorem Speed.cap (speed : Speed g) : g.units ≤ 4*(scale:Int) :=
  Int.le_trans (Int.le_of_lt speed.2) (by decide)

theorem prices (speed : Speed g) :
    100000*(natural g*scale-100000*g.units) ≤ 4991*(scale:Int) ∧
    100000*g.units ≤ (upper g-1)*scale ∧
    0 ≤ natural g ∧ natural g ≤ 400000 ∧ 1 ≤ upper g-natural g ∧ upper g-natural g ≤ 3 := by
  have cap := speed.cap
  have low := speed.1
  have unit : (100000:Scalar).units = 100000*(scale:Int) := by decide
  have prod := precision (g.units*(100000:Scalar).units) scale (by decide)
    (by simp only [unit,scale,Nat.reducePow] at cap ⊢;omega)
  change _ ≤ (g*100000).units*scale ∧ (g*100000).units*scale ≤ _ at prod
  rw [unit] at prod
  have pad : 2*(quantum:Int) ≤ (frac 1 10000).units ∧ (frac 1 10000).units ≤ (scale:Int) := by decide
  have bias : 49899*(scale:Int) ≤ 1000000*(frac 499 10000).units ∧
      1000000*(frac 499 10000).units ≤ 49901*(scale:Int) := by decide
  have l := precision ((g*100000).units+(frac 499 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at prod bias cap ⊢;omega)
  have u := precision ((g*100000).units+(frac 1 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at prod pad cap ⊢;omega)
  change _ ≤ (g*100000+frac 499 10000).units*1 ∧ (g*100000+frac 499 10000).units*1 ≤ _ at l
  change _ ≤ (g*100000+frac 1 10000).units*1 ∧ (g*100000+frac 1 10000).units*1 ≤ _ at u
  have narrow : 1000*(frac 1 10000).units ≤ (scale:Int) := by decide
  rw [natural,upper,show (g*100000+frac 499 10000).floor =
      (g*100000+frac 499 10000).units/(scale:Int) by rfl,
    show (g*100000+frac 1 10000).ceil = -(-(g*100000+frac 1 10000).units/(scale:Int)) by rfl]
  simp only [scale,quantum,Nat.reducePow] at prod bias pad cap l u narrow ⊢;omega

private theorem rate_bounds (speed : Speed s.gravity)
    (one : 1 ≤ minimum s.gravity s.body.turns.val) :
    100000*((natural s.gravity+boost s.body.turns.val)*scale-50000*rate s) ≤ 4991*(scale:Int) ∧
    50000*rate s ≤ (upper s.gravity-1+boost s.body.turns.val)*scale ∧
    100000000000*(20*scale-rate s) ≤ 3*(scale:Int) ∧
    (s.gravity < frac 7 2 → rate s ≤ 40*(scale:Int)) := by
  have small := speed.cap
  have limit : s.gravity.units ≤ 400*(scale:Int) := by simp only [scale,Nat.reducePow] at small ⊢;omega
  have bound := probe_error (i:=s.body.turns.val) (g:=s.gravity) (by omega) ⟨speed.1,limit⟩
  have costs := prices speed
  change (1:Scalar).units ≤ _ at one
  rw [unit_one] at one
  have narrow : s.gravity < frac 7 2 → 2*s.gravity.units ≤ 7*(scale:Int) := by
    intro low
    change s.gravity.units < (frac 7 2).units at low
    rw [show (frac 7 2).units = 7*↑(2^1073:Nat) by decide] at low
    simp only [scale,Nat.reducePow] at low ⊢;omega
  have high (low : s.gravity < frac 7 2) : rate s ≤ 40*(scale:Int) := by
    have := narrow low
    simp only [rate,scale,Nat.reducePow] at this ⊢;omega
  refine ⟨?_,?_,?_,high⟩ <;>
    simp only [rate,show min s.gravity.units (400*(scale:Int)) = s.gravity.units by omega,
      boost,scale,Nat.reducePow] at one costs small bound ⊢ <;> omega

structure Bounds (g : Scalar) (charge n : Nat) (z : Int) : Prop where
  lo : (n:Int)*(natural g+boost charge) ≤ z
  hi : z ≤ (n:Int)*(upper g+boost charge)
  down : (n:Int)*1000000 ≤ z
  stop : g < frac 7 2 → z ≤ (n:Int)*2000000

-- Physical carry in microcells, measured *after* the normalization of
-- the first whole probe. A restored half-cell tie is not charged twice.
def displacement (b c : Body) := rows b c*1000000+cell c-cell b

private theorem rounded (fly : OrbitEntry.Flight w b c x) :
    sharp x.units ≤ displacement b c ∧ displacement b c ≤ -sharp (-x.units)+1 ∧
    ∀ count : Int, -sharp (-x.units) ≤ count*1000000 → displacement b c ≤ count*1000000 := by
  obtain ⟨_,_,k,lo,up,rem⟩ := fly
  dsimp only at rem
  have span := cell_range b
  unfold displacement
  -- A displacement of exactly count rows cannot have zero remainder:
  -- the normalized launching cell was at least one.
  exact ⟨by omega,by omega,fun _ _ => by omega⟩

private theorem bounds (speed : Speed s.gravity) (one : 1 ≤ minimum s.gravity s.body.turns.val)
    (len : 1 ≤ n ∧ n ≤ 10)
    (sample : (20*x.units-(n:Int)*rate s).natAbs*100000000000 ≤ 3*scale)
    (fly : OrbitEntry.Flight w s.body c x) :
    Bounds s.gravity s.body.turns.val n (displacement s.body c) := by
  obtain ⟨lo,hi,low,high⟩ := rate_bounds speed one
  have a := Int.mul_le_mul_of_nonneg_left lo (Int.ofNat_nonneg n)
  have b := Int.mul_le_mul_of_nonneg_left hi (Int.ofNat_nonneg n)
  have l := Int.mul_le_mul_of_nonneg_left low (Int.ofNat_nonneg n)
  rw [Int.mul_left_comm (n:Int) 100000,Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm (n:Int) 50000] at a
  rw [Int.mul_left_comm (n:Int) 50000,←Int.mul_assoc (n:Int) _ (scale:Int),
    show upper s.gravity-1+boost s.body.turns.val = upper s.gravity+boost s.body.turns.val-1 by omega,
    Int.mul_sub,Int.mul_one] at b
  rw [Int.mul_left_comm (n:Int) 100000000000,Int.mul_sub] at l
  obtain ⟨lower,higher,last⟩ := rounded fly
  refine ⟨Int.le_trans ?_ lower,Int.le_trans higher ?_,Int.le_trans ?_ lower,?_⟩
  · simp only [sharp,scale,Nat.reducePow] at a sample ⊢;omega
  · simp only [sharp,scale,Nat.reducePow] at b sample ⊢;omega
  · simp only [sharp,scale,Nat.reducePow] at l sample ⊢;omega
  · intro narrow
    have u := Int.mul_le_mul_of_nonneg_left (high narrow) (Int.ofNat_nonneg n)
    have cap : -sharp (-x.units) ≤ (n:Int)*2*1000000 := by
      simp only [sharp,scale,Nat.reducePow] at u sample ⊢;omega
    have := last _ cap;omega

theorem physical (speed : Speed s.gravity) (one : 1 ≤ minimum s.gravity s.body.turns.val)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (fly : OrbitEntry.Flight w s.body c (distance w s d)) :
    Bounds s.gravity s.body.turns.val (d.val+1) (displacement s.body c) := by
  have sample := travel_error (w:=w) aligned legal plain
    ⟨speed.1,Int.le_trans (Int.le_of_lt speed.2) (by decide)⟩
  exact bounds speed one (by omega) sample fly

def quarter (g : Scalar) := decide (frac 2501 10000 < g*100000-int (natural g))

-- In a long uncut opening the guard leaves at least .25008 cell per
-- beat after the two binary operations. Even two beats round up.
private theorem guard_low (speed : Speed s.gravity) (test : quarter s.gravity) :
    25008*(scale:Int) ≤ 100000*(50000*rate s-
      (natural s.gravity+boost s.body.turns.val)*scale) := by
  let g := s.gravity
  have cap : g.units ≤ 4*(scale:Int) := speed.cap
  have low : 0 ≤ g.units := speed.1
  have p := prices speed
  have size : 0 ≤ natural g ∧ natural g ≤ 400000 := ⟨p.2.2.1,p.2.2.2.1⟩
  have unit : (100000:Scalar).units = 100000*(scale:Int) := by decide
  have prod := precision (g.units*(100000:Scalar).units) scale (by decide)
    (by simp only [unit,scale,Nat.reducePow] at cap ⊢;omega)
  change _ ≤ (g*100000).units*scale ∧ (g*100000).units*scale ≤ _ at prod
  rw [unit] at prod
  have sub := precision ((g*100000).units-(int (natural g)).units) 1 (by decide)
    (by rw [integral _ (by omega) (by omega)]
        simp only [scale,quantum,Nat.reducePow] at prod cap ⊢;omega)
  change _ ≤ (g*100000-int (natural g)).units*1 ∧ (g*100000-int (natural g)).units*1 ≤ _ at sub
  rw [integral _ (by omega) (by omega)] at sub
  have guard : (frac 2501 10000).units < (g*100000-int (natural g)).units := of_decide_eq_true test
  have slack : 250099*(scale:Int) ≤ 1000000*(frac 2501 10000).units := by decide
  simp only [rate,boost,g,scale,quantum,Nat.reducePow] at cap prod sub guard slack ⊢;omega

theorem extra (speed : Speed s.gravity) (test : quarter s.gravity)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) (plain : s.soft = false)
    (long : 2 ≤ d.val+1) (fly : OrbitEntry.Flight w s.body c (distance w s d)) :
    (d.val+1:Int)*(natural s.gravity+boost s.body.turns.val) < displacement s.body c := by
  have sample := travel_error (w:=w) aligned legal plain
    ⟨speed.1,Int.le_trans (Int.le_of_lt speed.2) (by decide)⟩
  have amt := Int.mul_le_mul_of_nonneg_left (guard_low speed test) (show 0 ≤ (d.val+1:Int) by omega)
  rw [Int.mul_left_comm (d.val+1:Int) 100000,Int.mul_sub,Int.mul_left_comm (d.val+1:Int) 50000,
    ←Int.mul_assoc (d.val+1:Int) (natural s.gravity+boost s.body.turns.val) (scale:Int)] at amt
  apply Int.lt_of_lt_of_le _ (rounded fly).1
  simp only [sharp,scale,Nat.reducePow] at amt sample ⊢;omega

-- Ceil the integer interpolation: if the wait has even one surplus
-- microcell, put it on the first virtual beat. This is not an extra
-- nudge; the two physical endpoints remain unchanged.
def point (b c : Body) (n i : Nat) := cell b - ((i:Int)*(-displacement b c))/(n:Int)

private theorem floor_portion {lo hi : Int} (size : 0 < n) (lower : (n:Int)*lo ≤ z)
    (upper : z ≤ (n:Int)*hi) (i : Nat) :
    let diff := ((↑(i+1:Nat):Int)*z)/(n:Int)-((i:Int)*z)/(n:Int)
    lo ≤ diff ∧ diff ≤ hi := by
  have pos : 0 < (n:Int) := by omega
  let q := (i:Int)*z/(n:Int)
  have left := (Int.le_ediv_iff_mul_le pos).mp (Int.le_refl q)
  have right := (Int.ediv_lt_iff_lt_mul pos).mp (show (i:Int)*z/(n:Int) < q+1 by dsimp only [q];omega)
  have small : q+lo ≤ ((↑(i+1:Nat):Int)*z)/(n:Int) := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.add_mul,Int.mul_comm lo,Int.ofNat_succ,Int.add_mul,Int.one_mul];omega
  have large : ((↑(i+1:Nat):Int)*z)/(n:Int) < q+1+hi := by
    apply (Int.ediv_lt_iff_lt_mul pos).mpr
    rw [Int.add_mul,Int.mul_comm hi,Int.ofNat_succ,Int.add_mul (i:Int),Int.one_mul];omega
  dsimp only [q] at small large ⊢;omega

private theorem portion {lo hi : Int} (size : 0 < n) (lower : (n:Int)*lo ≤ z)
    (upper : z ≤ (n:Int)*hi) (i : Nat) :
    let diff := ((i:Int)*(-z))/(n:Int)-((↑(i+1:Nat):Int)*(-z))/(n:Int)
    lo ≤ diff ∧ diff ≤ hi := by
  have h := floor_portion (z:=-z) (lo:=-hi) (hi:=-lo) size
    (by rw [Int.mul_neg];omega) (by rw [Int.mul_neg];omega) i
  dsimp only at h ⊢;omega

theorem opening_surplus (size : 0 < n) (plus : (n:Int)*z < displacement b c) :
    cell b+z+1 ≤ point b c n 1 := by
  have early := (Int.ediv_lt_iff_lt_mul (show 0 < (n:Int) by omega)).mpr
    (show -displacement b c < -z*(n:Int) by rw [Int.neg_mul,Int.mul_comm];omega)
  simp only [point,Int.ofNat_one,Int.one_mul];omega

theorem endpoints (b c : Body) (pos : 0 < n) :
    point b c n 0 = cell b ∧ point b c n n = rows b c*1000000+cell c := by
  have zero : point b c n 0 = cell b := by simp [point]
  have plus (v : Int) : (n:Int)*v/(n:Int) = v := by
    have p : 0 < (n:Int) := by omega
    have lo := (Int.le_ediv_iff_mul_le p).mpr (Int.le_refl (v*n))
    have hi := (Int.ediv_lt_iff_lt_mul p).mpr (show v*n < (v+1)*n by
      rw [Int.add_mul,Int.one_mul];omega)
    rw [Int.mul_comm];omega
  refine ⟨zero,?_⟩
  rw [point,plus];unfold displacement;omega

theorem interpolate (bound : Bounds g charge n (displacement b c)) (size : 0 < n) (i : Nat) :
    Bounds g charge 1 (point b c n (i+1)-point b c n i) := by
  have price := portion size bound.lo bound.hi i
  have down := (portion size bound.down bound.hi i).1
  dsimp only [point] at price down ⊢
  refine ⟨by simp only [Int.ofNat_one,Int.one_mul];omega,
    by simp only [Int.ofNat_one,Int.one_mul];omega,by omega,?_⟩
  intro narrow
  have := (portion size bound.down (bound.stop narrow) i).2
  omega

-- The band is relative to the .05 lattice, not the row. The lower
-- endpoint can wrap many times; keep the accumulated spread intact.
structure Band where
  residue : Int
  spread : Int

def opening (b : Body) : Band :=
  ⟨OrbitEntry.lower b%50000,OrbitEntry.upper b-OrbitEntry.lower b⟩

def Band.next (r : Band) (g : Scalar) : Band :=
  ⟨(r.residue+natural g)%50000,r.spread+(upper g-natural g)⟩

def Band.floor (r : Band) := if r.residue+r.spread < 50000 then r.residue else 0

def Band.tracks (r : Band) (p : Int) :=
  0 ≤ r.residue ∧ r.residue < 50000 ∧
    ∃ e : Int, 0 ≤ e ∧ e ≤ r.spread ∧ p%50000 = (r.residue+e)%50000

variable {r : Band}

-- Test the band at departure, before adding this beat's drift. The
-- full charge is 33 lanes. Equality is deliberately not admitted.
def Band.allows (r : Band) (g : Scalar) :=
  g < frac 7 2 ∨ r.residue+r.spread+upper g+1650000 < 2050000

-- Number of outgoing rows scanned on the full-pressure branch.
def Band.limit (r : Band) (g : Scalar) : Nat :=
  if frac 7 2 ≤ g ∧ 2050000 ≤ r.residue+r.spread+upper g+1650000 then 3 else 2

theorem Band.limit_two : r.limit g = 2 ↔ r.allows g := by
  unfold Band.limit Band.allows
  change (if (frac 7 2).units ≤ g.units ∧ _ then 3 else 2) = (2:Nat) ↔
    g.units < (frac 7 2).units ∨ _
  split <;> omega

theorem Band.tracks.ceiling (h : r.tracks p) (phase : p < 1000000) :
    p ≤ 950000+r.residue+r.spread := by
  obtain ⟨_,_,_,_,_,_⟩ := h;omega

-- A virtual increment can now exceed two million microcells. What
-- matters is whether it can cross three rows from this actual phase.
theorem Band.tracks.crossing (h : r.tracks (p%1000000)) (paid : r.allows g)
    (cap : charge ≤ 63) (movement : Bounds g charge 1 (z-p)) :
    z/1000000-p/1000000 = 1 ∨ z/1000000-p/1000000 = 2 := by
  have down := movement.down
  rcases paid with narrow|room
  · have := movement.stop narrow;omega
  · have high := h.ceiling (by omega)
    have step := movement.hi
    simp only [boost,Int.ofNat_one,Int.one_mul] at step;omega

-- Even if the incoming band wraps, the entire high price including
-- maximal boost is below three rows. Only the phase can add a third.
theorem Band.tracks.reaches (h : r.tracks (p%1000000)) (speed : Speed g)
    (cap : charge ≤ 63) (movement : Bounds g charge 1 (z-p)) :
    1 ≤ z/1000000-p/1000000 ∧ z/1000000-p/1000000 ≤ (r.limit g:Int) := by
  by_cases two : r.limit g = 2
  · have := h.crossing (Band.limit_two.mp two) cap movement;omega
  have max : r.limit g = 3 := by unfold Band.limit at two ⊢;split <;> simp_all
  have lo := movement.down
  have hi := movement.hi
  have := prices speed
  simp only [boost,Int.ofNat_one,Int.one_mul] at hi;omega

theorem Band.tracks.floor_le (h : r.tracks p) (nonneg : 0 ≤ p) : r.floor ≤ p := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  unfold Band.floor;split <;> omega

-- At the first successful aligned whole step the two trial endpoints
-- bracket the normalized cell, even after arbitrary raw translations.
theorem first (valid : Reach.Valid w b) (raw : Raw b.y b.pose.row c.y c.pose.row)
    (single : BoundaryFlight.Stride.lead c ≤ cell c) :
    OrbitEntry.lower b ≤ cell c ∧ (opening b).tracks (cell c) := by
  have low := trial_le valid raw
  have high := cell_le_trial valid raw
  have range := cell_range c
  have bounds : OrbitEntry.lower b ≤ cell c ∧ cell c ≤ OrbitEntry.upper b := by
    unfold OrbitEntry.lower OrbitEntry.upper;omega
  exact ⟨bounds.1,by dsimp only [opening,Band.tracks];refine ⟨by omega,by omega,
    cell c-OrbitEntry.lower b,by omega,by omega,by omega⟩⟩

-- Sort by (phase,turns). The charge array compares against all earlier
-- expansions of the same pose, not only the most recent seed.
structure Label where
  phase : Int
  turns : Nat

def Label.key (a : Label) := a.phase*64+a.turns

def Label.covers (a b : Label) := a.phase ≤ b.phase ∧ a.turns ≤ b.turns

-- Both operations preceding the saturating subtraction fit in u32.
-- The .05 contribution uses the non-wrapping part of the turn lane.
theorem Label.range (a : Label) (cell : 0 ≤ a.phase ∧ a.phase < 1000000)
    (charge : 30 < a.turns ∧ a.turns ≤ 63) (speed : Speed g) :
    0 ≤ a.key ∧ a.key < 64000000 ∧
    0 ≤ a.phase+natural g+boost a.turns ∧ a.phase+natural g+boost a.turns < 3050000 := by
  have := prices speed
  unfold Label.key boost;omega

def Label.tap (a : Label) (z q : Target) : Label :=
  ⟨a.phase,if q.pose.rot = z.pose.rot then a.turns else min 63 (a.turns+1)⟩

def Label.fall (a : Label) (g : Scalar) (r : Band) (j : Nat) : Label :=
  ⟨max 0 (max (r.next g).floor (a.phase+natural g+boost a.turns-(j:Int)*1000000)),a.turns⟩

variable {a l f : Label}

theorem Label.sorted (order : a.key ≤ l.key) (charge : a.turns ≤ l.turns)
    (cap : l.turns ≤ 63) : a.covers l := by unfold key at order;exact ⟨by omega,charge⟩

theorem Label.covers.trans (ab : a.covers l) (bc : l.covers f) : a.covers f :=
  ⟨Int.le_trans ab.1 bc.1,Nat.le_trans ab.2 bc.2⟩

theorem Label.covers.tap (order : a.covers l) (z q : Target) :
    (a.tap z q).covers (l.tap z q) := by
  dsimp only [Label.covers,Label.tap] at order ⊢;split <;> omega

theorem Label.covers.fall (order : a.covers l) (g : Scalar) (r : Band) (j : Nat) :
    (a.fall g r j).covers (l.fall g r j) := by
  dsimp only [Label.covers,Label.fall,boost] at order ⊢;omega

-- A virtual cut may have phase zero; only the actual wait endpoint
-- is nudged. Both the row and the boost disappear modulo 50000.
theorem project (track : r.tracks p) (dest : 0 ≤ y)
    (movement : Bounds g charge 1 (y-p+(j:Int)*1000000)) (bonus : Int)
    (paid : natural g+boost charge+bonus ≤ y-p+(j:Int)*1000000) :
    (r.next g).tracks y ∧ ((Label.mk (p+bonus) charge).fall g r j).covers ⟨y,charge⟩ := by
  obtain ⟨lo,hi,_,_⟩ := movement
  obtain ⟨_,_,e,pos,le,eq⟩ := track
  have after : (r.next g).tracks y := by
    refine ⟨by dsimp only [Band.next];omega,by dsimp only [Band.next];omega,
      e+(y-p+(j:Int)*1000000-(natural g+boost charge)),?_,?_,?_⟩ <;>
      simp only [Int.ofNat_one,Int.one_mul,Band.next,boost] at lo hi ⊢ <;> omega
  have floor := after.floor_le dest
  refine ⟨after,?_⟩
  dsimp only [Label.fall,Label.covers];omega

end FirstLock.CoastLine
