import Agenda
import Cuts
import TurnQueue

/- Slice::through, and the speculative stable rows built by Slice::next.
   Index zero is the terminal closure. Index k reads only indices < k.
   Elapsed time enters extend through two observations: the opening flag
   and a saturating index into the forward reset floors. -/
namespace FirstLock.Suffix
open Scalar Agenda

structure Need where
  fresh : Nat
  immune : Nat
  deriving DecidableEq

def impossible : Nat := 2^32-1
def never : Need := ⟨impossible,impossible⟩
def any : Need := ⟨0,0⟩

structure Level where
  cost : Target → Need
  holdOnly : Bool

abbrev Rows := Nat → Level

structure Age where
  opening : Bool
  floor : Nat
  deriving DecidableEq

def age (len elapsed : Nat) : Age := ⟨elapsed == 0,min elapsed (len-1)⟩

def prefixLen (len : Nat) := max 1 (len-1)

theorem stable_age (len elapsed : Nat) (late : prefixLen len ≤ elapsed) :
    age len elapsed = age len (prefixLen len) := by
  have high : 0 < prefixLen len := by unfold prefixLen;omega
  have floor : len-1 ≤ prefixLen len := by unfold prefixLen;omega
  simp only [age,(beq_eq_false_iff_ne ..).mpr (show elapsed ≠ 0 by omega),
    (beq_eq_false_iff_ne ..).mpr (show prefixLen len ≠ 0 by omega),
    Nat.min_eq_right floor,Nat.min_eq_right (Nat.le_trans floor late)]

-- Concrete row arithmetic is checked separately. For sharing, neither
-- the order of queue visits nor the representation of shorter rows matters.
structure Builder where
  floors : Nat
  terminal : Level
  extend : (left : Nat) → Age → (Fin left → Level) → Level

def Builder.stable (p : Builder) (_ : Nat) := age p.floors (prefixLen p.floors)
def Builder.tight (p : Builder) (cut left : Nat) := age p.floors (cut-left)

def Builder.grow (p : Builder) (old : Rows) (base : Nat) (clock : Nat → Age) : Nat → Rows
  | 0 => old
  | n+1 =>
    let prior := p.grow old base clock n
    let k := base+n+1
    let next := p.extend k (clock k) (fun i => prior i.val)
    fun i => if i = k then next else prior i

-- Outside the retained prefix the old array is inaccessible to extend.
structure Cache where
  shared : Nat
  rows : Rows

def Builder.start (p : Builder) : Cache := ⟨0,fun _ => p.terminal⟩

def Builder.loose (p : Builder) (c : Cache) (cut : Nat) : Cache :=
  ⟨cut,p.grow c.rows c.shared p.stable (cut-c.shared)⟩

def Builder.through (p : Builder) (c : Cache) (cut : Nat) : Cache :=
  let keep := min c.shared (cut-prefixLen p.floors)
  ⟨cut-prefixLen p.floors,p.grow c.rows keep (p.tight cut) (cut-keep)⟩

def Builder.cold (p : Builder) (clock : Nat → Age) (cut : Nat) :=
  p.grow p.start.rows 0 clock cut

structure Built (p : Builder) (r : Rows) (clock : Nat → Age) (n : Nat) : Prop where
  terminal : r 0 = p.terminal
  level : ∀ k, 0 < k → k ≤ n → r k = p.extend k (clock k) (fun i => r i.val)

def Shared (p : Builder) (c : Cache) := Built p c.rows p.stable c.shared

variable {p : Builder} {c : Cache} {r s : Rows} {clock : Nat → Age} {n cut : Nat}

theorem start_shared (p : Builder) : Shared p p.start :=
  ⟨rfl,fun _ pos high => False.elim (Nat.not_lt_of_ge high pos)⟩

private theorem Built.trim (h : Built p r clock n) {k : Nat} (le : k ≤ n)
    (other : Nat → Age) (same : ∀ j, 0 < j → j ≤ k → clock j = other j) :
    Built p r other k := by
  refine ⟨h.terminal,fun j pos small => ?_⟩
  rw [← same j pos small];exact h.level j pos (Nat.le_trans small le)

private theorem Built.extend (h : Built p r clock n) (count : Nat) :
    Built p (p.grow r n clock count) clock (n+count) := by
  induction count with
  | zero => exact h
  | succ k ih =>
    let last := n+k+1
    let prior := p.grow r n clock k
    let next := p.grow r n clock (k+1)
    have old (i : Nat) (earlier : i < last) : next i = prior i := by
      simp only [next,Builder.grow];exact if_neg (Nat.ne_of_lt earlier)
    refine ⟨(old 0 (by dsimp only [last];omega)).trans ih.terminal,?_⟩
    intro i pos bound
    have short : (fun j : Fin i => next j.val) = (fun j : Fin i => prior j.val) := by
      funext j;exact old _ (by dsimp only [last];omega)
    change next i = p.extend i (clock i) (fun j => next j.val)
    rw [short]
    by_cases top : i = last
    · subst i;simp only [next,Builder.grow,last,if_true]
    · have earlier : i < last := by dsimp only [last] at *;omega
      rw [old i earlier];exact ih.level i pos (by dsimp only [last] at *;omega)

private theorem Built.unique (a : Built p r clock n) (b : Built p s clock n) :
    ∀ i, i ≤ n → r i = s i := by
  intro i
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    intro small
    by_cases z : i = 0
    · subst i;exact a.terminal.trans b.terminal.symm
    have prev : (fun j : Fin i => r j.val) = (fun j : Fin i => s j.val) := by
      funext j;exact ih j.val j.isLt (by omega)
    rw [a.level i (by omega) small,b.level i (by omega) small,prev]

theorem cold_built (p : Builder) (clock : Nat → Age) (n : Nat) :
    Built p (p.cold clock n) clock n := by
  have z : Built p p.start.rows clock 0 := ⟨rfl,fun i pos small => by omega⟩
  simpa only [Builder.cold,Nat.zero_add] using z.extend n

theorem loose_exact (h : Shared p c) (cut : Nat) :
    Shared p (p.loose c cut) ∧ ∀ i, i ≤ cut → (p.loose c cut).rows i = p.cold p.stable cut i := by
  have built : Built p (p.loose c cut).rows p.stable cut := by
    by_cases le : c.shared ≤ cut
    · have z := Built.extend h (cut-c.shared)
      rwa [Nat.add_sub_of_le le] at z
    · have small : cut ≤ c.shared := by omega
      simp only [Builder.loose,Nat.sub_eq_zero_of_le small,Builder.grow]
      exact Built.trim h small p.stable (fun _ _ _ => rfl)
  exact ⟨built,built.unique (cold_built ..)⟩

-- A successful speculative query can immediately shrink the retained
-- region again. This proof allows an arbitrary preceding through call,
-- including one with a *later* deadline than the new query.
theorem through_exact (h : Shared p c) (cut : Nat) :
    Shared p (p.through c cut) ∧
    ∀ i, i ≤ cut → (p.through c cut).rows i = p.cold (p.tight cut) cut i := by
  let share := cut-prefixLen p.floors
  let keep := min c.shared share
  have stable (j : Nat) (pos : 0 < j) (bound : j ≤ share) : p.tight cut j = p.stable j := by
    apply stable_age;dsimp only [share] at bound;omega
  have init := Built.trim h (show keep ≤ c.shared from Nat.min_le_left ..) (p.tight cut)
    (fun j pos le => (stable j pos (Nat.le_trans le (Nat.min_le_right ..))).symm)
  have built : Built p (p.through c cut).rows (p.tight cut) cut := by
    have z := init.extend (cut-keep)
    rw [Nat.add_sub_of_le (by dsimp only [share,keep];omega : keep ≤ cut)] at z
    exact z
  exact ⟨built.trim (Nat.sub_le ..) p.stable stable,built.unique (cold_built ..)⟩

-- All three observations used by extend relax in the same direction.
-- An earlier physical prefix can query a row prepared for a *later*
-- elapsed time, never the reverse. No order between distinct k is used.
def Age.Later (a b : Age) := (b.opening → a.opening) ∧ a.floor ≤ b.floor

theorem delayed (len x y : Nat) (le : x ≤ y) : (age len x).Later (age len y) := by
  simp only [Age.Later,age,beq_iff_eq];omega

def Compatible (p : Builder) (clock : Nat → Age) (limit : Nat) :=
  ∀ elapsed left, elapsed + left ≤ limit → (age p.floors elapsed).Later (clock left)

theorem tight_compatible (p : Builder) (limit : Nat) : Compatible p (p.tight limit) limit := by
  intro e k le;exact delayed _ _ _ (by omega)

theorem stable_compatible (p : Builder) (limit : Nat) : Compatible p p.stable limit := by
  intro e _ _
  unfold Builder.stable
  rw [← stable_age _ (max e (prefixLen p.floors)) (Nat.le_max_right ..)]
  exact delayed _ _ _ (Nat.le_max_left ..)

def unit : Nat := 1000000

structure Segment where
  natural : Nat
  soft : Nat
  minTravel : Nat
  minSoft : Nat

-- Extra guard on the immune lane. Work in the exact units of the
-- binary64 phases after scaling to microcells. A whole row and every
-- rotation boost are integer multiples of the 50000-microcell step.
namespace Grid

private def nearest (p : Int) := (p + 25000*scale) / (50000*(scale:Int))

def gap (p : Int) := (p - nearest p * 50000 * scale).natAbs

private theorem closest (p k : Int) :
    gap p ≤ 25000*scale ∧ gap p ≤ (p-k*50000*scale).natAbs := by
  have half : -(25000*(scale:Int)) ≤ p-nearest p*50000*scale ∧
      p-nearest p*50000*scale ≤ 25000*(scale:Int) := by
    simp only [nearest,scale,Nat.reducePow];omega
  unfold gap
  simp only [scale,Nat.reducePow] at half ⊢;omega

def deviation (lo hi : Nat) :=
  let center := (lo+25000)/50000*50000
  min 25000 (max 3 (max ((lo:Int)-center).natAbs ((hi:Int)-center).natAbs))

private theorem interval {v : Int} {lo hi : Nat}
    (bounds : lo*(scale:Int) ≤ v ∧ v ≤ hi*(scale:Int)) :
    gap v ≤ deviation lo hi * scale := by
  have near := closest v ((lo+25000)/50000 : Nat)
  simp only [deviation,Int.ofNat_mul,scale,Nat.reducePow] at bounds near ⊢;omega

def drift (g : Segment) :=
  max (deviation g.minTravel g.natural) (deviation g.minSoft g.soft)

-- Either base-rate interval may supply the step. When a probe is
-- blocked after whole rows, only the rounding allowance remains.
theorem radius (g : Segment) (p q : Scalar) (k : Int) (need r : Nat)
    (top : p.units ≤ unit*(scale:Int)) (threshold : need*(scale:Int) ≤ p.units+2*scale)
    (arrival : gap q.units ≤ (r+2)*scale)
    (step : let v := q.units-p.units-k*50000*scale
      v.natAbs ≤ 3*scale ∨
      (g.minTravel*(scale:Int) ≤ v ∧ v ≤ g.natural*(scale:Int)) ∨
      (g.minSoft*(scale:Int) ≤ v ∧ v ≤ g.soft*(scale:Int))) :
    gap p.units ≤ (min 25000 (min (unit-need) (r+drift g))+2)*scale := by
  let v := q.units-p.units-k*50000*scale
  have travel : gap v ≤ drift g * scale := by
    rcases step with stopped|natural|soft
    · have near := (closest v 0).2
      simp only [Int.zero_mul,Int.sub_zero] at near
      have least : 3 ≤ deviation g.minTravel g.natural :=
        Nat.le_min.mpr ⟨by decide,Nat.le_max_left ..⟩
      have floor : 3 ≤ drift g := Nat.le_trans least (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans near stopped) (Nat.mul_le_mul_right _ floor)
    · exact Nat.le_trans (interval natural) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
    · exact Nat.le_trans (interval soft) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
  have row := closest p.units 20
  have grid := (closest p.units (nearest q.units-nearest v-k)).2
  have delta : v = q.units-p.units-k*50000*scale := rfl
  unfold gap at arrival travel
  simp only [unit,scale,Nat.reducePow] at top threshold arrival travel row grid delta ⊢;omega

end Grid

-- A missing route table means that instant shifts or the domain of
-- the rate estimate prohibit this extra rejection. Unindexed targets
-- can use zero steps (no rejection).
structure Stage where
  high : Target → Int
  steps : Target → Nat
  holdRows : Option Nat

structure Slice where
  build : Builder
  graph : TurnTravel.Graph
  net : TurnQueue.Network
  indexed : State → Bool
  mayRecharge : Target → Bool
  boundary : Bool
  peak : Scalar
  rawResets : Nat
  horizon : Nat
  initial : Bool → Nat
  capCount : Nat
  turns : Nat → Target → Option Nat
  floors : Nat → Target → Nat
  segments : Nat → Segment
  excess : Nat
  oneRow : Bool
  stage : Option Stage := none

def Slice.cap (d : Slice) (k : Nat) := d.turns (min k (d.capCount-1))
def Slice.hard (d : Slice) (u : Agenda.Window) := decide (u.root.1.safe.val ≤ d.horizon)

-- Reads are restricted to elapsed-independent data from the current
-- slice. The floor for a vertex only decreases as new arrivals are added.
structure Profile (d : Slice) : Prop where
  soft : ∀ n, 1 ≤ n → n ≤ 10 → (d.segments n).natural ≤ (d.segments n).soft
  floors : ∀ i, i+1 < d.build.floors → ∀ v, d.floors (i+1) v ≤ d.floors i v

private theorem Profile.later {d : Slice} (profile : Profile d) (i j : Nat)
    (le : i ≤ j) (lt : j < d.build.floors) (v : Target) : d.floors j v ≤ d.floors i v := by
  induction j with
  | zero => rw [show i = 0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same];exact Nat.le_refl _
    · exact Nat.le_trans (profile.floors j lt v) (ih (by omega) (by omega))

def threshold (s : State) (n : Nat) :=
  let phase := (s.body.y - int s.body.y.floor)*1000000 + 2
  n == 0 || decide (n < impossible ∧ (n:Int)*scale ≤ phase.units)

theorem threshold_word (s : State) (n : Nat) (word : n ≤ impossible) :
    let phase := (s.body.y - int s.body.y.floor)*1000000 + 2
    threshold s n = (n == 0 || (n != impossible && decide (int n ≤ phase))) := by
  have units : (int n).units = (n:Int)*scale := by
    have eq := round_interval ((n:Int)*scale) 1 ((n:Int)*1048576) ((n:Int)*1048576) (by decide)
    change (round ((n:Int)*scale) 1).units = _
    simp [impossible,scale,quantum] at word eq ⊢;omega
  let phase := (s.body.y - int s.body.y.floor)*1000000 + 2
  change threshold s n = (n == 0 || (n != impossible && decide ((int n).units ≤ phase.units)))
  rw [units]
  have bound : n < impossible ↔ n ≠ impossible := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [threshold,phase,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,bound]

def Need.allows (need : Need) (s : State) :=
  threshold s (if s.body.total.val > 30 then need.immune else need.fresh)

def Need.le (x y : Need) := x.fresh ≤ y.fresh ∧ x.immune ≤ y.immune

instance (x y : Need) : Decidable (x.le y) := by unfold Need.le;infer_instance

private theorem Need.refl (x : Need) : x.le x := ⟨Nat.le_refl _,Nat.le_refl _⟩

private theorem Need.le.keep {x y : Need} (h : x.le y) (s : State) (ok : y.allows s) :
    x.allows s := by
  have lo : ∀ a b, a ≤ b → threshold s b → threshold s a := by
    intro a b le
    simp only [threshold,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,scale,Nat.reducePow]
    omega
  unfold Need.allows at ok ⊢
  split at ok <;> rename_i k
  · rw [if_pos k];exact lo _ _ h.2 ok
  · rw [if_neg k];exact lo _ _ h.1 ok

theorem Need.not_never {x : Need} {s : State} (ok : x.allows s) : x ≠ never := by
  rintro rfl
  simp [Need.allows,threshold,never,impossible] at ok

def ascent (need n step : Nat) (contact : Bool) :=
  let upper := if contact then min step (n*unit+2) else step
  let required := min impossible (need+n*unit) - upper
  if required > unit then impossible else required

private theorem ascent_le {a b : Nat} (step : b ≤ a) (need rows : Nat) (contact : Bool) :
    ascent need rows a contact ≤ ascent need rows b contact := by
  unfold ascent;dsimp only
  cases contact <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    split <;> split <;> simp only [impossible,unit] at * <;> omega

def travel (m : Need) (seg : Segment) (n phase fresh immune : Nat) (floor : Bool) :=
  if !floor && n < (seg.minTravel+phase)/unit then never else
  let base := if floor || n ≥ (seg.minSoft+phase)/unit then seg.soft else seg.natural
  Need.mk (ascent m.fresh n (base+fresh) floor) (ascent m.immune n (base+immune) floor)

theorem travel_relaxes (m : Need) (seg : Segment) (n older newer fresh immune : Nat) (floor : Bool)
    (wider : newer ≤ older) (soft : seg.natural ≤ seg.soft) :
    (travel m seg n newer fresh immune floor).le (travel m seg n older fresh immune floor) := by
  let base (x : Nat) := if floor || n ≥ (seg.minSoft+x)/unit then seg.soft else seg.natural
  have mono : base older ≤ base newer := by
    cases floor <;> simp [base,unit] <;> split <;> split <;> omega
  have top (need step : Nat) : ascent need n step floor ≤ impossible := by
    cases floor <;> simp [ascent,unit,impossible] <;> split <;> omega
  unfold travel
  by_cases miss : (!floor && n < (seg.minTravel+older)/unit) = true
  · rw [if_pos miss]
    split
    · exact Need.refl _
    · exact ⟨top ..,top ..⟩
  · have ok : ¬(!floor && n < (seg.minTravel+newer)/unit) = true := by
      cases floor <;> simp [unit] at miss ⊢ <;> omega
    rw [if_neg miss,if_neg ok]
    exact ⟨ascent_le (Nat.add_le_add_right mono fresh) _ _ _,ascent_le (Nat.add_le_add_right mono immune) _ _ _⟩

-- A pre-closure contribution. Keep the elapsed-sensitive parts visible
-- rather than assuming a whole row is monotone or exact.
inductive Offer where
  | fixed (cost : Need)
  | carry (previous : Need)
  | floor (bottom : Need)
  | flight (dest : Need) (dt : Fin 10) (rows fresh immune : Nat) (contact : Bool)

def Offer.value (d : Slice) (v : Target) (a : Age) : Offer → Need
  | .fixed x => x
  | .carry x => if a.opening then never else x
  | .floor x => if d.floors a.floor v < 15 then x else never
  | .flight dest t n f i contact =>
    travel dest (d.segments (t.val+1)) n (if a.opening then d.initial v.held else 0) f i contact

-- cap and the shorter rows are identical for the two instants. SDF
-- infinity can bypass phase only on the actual bottom row; the delayed
-- floor index grants at least as many of these bypasses.
def proposals (d : Slice) (u : Agenda.Window) (r : Rows) (k : Nat) (v : Target) : List Offer :=
  if k = 0 then [Offer.fixed (if d.hard u && d.graph.goal v then any else never)] else
  match d.cap k v with
  | none => []
  | some cap =>
    let room := Timed.clearance u.world 41 v.pose
    let above := (r (k-1)).cost
    let carry := if 1 < k && d.capCount ≤ k && (d.segments 1).minTravel < unit then
        [Offer.carry (above v)] else []
    let bottom := if d.build.floors = 0 then [] else
      let dest := TurnTravel.row v room
      let cost := above dest
      if signed dest.pose.y < d.graph.highest v || d.graph.goal dest then [Offer.fixed cost]
      else [Offer.floor cost]
    let spans := if room == 0 || (1 < room && d.oneRow && cap ≤ 30) then 1 else min k 10
    carry ++ bottom ++ ((Space.values 10).map (fun t =>
      let dt := t.val+1
      let prev := (r (k-dt)).cost
      if dt > spans then [] else if prev v = any then [Offer.fixed any] else
      let seg := d.segments dt
      let beat := dt*50000
      let far := seg.soft+(cap-30)*beat
      let hit := d.graph.goal (TurnTravel.row v room)
      if !d.hard u && hit && (d.build.floors != 0 || room*unit ≤ far) then [Offer.fixed any] else
      (Space.values (room+1)).filterMap fun i =>
        let n := i.val
        let dest := TurnTravel.row v n
        let cost := prev dest
        if cost = never ∨ n > 1+far/unit then none else
        (d.cap (k-dt) dest).map fun limit =>
          let keep := signed dest.pose.y ≥ d.graph.highest v
          let boost := (if keep then min cap limit else cap)-30
          Offer.flight cost t n (min d.excess boost*beat) (boost*beat) (n == room))).join

-- The two lanes of an installed Need never exceed u32::MAX.
def Fits (m : Need) := m.le never
instance (m : Need) : Decidable (Fits m) := by unfold Fits;infer_instance

def Offer.fits : Offer → Bool
  | .fixed x | .carry x | .floor x => decide (Fits x)
  | .flight .. => true

theorem relaxed {d : Slice} (profile : Profile d) (v : Target) (o : Offer)
    (fit : o.fits) (a b : Age) (later : a.Later b)
    (valid : b.floor ≤ d.build.floors-1) :
    (o.value d v b).le (o.value d v a) := by
  cases o with
  | fixed => exact Need.refl _
  | carry x =>
    have top : x.le never := of_decide_eq_true fit
    simp only [Offer.value]
    split <;> split <;> first | exact Need.refl _ | exact top |
      exact False.elim (by apply ‹¬a.opening = true›;exact later.1 (by assumption))
  | floor x =>
    have top : x.le never := of_decide_eq_true fit
    have dec : d.floors b.floor v ≤ d.floors a.floor v := by
      by_cases zero : d.build.floors = 0
      · have := later.2;rw [zero] at valid
        rw [show a.floor = b.floor by omega];exact Nat.le_refl _
      · exact profile.later _ _ later.2 (by omega) _
    simp only [Offer.value];split <;> split <;> first | exact Need.refl _ | exact top | omega
  | flight dest dt n f i contact =>
    apply travel_relaxes
    · split <;> split <;> first | omega |
        exact False.elim (by apply ‹¬a.opening = true›;exact later.1 (by assumption))
    · exact profile.soft _ (by omega) (by omega)

variable {d : Slice} {u : Agenda.Window} {x y : State} {k : Nat}

def capOK (d : Slice) (k : Nat) (s : State) :=
  match d.cap k s.target with
  | none => false
  | some n => decide (s.body.turns.val ≤ n)

def base (d : Slice) (r : Rows) (k : Nat) (s : State) :=
  !d.indexed s || (capOK d k s && ((r k).cost s.target).allows s)

def elapsed (u : Agenda.Window) (s : State) := here s - here u.root.1

def flag (r : Rows) (k : Nat) (s : State) := !(r k).holdOnly || s.held

-- Two separate finite tests: a physical departure must have a proposal
-- at its *actual* age. The computed row must absorb all proposals at its
-- *stored* age. Neither test quantifies over continuation tapes.
def proposed (u : Agenda.Window) (d : Slice) (r : Rows) (k : Nat) (s : State) :=
  let a := age d.build.floors (elapsed u s)
  !d.indexed s || (capOK d k s && (proposals d u r k s.target).any fun o =>
    (o.value d s.target a).allows s)

def stored (u : Agenda.Window) (d : Slice) (r : Rows) (k : Nat) (a : Age) (s : State) :=
  if !d.indexed s then flag r k s else
  !capOK d k s || (proposals d u r k s.target).all fun o =>
    let b := o.value d s.target a
    o.fits && decide (((r k).cost s.target).le b) && (decide (b = never) || flag r k s)

theorem receive (profile : Profile d) (ageOK : (age d.build.floors (elapsed u x)).Later (clock k))
    (valid : (clock k).floor ≤ d.build.floors-1)
    (inbox : stored u d r k (clock k) x) (send : proposed u d r k x) :
    base d r k x ∧ flag r k x := by
  cases idx : d.indexed x with
  | false => simpa [stored,base,idx] using inbox
  | true =>
    simp only [proposed,idx,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.any_eq_true] at send
    obtain ⟨ok,o,mem,permit⟩ := send
    simp only [stored,idx,ok,Bool.not_true,Bool.false_eq_true,if_false,
      Bool.false_or,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at inbox
    obtain ⟨⟨fit,bound⟩,held⟩ := inbox o mem
    have late := (relaxed profile x.target o fit _ _ ageOK valid).keep x permit
    refine ⟨?_,held.resolve_left (Need.not_never late)⟩
    simp only [base,idx,ok,Bool.not_true,Bool.false_or,Bool.true_and]
    exact bound.keep x late

def Need.before (m : Need) (must : Bool) : TurnQueue.Edge → Need
  | .turn | .shift | .slam => m
  | .kick => if m.fresh ≤ 100002 then {m with fresh:=0} else if must then never else m
  | .hold | .holdSlam => if m.fresh ≤ 960002 then any else never

private def rotation (w : World) (s : State) (d : Rotation) : TurnQueue.Edge :=
  match turn w.board s.body.pose d with
  | some (_,t) => if t > 1 then .kick else .turn
  | none => .turn

def kind (w : World) (s : State) : Action → TurnQueue.Edge
  | .press .cw => rotation w s 1
  | .press .half => rotation w s 2
  | .press .ccw => rotation w s 3
  | .press .hold => if w.instant s then .holdSlam else .hold
  | .press .left | .press .right => if w.instant s then .slam else .shift
  | _ => .turn

def reset (u : Agenda.Window) (d : Slice) (k : Nat) (s : State) :=
  match d.cap k s.target with
  | none => false
  | some n => decide (0 < k) && !d.boundary && !d.mayRecharge s.target &&
      decide (u.root.1.body.total.val + n ≤ 30)

def instant (u : Agenda.Window) (d : Slice) (k : Nat) (a : Age) :=
  TurnTravel.instantAt u.world u.root.1
    (if k ≠ 0 ∧ a.opening then u.root.1.gravity else d.peak)

-- For a movement, check the transform on the real adjacent states and
-- the installed closure on the graph edge. Unknown vertices use the
-- same permissive lookup as Slice::allows.
def button (u : Agenda.Window) (d : Slice) (r : Rows) (k : Nat) (a : Age)
    (s : State) (act : Action) (q : State) :=
  if d.indexed s && (d.indexed q && decide (s.target ≠ q.target)) then
    let e := kind u.world s act
    let b := ((r k).cost q.target).before (reset u d k s) e
    capOK d k s && b.allows s &&
      (!e.enabled (instant u d k a) || decide (((r k).cost s.target).le b))
  else base d r k s

private instance (s : State) (a : Action) : Decidable (departure s a) := by
  cases a with
  | press k => cases k <;> unfold departure <;> infer_instance
  | release | wait => unfold departure;infer_instance

def edge (u : Agenda.Window) (d : Slice) (r : Rows) (k : Nat) (a : Age) (s : State) (act : Action) :=
  let q := (motion u.world).step s act
  let left := k - (here q - here s)
  let possible := if q.done then u.paid q else base d r left q
  if here s + k < here q || !possible then true else
  if departure s act then proposed u d r k s else button u d r k a s act q

-- A finite forward cover lets clients restrict checks to reachable
-- physics without putting reachability or a path oracle in the checker.
def closedAt (u : Agenda.Window) (inside : State → Bool) (s : State) :=
  actions.all fun a =>
    let q := (motion u.world).step s a
    q.done || u.last < here q || inside q

def checkAt (u : Agenda.Window) (d : Slice) (r : Rows) (k : Nat) (a : Age) (s : State) :=
  (!d.hard u && s.safe.val == 0) || (stored u d r k a s && actions.all (edge u d r k a s))

theorem instant_ok (u : Agenda.Window) (d : Slice) (s : State) (k : Nat) (a : Age)
    (sdf : TurnTravel.Sdf u.world.handling.sdf) (nn : 0 ≤ s.gravity.units)
    (peak : s.gravity.units ≤ d.peak.units)
    (opening : elapsed u s = 0 → s.gravity = u.root.1.gravity)
    (late : (age d.build.floors (elapsed u s)).Later a)
    (fast : u.world.instant s) : instant u d k a := by
  unfold instant;split
  · rename_i first
    have same := opening ((beq_iff_eq ..).mp (late.1 first.2))
    exact TurnTravel.peak_instant _ sdf (by rwa [← same]) (Int.le_refl _) same fast
  · have high := TurnTravel.peak_instant d.peak sdf nn peak rfl fast
    exact high

private theorem button_back (stamp : Age) (act : Action)
    (speed : u.world.instant x → instant u d k stamp)
    (pass : button u d r k stamp x act y) : base d r k x := by
  unfold button at pass;split at pass
  · rename_i indexed
    have idx := ((Bool.and_eq_true ..).mp indexed).1
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨cap,allowed⟩,closed⟩ := pass
    have enabled : (kind u.world x act).enabled (instant u d k stamp) := by
      have rot (n : Rotation) : (rotation u.world x n).enabled (instant u d k stamp) := by
        unfold rotation;split
        · split <;> rfl
        · rfl
      cases act with
      | wait | release => rfl
      | press key =>
        cases key with
        | left | right | hold =>
          simp only [kind];split
          · exact speed (by assumption)
          · rfl
        | cw | ccw | half => exact rot _
        | drop | soft => rfl
    have le := closed.resolve_left (by simp [enabled])
    simp only [base,idx,cap,Bool.not_true,Bool.false_or,Bool.true_and]
    exact le.keep x allowed
  · exact pass

-- Safety is a bound in positive segments, not in key presses. It does
-- not depend on a regular root or on the existence of a graph vertex.
theorem safety (w : World) (s : State) (l : List Action) :
    let q := play w s l
    here s + s.safe.val ≤ here q + q.safe.val := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    apply Nat.le_trans _ (ih ((motion w).step s a))
    cases done : s.done
    · cases a with
      | press k =>
        simp only [motion,Motion.step,here,press_clock,(Timed.press_safety w s done k).1,Nat.le_refl]
      | release k =>
        cases k <;> try exact Nat.le_refl _
        simp only [motion,Motion.step,done,Bool.false_eq_true,if_false];exact Nat.le_refl _
      | wait t =>
        cases legal : legalCut s t
        · simp only [motion,Motion.step,gravity,legal,Bool.not_false,Bool.or_true,if_true,Nat.le_refl]
        · have sync : Timed.Aligned s s := ⟨rfl,rfl,Nat.le_refl _⟩
          have step := (sync.advanced w t done legal).2.2
          simp only [Timed.advance,cap] at step
          simp only [motion,Motion.step,here,gravity_clock w s t done legal,endTick];omega
    · rw [show (motion w).step s a = s from Dominance.stopped w s [a] done];exact Nat.le_refl _

theorem hard_enabled (d : Slice) (horizon : u.last ≤ here u.root.1 + d.horizon)
    (reach : u.reached x) (early : here x ≤ u.last) (gate : x.safe.val = 0) : d.hard u := by
  obtain ⟨l,rfl⟩ := reach
  have le := safety u.world u.root.1 l
  exact decide_eq_true (by dsimp only at le;omega)

-- Check all local obligations on a finite live cover. The table may be
-- much larger than the actual search. No optimal or accepting paths are
-- supplied to the check, and false-positive labels are allowed.
def checkState (u : Agenda.Window) (d : Slice) (r : Rows) (clock : Nat → Age)
    (inside : State → Bool) (s : State) :=
  closedAt u inside s && decide (u.root.1.gravity.units ≤ s.gravity.units ∧ s.gravity.units ≤ d.peak.units ∧
    (elapsed u s = 0 → s.gravity = u.root.1.gravity) ∧
    blocked u.world.board s.body.pose = false ∧ 0 ≤ s.body.locking.units) &&
  (Space.values (u.last-here s+1)).all fun (i : Fin (u.last-here s+1)) =>
    decide (here s+i.val < u.first) || checkAt u d r i.val (clock i.val) s

def check (u : Agenda.Window) (d : Slice) (r : Rows) (clock : Nat → Age) (xs : List State) :=
  decide (u.root.1 ∈ xs) && xs.all fun s =>
    s.done || u.last < here s || checkState u d r clock (fun v => decide (v ∈ xs)) s

structure Local (u : Agenda.Window) (d : Slice) (r : Rows) (clock : Nat → Age)
    (inside : State → Bool) : Prop where
  start : inside u.root.1
  test : ∀ s, inside s → s.done = false → here s ≤ u.last → checkState u d r clock inside s

theorem checked {xs : List State} (pass : check u d r clock xs) :
    Local u d r clock (fun s => decide (s ∈ xs)) := by
  obtain ⟨root,all⟩ := (Bool.and_eq_true ..).mp pass
  refine ⟨root,fun s h live time => ?_⟩
  have test := List.all_eq_true.mp all s (of_decide_eq_true h)
  simpa [live,Nat.not_lt_of_ge time] using test

variable {inside : State → Bool}

theorem Local.contains (ok : Local u d r clock inside) (reach : u.reached x)
    (live : x.done = false) (time : here x ≤ u.last) : inside x := by
  obtain ⟨l,rfl⟩ := reach
  suffices ∀ s, inside s → (play u.world s l).done = false → here (play u.world s l) ≤ u.last →
      inside (play u.world s l) from this _ ok.start live time
  clear live time
  induction l with
  | nil => exact fun _ h _ _ => h
  | cons a tail ih =>
    intro s mem on last
    let q := (motion u.world).step s a
    apply ih q _ on last
    have date : here q ≤ u.last := Nat.le_trans (Agenda.lower u.world q tail) last
    have active : q.done = false := by
      cases stop : q.done
      · rfl
      · change (tail.foldl (motion u.world).step q).done = false at on
        rw [Dominance.stopped _ _ _ stop,stop] at on;cases on
    rcases action_cases (motion u.world) s a with listed|same
    · have current : s.done = false := by
        cases e : s.done
        · rfl
        · have same : q = s := Dominance.stopped u.world s [a] e
          rw [same,e] at active;cases active
      have stamp := Nat.le_trans (Agenda.lower u.world s [a]) date
      have closed := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp (ok.test s mem current stamp)).1).1
      have visits := List.all_eq_true.mp closed a listed
      change (q.done || decide (u.last < here q) || inside q) = true at visits
      simpa [active,Nat.not_lt.mpr date] using visits
    · rwa [show q = s from same]

structure Context (u : Agenda.Window) (d : Slice) : Prop where
  horizon : u.last ≤ here u.root.1 + d.horizon
  shape : Profile d
  sdf : TurnTravel.Sdf u.world.handling.sdf
  positive : 0 ≤ u.root.1.gravity.units

structure Dated (p : Builder) (clock : Nat → Age) (limit : Nat) : Prop where
  late : Compatible p clock limit
  clipped : ∀ k, (clock k).floor ≤ p.floors-1

theorem tight_dated (p : Builder) (n : Nat) : Dated p (p.tight n) n :=
  ⟨tight_compatible p n,fun _ => Nat.min_le_right ..⟩

theorem loose_dated (p : Builder) (n : Nat) : Dated p p.stable n :=
  ⟨stable_compatible p n,fun _ => Nat.min_le_right ..⟩

private theorem single (ctx : Context u d) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (u.last-here u.root.1))
    (mem : inside x) (live : x.done = false) (gate : x.safe.val = 0 → d.hard u)
    (act : Action) (left : Nat)
    (startAt : here u.root.1 ≤ here x) (lo : u.first ≤ here x + left) (hi : here x + left ≤ u.last)
    (time : here y ≤ here x + left) (step : (motion u.world).step x act = y)
    (child : (if y.done then u.paid y else base d r (left-(here y-here x)) y) = true) :
    base d r left x ∧ (departure x act → flag r left x) := by
  have pass := ok.test x mem live (by omega)
  obtain ⟨guards,all⟩ := (Bool.and_eq_true ..).mp pass
  obtain ⟨start,peak,opening,_⟩ := of_decide_eq_true ((Bool.and_eq_true ..).mp guards).2
  have atRow := List.all_eq_true.mp all ⟨left,by omega⟩ (Space.mem_values _)
  have tests : checkAt u d r left (clock left) x :=
    ((Bool.or_eq_true ..).mp atRow).resolve_left (fun h => Nat.not_lt_of_ge lo (of_decide_eq_true h))
  have checked := ((Bool.or_eq_true ..).mp tests).resolve_left (by
    intro bad
    have yes := gate ((beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp bad).2)
    simp [yes] at bad)
  by_cases listed : act ∈ actions
  · have rule := List.all_eq_true.mp ((Bool.and_eq_true ..).mp checked).2 act listed
    have later := dated.late (elapsed u x) left (by unfold elapsed;omega)
    simp only [edge,step,child,decide_eq_false (Nat.not_lt_of_ge time),Bool.false_or,
      Bool.not_true,Bool.false_eq_true,if_false] at rule
    split at rule <;> rename_i dep
    · have hit := receive ctx.shape later (dated.clipped _) ((Bool.and_eq_true ..).mp checked).1 rule
      exact ⟨hit.1,fun _ => hit.2⟩
    · have speed := instant_ok u d x left (clock left) ctx.sdf (Int.le_trans ctx.positive start)
        peak opening later
      exact ⟨button_back _ _ speed rule,fun h => False.elim (dep h)⟩
  · have same : y = x := step.symm.trans ((action_cases (motion u.world) x act).resolve_left listed)
    rw [same] at child
    have idle : ¬departure x act := by
      cases act with
      | press k => cases k <;> simp [departure] <;> intro _ <;> exact listed (by decide)
      | release k => exact id
      | wait k => exact fun _ => listed ((by decide : ∀ i, Action.wait i ∈ actions) k)
    refine ⟨?_,fun h => False.elim (idle h)⟩
    simpa only [Nat.sub_self,Nat.sub_zero,live,Bool.false_eq_true,if_false] using child

-- A bound at any later cut suffices. In particular, a successful suffix
-- need not be padded with artificial waits to consume this whole budget.
theorem propagate (ctx : Context u d) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (u.last-here u.root.1))
    (reach : u.reached x) (live : x.done = false) {t : Nat} {l : List Action}
    (win : u.Win x l t) (cut : Nat) (lower : u.first ≤ cut) (time : t ≤ cut) (hi : cut ≤ u.last) :
    base d r (cut-here x) x ∧
      (∀ a tail, l = a::tail → departure x a → flag r (cut-here x) x) := by
  induction l generalizing x with
  | nil =>
    have yes : x.locked = true := win.1
    simp [State.done,yes] at live
  | cons a tail ih =>
    let y := (motion u.world).step x a
    have child : u.Win y tail t := win
    have earlier : here x ≤ here y := Agenda.lower u.world x [a]
    have before : here y ≤ t := child.after
    have start : here u.root.1 ≤ here x := by
      obtain ⟨xs,rfl⟩ := reach;exact Agenda.lower ..
    have mem := ok.contains reach live (by omega)
    have step : (if y.done then u.paid y else base d r ((cut-here x)-(here y-here x)) y) = true := by
      split
      · rename_i done
        unfold Agenda.Window.Win play at child
        rw [Dominance.stopped _ _ _ done] at child
        exact (Bool.and_eq_true ..).mpr ⟨child.1,child.2.1⟩
      · rename_i alive
        rw [show (cut-here x)-(here y-here x) = cut-here y by omega]
        exact (ih (reach.extend [a]) ((Bool.not_eq_true ..).mp alive) child).1
    have gate := hard_enabled d ctx.horizon reach (by omega)
    obtain ⟨mark,hold⟩ := single ctx ok dated mem live gate a (cut-here x) start
      (by omega) (by omega) (by omega) (show (motion u.world).step x a = y from rfl) step
    refine ⟨mark,?_⟩
    intro b xs eq
    cases eq;exact hold

end FirstLock.Suffix
