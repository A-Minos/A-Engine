import ResetClock

/- The timer is not on the millionth grid. After a reset (or the
   restored value) it gains independently rounded segment durations.
   Count only beats charged on a blocked probe, not beats in flight. -/
namespace FirstLock.TimerRange
open Scalar Agenda TimerPrecision

theorem growth (s : State) (d : Fin 10) (x : Scalar) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ x.units) (hi : x.units ≤ 30*(scale:Int)) :
    99*((d.val:Int)+1)*scale ≤ 1000*((x+duration s d).units-x.units) := by
  have h := (increment s d x aligned lo hi).1
  simp only [drift,unit,scale,Nat.reducePow] at h ⊢;omega

-- A zero origin also has the tighter, per-beat word interval.
private def Charged (b x : Scalar) (n : Nat) :=
  Band b x n ∧ (b = 0 → ResetClock.Fits x n)

private theorem start (b : Scalar) : Charged b b 0 :=
  ⟨Band.start _,fun z => z.symm ▸ ResetClock.start⟩

-- A restored clock may start between beats. The bounds still hold;
-- only the narrower encoding needs a whole number of charged beats.
private structure Range (root : State) (t : Nat) (x : Scalar) : Prop where
  lo : 0 ≤ x.units
  hi : x.units ≤ 30*(scale:Int)
  origin : root.now.val%5 = 0 → ∃ b n, (b = 0 ∨ b = root.body.locking) ∧
    here root+n ≤ t ∧ Charged b x n

variable {x : Scalar} {w : World} {root s : State} {t : Nat}

private theorem Range.reset (h : Range root t x) : Range root t 0 := by
  refine ⟨by decide,by decide,fun grid => ?_⟩
  obtain ⟨_,_,_,le,_⟩ := h.origin grid
  exact ⟨0,0,.inl rfl,by omega,start _⟩

private theorem Range.later (h : Range root t x) (d : Fin 10) : Range root (t+d.val+1) x := by
  refine ⟨h.lo,h.hi,fun grid => ?_⟩
  obtain ⟨b,n,base,le,band⟩ := h.origin grid
  exact ⟨b,n,base,by omega,band⟩

private theorem Range.add (h : Range root t x) (d : Fin 10)
    (aligned : root.now.val%5 = 0 → s.now.val%5 = 0)
    (stay : ¬ x+duration s d > 30) : Range root (t+d.val+1) (x+duration s d) := by
  change ¬ (30:Scalar).units < (x+duration s d).units at stay
  rw [show (30:Scalar).units = 30*(scale:Int) by decide] at stay
  refine ⟨?_,Int.not_lt.mp stay,?_⟩
  · exact Int.le_trans (by decide : 0 ≤ (round 0 1).units)
      (Dominance.round_le (Int.le_refl _) (Int.add_nonneg h.lo (Dominance.elapsed s d)) (by decide))
  · intro grid
    obtain ⟨b,n,base,le,hx⟩ := h.origin grid
    have next := hx.1.add s d (aligned grid) h.lo h.hi
    refine ⟨b,n+d.val+1,base,by omega,next,fun z => ?_⟩
    apply ResetClock.add (hx.2 z) s d (aligned grid) _ (Int.not_lt.mp stay)
    have low := next.coarse.2.1
    rw [z,unit_zero] at low
    simp only [scale,drift,unit,Nat.reducePow] at low stay;omega

-- Passing a record low changes counters, but does not clear the timer.
private theorem falling {b c : Body} {d : Scalar} (step : fallStep w b d = some c) :
    c.locking = b.locking := by
  unfold fallStep at step
  cases e : fallMotion w b.pose b.y d with
  | none => rw [e] at step;cases step
  | some pair =>
    rw [e] at step
    have hit : b.recordFall pair.1 pair.2 = c := Option.some.inj step
    rw [← hit];unfold Body.recordFall;split <;> rfl

private theorem slammed (w : World) (n : Nat) (b : Body) :
    (slam w n b).locking = b.locking := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [slam]
    cases step : fallStep w b 1 with
    | none => rfl
    | some c => exact (ih c).trans (falling step)

private theorem Range.press (h : Range root t s.body.locking) (w : World) (k : Key) :
    Range root t (FirstLock.press w s k).body.locking := by
  unfold FirstLock.press;split
  · exact h
  · cases k <;> simp only [shift,rotate,swap,lock,Body.turn,Body.resetDelay,Body.moved,slammed]
    all_goals repeat' first | exact h | exact h.reset | split | rw [slammed]

private theorem Range.fall (d : Fin 10) (aligned : root.now.val%5 = 0 → s.now.val%5 = 0) (q : State)
    (h : Range root t q.body.locking) (force : Bool) (n : Nat) (distance : Scalar)
    (on : (descend w (duration s d) force n distance q).done = false) :
    Range root (t+d.val+1) (descend w (duration s d) force n distance q).body.locking := by
  induction n generalizing q distance with
  | zero => exact h.later d
  | succ n ih =>
    rw [descend] at on ⊢
    split
    · exact h.later d
    · rename_i pos
      rw [if_neg pos] at on
      dsimp only at on ⊢
      cases step : fallStep w q.body (if distance < 1 then distance else 1) with
      | none =>
        rw [step] at on;dsimp only at on ⊢
        split at on
        · cases on
        · rename_i stay
          rw [if_neg stay]
          simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at stay
          exact h.add d aligned stay.1.1
      | some b =>
        rw [step] at on
        dsimp only at on ⊢
        apply ih _ _ _ on
        split <;> simp only [falling step] <;> exact h

private theorem Range.wait (h : Range root (here s) s.body.locking)
    (aligned : root.now.val%5 = 0 → s.now.val%5 = 0)
    (d : Fin 10) (on : (gravity w s d).done = false) :
    Range root (here (gravity w s d)) (gravity w s d).body.locking := by
  cases active : s.done with
  | true => simp only [gravity,active,Bool.true_or,if_true];exact h
  | false =>
    cases cut : legalCut s d with
    | false => simp only [gravity,cut,Bool.not_false,Bool.or_true,if_true];exact h
    | true =>
      rw [show here (gravity w s d) = here s+d.val+1 by
        simp only [here,gravity_clock _ _ _ active cut,endTick];omega]
      let q := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
      let force := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
      have fall := Range.fall (w:=w) d aligned q h force 41 (fallDistance w s (duration s d) force)
      simp only [gravity,active,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false] at on ⊢
      split at on <;> rename_i test
      · rw [if_pos test];exact fall on
      · rw [if_neg test];exact fall on

-- Each legal wait consumes one safe level and advances one to ten beats.
private def Clock (root s : State) :=
  (root.now.val%5 = 0 → s.now.val%5 = 0) ∧
  here root + root.safe.val ≤ here s + s.safe.val ∧
  (0 < s.safe.val → here s + 10*s.safe.val ≤ here root + 10*root.safe.val)

private theorem Clock.start (s : State) : Clock s s := ⟨id,Nat.le_refl _,fun _ => Nat.le_refl _⟩

private theorem Clock.step (h : Clock root s) (w : World) (a : Action) :
    Clock root ((motion w).step s a) := by
  cases a with
  | release k =>
    cases k <;> try exact h
    simp only [motion,Motion.step];split <;> exact h
  | press k =>
    cases on : s.done
    · simpa only [Clock,here,motion,Motion.step,press_clock,(Timed.press_safety w s on k).1] using h
    · simpa only [motion,Motion.step,press,on,if_true] using h
  | wait d =>
    change Clock root (gravity w s d)
    cases on : s.done
    · cases cut : legalCut s d
      · simpa [gravity,cut] using h
      have safe : (gravity w s d).safe.val = s.safe.val-1 := by
        simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
        split <;> simp only [(Timed.fixed_clock ..).2,cap] <;> omega
      unfold Clock here
      rw [gravity_clock _ _ _ on cut,endTick,Nat.mul_mod_left,safe]
      refine ⟨fun _ => rfl,?_,fun pos => ?_⟩
      · have fast := h.2.1
        unfold here at fast;omega
      · have slow := h.2.2 (by omega)
        unfold here at slow;omega
    · simpa [gravity,on] using h

private theorem Clock.path (h : Clock root s) (w : World) (l : List Action) :
    Clock root (play w s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons a _ ih => exact ih (h.step w a)

theorem unlocked (w : World) (s : State) (l : List Action)
    (late : here s + 60 < here (play w s l)) : (play w s l).safe.val = 0 := by
  cases Nat.eq_zero_or_pos (play w s l).safe.val with
  | inl z => exact z
  | inr pos => have := ((Clock.start s).path w l).2.2 pos;omega

-- At fixed age the remaining levels form an interval. Subtract the
-- unavoidable minimum for this root, so the initial cut needs one slot.
def safeCode (s q : State) := q.safe.val - (s.safe.val - (here q - here s))

def safeWidth (age : Nat) := min age 7 - (age+9)/10 + 1

theorem safe_window {age last : Nat} (le : age ≤ last) : safeWidth age ≤ min last 6 + 1 := by
  unfold safeWidth;omega

theorem safe_lt (w : World) (s : State) (l : List Action) :
    safeCode s (play w s l) < safeWidth (here (play w s l) - here s) := by
  by_cases z : (play w s l).safe.val = 0
  · unfold safeCode safeWidth;omega
  have := ((Clock.start s).path w l).2.2 (by omega)
  have := lower w s l
  unfold safeCode safeWidth;omega

theorem safe_inj (w : World) (s : State) (l r : List Action)
    (times : (play w s l).now = (play w s r).now)
    (eq : safeCode s (play w s l) = safeCode s (play w s r)) :
    (play w s l).safe = (play w s r).safe := by
  have a := ((Clock.start s).path w l).2.1
  have b := ((Clock.start s).path w r).2.1
  simp only [safeCode,here,times] at a b eq
  apply Fin.ext;omega

private theorem Range.path (h : Range root (here s) s.body.locking) (clock : Clock root s)
    (l : List Action) (on : (play w s l).done = false) :
    Range root (here (play w s l)) (play w s l).body.locking := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    let q := (motion w).step s a
    have live : q.done = false := by
      change (l.foldl (motion w).step q).done = false at on
      cases done : q.done
      · rfl
      · rw [Dominance.stopped _ _ _ done,done] at on;cases on
    apply ih _ (clock.step w a) on
    cases a with
    | wait d => exact h.wait clock.1 d live
    | press k => simpa only [here,motion,Motion.step,press_clock] using h.press w k
    | release k =>
      cases k <;> try exact h
      simp only [motion,Motion.step];split <;> exact h

private theorem reach (w : World) (s : State) (l : List Action)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (on : (play w s l).done = false) : Range s (here (play w s l)) (play w s l).body.locking :=
  Range.path ⟨lo,hi,fun _ => ⟨s.body.locking,0,.inr rfl,Nat.le_refl _,start _⟩⟩
    (Clock.start s) l on

theorem bounded (w : World) (s : State) (l : List Action)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (on : (play w s l).done = false) :
    0 ≤ (play w s l).body.locking.units ∧ (play w s l).body.locking.units ≤ 30*(scale:Int) := by
  have h := reach w s l lo hi on
  exact ⟨h.lo,h.hi⟩

-- Select a canonical origin when the bands overlap. Rounding to the
-- nearest beat only selects a band; the residue distinguishes its words.
private def beats (b x : Scalar) :=
  min 300 ((10*(x.units-b.units)+(scale:Int)/2)/(scale:Int)).toNat

private theorem counted {b : Scalar} {n : Nat} (lo : 0 ≤ b.units) (hi : x.units ≤ 30*(scale:Int))
    (h : Band b x n) : beats b x = n := by
  obtain ⟨_,low,up⟩ := h.coarse
  let t := 10*(x.units-b.units)+(scale:Int)/2
  have bounds : (n:Int) ≤ t/(scale:Int) ∧ t/(scale:Int) < (n:Int)+1 ∧ n ≤ 300 := by
    rw [Int.le_ediv_iff_mul_le (by decide : 0 < (scale:Int)),
      Int.ediv_lt_iff_lt_mul (by decide : 0 < (scale:Int))]
    simp only [t,drift,unit,scale,Nat.reducePow] at low up hi ⊢;omega
  change min 300 (t/(scale:Int)).toNat = n
  rw [show t/(scale:Int) = (n:Int) by omega,Int.toNat_ofNat,Nat.min_eq_right bounds.2.2]

private def Fits (s q : State) (b : Scalar) :=
  let n := beats b q.body.locking
  here s+n ≤ here q ∧ Charged b q.body.locking n

private instance (s q : State) : Decidable (Fits s q 0) := by
  unfold Fits Charged;infer_instance

-- Prefer the zero band whenever it fits in the elapsed time. This tag
-- need not say which reset actually occurred.
def restarted (s q : State) : Bool := decide (Fits s q 0)

theorem restarted_of_zero (w : World) (s : State) (pre post : List Action)
    (aligned : s.now.val%5 = 0) (live : (play w s (pre++post)).done = false)
    (zero : (play w s pre).body.locking = 0) : restarted s (play w s (pre++post)) = true := by
  rw [show play w s (pre++post) = play w (play w s pre) post by
    simp only [play,List.foldl_append]] at live ⊢
  have h := reach w (play w s pre) post (by rw [zero];decide) (by rw [zero];decide) live
  obtain ⟨b,n,base,le,band⟩ := h.origin (((Clock.start s).path w pre).1 aligned)
  have bz : b = 0 := base.elim id (fun eq => eq.trans zero)
  subst b
  apply decide_eq_true
  unfold Fits
  rw [counted (by decide) h.hi band.1]
  exact ⟨Nat.le_trans (Nat.add_le_add_right (lower w s pre) n) le,band⟩

private def base (s q : State) := if restarted s q then 0 else s.body.locking

private theorem selected {q : State} (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ s.body.locking.units) (h : Range s (here q) q.body.locking) :
    0 ≤ (base s q).units ∧ Fits s q (base s q) := by
  simp only [base,restarted,decide_eq_true_eq];split
  · exact ⟨by decide,by assumption⟩
  · rename_i no
    obtain ⟨b,n,rfl|rfl,le,band⟩ := h.origin aligned
    · apply False.elim;apply no
      unfold Fits;rw [counted (by decide) h.hi band.1];exact ⟨le,band⟩
    · refine ⟨lo,?_⟩
      unfold Fits;rw [counted lo h.hi band.1];exact ⟨le,band⟩

-- The zero-beat band is a single saved word, not a full residue class.
def laneWidth (zero : Bool) := if zero then ResetClock.width else 1+300*residue

-- No charged beat means the exact restored word, even for negative zero.
def stride (zero : Bool) (age : Nat) :=
  if zero then ResetClock.stride age else min age 300 * residue + 1

def ageWidth (zero : Bool) (age : Nat) := safeWidth age * stride zero age

private theorem stride_mono (zero : Bool) {a b : Nat} (le : a ≤ b) :
    stride zero a ≤ stride zero b := by
  unfold stride;split
  · exact ResetClock.stride_mono le
  · unfold residue;omega

-- The stride grows while the number of safe levels can shrink. For
-- each extra level, take its latest possible cut up to the deadline.
private def peak (zero : Bool) (last : Nat) : Nat → Nat
  | 0 => stride zero last
  | k+1 => max (peak zero last k)
      ((min (last-1) (k+1)+1) * stride zero (min last ((6-k)*10)))

def windowWidth (zero : Bool) (last : Nat) := peak zero (min last 300) 6

private theorem peak_mono (zero : Bool) {a b : Nat} (le : a ≤ b) (k : Nat) :
    peak zero a k ≤ peak zero b k := by
  induction k with
  | zero => exact stride_mono zero le
  | succ k ih =>
    rw [peak,peak]
    have := Nat.mul_le_mul (show min (a-1) (k+1)+1 ≤ min (b-1) (k+1)+1 by omega)
      (stride_mono zero (show min a ((6-k)*10) ≤ min b ((6-k)*10) by omega))
    omega

theorem window_mono (zero : Bool) {a b : Nat} (le : a ≤ b) :
    windowWidth zero a ≤ windowWidth zero b :=
  peak_mono zero (by omega) _

private theorem peak_bound (zero : Bool) {age last : Nat} (le : age ≤ last) (k : Nat)
    (levels : safeWidth age ≤ k+1) : ageWidth zero age ≤ peak zero last k := by
  induction k with
  | zero =>
    rw [peak,ageWidth]
    simpa using Nat.mul_le_mul levels (stride_mono zero le)
  | succ k ih =>
    rw [peak]
    by_cases small : safeWidth age ≤ k+1
    · exact Nat.le_trans (ih small) (Nat.le_max_left ..)
    apply Nat.le_trans _ (Nat.le_max_right ..)
    unfold safeWidth at levels small
    exact Nat.mul_le_mul (by unfold safeWidth;omega) (stride_mono zero (by omega))

theorem age_window (zero : Bool) {age last : Nat} (le : age ≤ last) :
    ageWidth zero age ≤ windowWidth zero last := by
  have cap : ageWidth zero age = ageWidth zero (min age 300) := by
    by_cases young : age ≤ 300
    · rw [Nat.min_eq_left young]
    rw [Nat.min_eq_right (by omega)]
    have done : safeWidth age = 1 := by unfold safeWidth;omega
    simp only [ageWidth,done,stride,ResetClock.stride,Nat.min_eq_right (show 300 ≤ age by omega)]
    rfl
  rw [cap]
  exact peak_bound zero (by omega) _ (by unfold safeWidth;omega)

set_option maxRecDepth 4096 in
theorem window_le (zero : Bool) (last : Nat) : windowWidth zero last ≤ laneWidth zero :=
  Nat.le_trans (peak_mono zero (Nat.min_le_right last 300) 6) (by cases zero <;> decide)

theorem age_le (zero : Bool) (age : Nat) : ageWidth zero age ≤ laneWidth zero :=
  Nat.le_trans (age_window zero (Nat.le_refl age)) (window_le zero age)

set_option maxRecDepth 4096 in
theorem window_lt (zero : Bool) {last : Nat} (short : last < 300) :
    windowWidth zero last < laneWidth zero :=
  Nat.lt_of_le_of_lt (window_mono zero (show last ≤ 299 by omega)) (by cases zero <;> decide)

theorem age_lt (zero : Bool) {age : Nat} (short : age < 300) : ageWidth zero age < laneWidth zero :=
  Nat.lt_of_le_of_lt (age_window zero (Nat.le_refl age)) (window_lt zero short)

private def index (s q : State) :=
  if restarted s q then ResetClock.index q.body.locking (beats 0 q.body.locking)
  else
    let n := beats (base s q) q.body.locking
    if n = 0 then 0 else (n-1)*residue + q.body.locking.bits.val%residue + 1

def code (s q : State) :=
  safeCode s q * stride (restarted s q) (here q-here s) + index s q

private theorem fromZero {q : State} (h : restarted s q) :
    let n := beats 0 q.body.locking
    ResetClock.Fits q.body.locking n ∧ n ≤ here q - here s ∧ n ≤ 300 := by
  obtain ⟨age,_,fit⟩ := of_decide_eq_true h
  exact ⟨fit rfl,by omega,Nat.min_le_left ..⟩

private theorem index_lt (w : World) (s : State) (l : List Action) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (live : (play w s l).done = false) :
    index s (play w s l) < stride (restarted s (play w s l)) (here (play w s l)-here s) := by
  unfold index stride;split
  · obtain ⟨fit,age,cap⟩ := fromZero ‹_›
    exact ResetClock.index_lt fit age cap
  · have age := (selected aligned lo (reach w s l lo hi live)).2.1
    dsimp only
    split
    · exact Nat.succ_pos _
    · rename_i nz
      apply Nat.succ_lt_succ
      exact Space.pair_lt (by unfold beats at age nz ⊢;omega) (Nat.mod_lt _ (by decide))

theorem code_lt_age (w : World) (s : State) (l : List Action) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (live : (play w s l).done = false) :
    code s (play w s l) < ageWidth (restarted s (play w s l)) (here (play w s l)-here s) :=
  Space.pair_lt (safe_lt w s l) (index_lt w s l aligned lo hi live)

theorem code_lt (w : World) (s : State) (l : List Action) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (live : (play w s l).done = false) :
    code s (play w s l) < laneWidth (restarted s (play w s l)) :=
  Nat.lt_of_lt_of_le (code_lt_age w s l aligned lo hi live) (age_le ..)

theorem injective (w : World) (s : State) (l r : List Action) (aligned : s.now.val%5 = 0)
    (lo : 0 ≤ s.body.locking.units) (hi : s.body.locking.units ≤ 30*(scale:Int))
    (left : (play w s l).done = false) (right : (play w s r).done = false)
    (times : (play w s l).now = (play w s r).now)
    (same : restarted s (play w s l) = restarted s (play w s r))
    (eq : code s (play w s l) = code s (play w s r)) :
    (play w s l).safe = (play w s r).safe ∧
    (play w s l).body.locking = (play w s r).body.locking := by
  have first := index_lt w s l aligned lo hi left
  have second := index_lt w s r aligned lo hi right
  unfold code at eq
  rw [same,show here (play w s l) = here (play w s r) by simp only [here,times]] at eq first
  obtain ⟨safe,key⟩ := Space.pair_inj first second eq
  refine ⟨safe_inj w s l r times safe,?_⟩
  unfold index at key
  rw [← same] at key
  split at key
  · rename_i zero
    obtain ⟨a,_,l2⟩ := fromZero zero
    obtain ⟨b,_,r2⟩ := fromZero (same.symm.trans zero)
    exact ResetClock.index_inj a l2 b r2 key
  have ha := reach w s l lo hi left
  have hc := reach w s r lo hi right
  obtain ⟨nonneg,a⟩ := selected aligned lo ha
  obtain ⟨_,c⟩ := selected aligned lo hc
  have common : base s (play w s l) = base s (play w s r) := by simp only [base,same]
  have p := a.2.1
  have q := c.2.1
  dsimp only at key
  split at key <;> split at key
  · exact (p.1 ‹_›).trans (common.trans (q.1 ‹_›).symm)
  · cases key
  · cases key
  · rename_i z other
    obtain ⟨pred,rem⟩ := Space.pair_inj (Nat.mod_lt _ (by decide : 0 < residue))
      (Nat.mod_lt _ (by decide : 0 < residue)) (Nat.succ.inj key)
    have count : beats (base s (play w s l)) (play w s l).body.locking =
        beats (base s (play w s r)) (play w s r).body.locking := by omega
    rw [← count,← common] at q
    have le := close nonneg ha.hi z p q
    have ge := close nonneg hc.hi z q p
    have bits : (play w s l).body.locking.bits = (play w s r).body.locking.bits := by
      apply Fin.ext
      unfold residue at le ge rem;omega
    exact congrArg Scalar.mk bits

end FirstLock.TimerRange
