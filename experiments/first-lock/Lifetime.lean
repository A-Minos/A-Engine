import RawPose
import Ramp
import Impact
import TimerRange

/- The game clock is unbounded by any caller-supplied search window.
   After the gravity ramp, every surviving wait advances the timer.
   Clearing it spends reset credit, a record low, or the only Hold. -/
namespace FirstLock.Lifetime
open Scalar Agenda TurnTravel

structure Source (w : World) (s : State) : Prop where
  valid : Reach.Valid w s.body
  sdf : Sdf w.handling.sdf
  rate : 0 ≤ s.gravity.units
  start : 0 ≤ s.body.locking.units
  stop : s.body.locking.units ≤ 30*(scale:Int)

variable {w : World} {s q : State}

theorem snapshot (free : blocked w.board s.body.pose = false) (row : s.body.y.ceil = s.body.pose.row)
    (sdf : Sdf w.handling.sdf) (rate : 0 ≤ s.gravity.units)
    (start : 0 ≤ s.body.locking.units) (stop : s.body.locking.units ≤ 30*(scale:Int)) : Source w s :=
  ⟨Reach.restored free row,sdf,rate,start,stop⟩

theorem Source.follow (h : Source w s) (l : List Action) (live : (play w s l).done = false) :
    Source w (play w s l) := by
  have timer := TimerRange.bounded w s l h.start h.stop live
  exact ⟨(Reach.trace h.valid l).valid,h.sdf,Ramp.nonnegative w s l h.rate,timer.1,timer.2⟩

-- The first positive segment also aligns a snapshot between input cuts.
private theorem clock (w : World) (s : State) (a : Action) :
    let q := (motion w).step s a
    q.now = s.now ∨ (q.now.val%5 = 0 ∧ here s < here q ∧ here q ≤ here s+10) := by
  cases a with
  | press k => left;exact press_clock ..
  | release k =>
    left;cases k <;> try rfl
    simp only [motion,Motion.step];split <;> rfl
  | wait d =>
    cases active : s.done
    · cases ok : legalCut s d
      · left;simp [motion,Motion.step,gravity,ok]
      · right;simp only [motion,Motion.step,here,gravity_clock w s d active ok,endTick];omega
    · left;simp [motion,Motion.step,gravity,active]

theorem grid (w : World) (s : State) (l : List Action) :
    (play w s l).now = s.now ∨ (play w s l).now.val%5 = 0 := by
  induction l generalizing s with
  | nil => exact .inl rfl
  | cons a l ih =>
    let q := (motion w).step s a
    change (play w q l).now = s.now ∨ (play w q l).now.val%5 = 0
    rcases ih q with same|endGrid
    · rw [same]
      exact (clock w s a).imp_right And.left
    · exact .inr endGrid

private theorem cross (w : World) (s : State) (l : List Action) (n : Nat)
    (lo : here s < n) (hi : n ≤ here (play w s l)) :
    ∃ pre rest, l = pre ++ rest ∧ (play w s pre).now.val%5 = 0 ∧
      n ≤ here (play w s pre) ∧ here (play w s pre) ≤ n+9 := by
  induction l generalizing s with
  | nil => exact False.elim (Nat.not_le_of_lt lo hi)
  | cons a l ih =>
    let q := (motion w).step s a
    by_cases early : here q < n
    · obtain ⟨p,r,eq,aligned,time⟩ := ih q early hi
      exact ⟨a::p,r,by rw [eq];rfl,aligned,time⟩
    · have stamp : q.now.val%5 = 0 ∧ here q ≤ here s+10 := by
        rcases clock w s a with same|⟨align,_,le⟩
        · have : here q = here s := by simp only [here,q,same]
          omega
        · exact ⟨align,le⟩
      exact ⟨[a],l,rfl,stamp.1,show n ≤ here q ∧ here q ≤ n+9 by omega⟩

-- Each unit of fuel covers a complete timer refill. Work in exact
-- binary64 units: a surviving wait earns at least 99/1000 per beat.
private def balance (s : State) :=
  (99*(here s:Int) + 30000*(Reach.fuel s:Int))*scale - 1000*s.body.locking.units

private theorem spend (h : Source w s) (aligned : s.now.val%5 = 0) (high : 400 ≤ s.gravity)
    (a : Action) (live : ((motion w).step s a).done = false) :
    balance ((motion w).step s a) ≤ balance s := by
  have limit := h.stop
  cases a with
  | press k =>
    have start : 0 ≤ (press w s k).body.locking.units := (h.follow [.press k] live).start
    obtain ⟨move,keep⟩ := Reach.button h.valid k
    have cost := move.cost
    change balance (press w s k) ≤ _
    simp only [balance,here,press_clock]
    by_cases same : Reach.fuel (press w s k) = Reach.fuel s
    · rw [same,keep same];exact Int.le_refl _
    · simp only [scale,Nat.reducePow] at limit ⊢;omega
  | release k =>
    cases done : s.done <;> cases k <;> simp [motion,Motion.step,done,balance,here,Reach.fuel]
  | wait d =>
    change balance (gravity w s d) ≤ _
    cases on : s.done
    · cases cut : legalCut s d
      · simp [gravity,cut]
      have enter (b : Body) (fall : fallStep w s.body 1 = some b) : Active w b :=
        (Reach.enter h.valid (by decide) (by decide) fall).1
      have timer := (Impact.raw h.valid.band enter on aligned cut h.sdf high live).1
      have growth := TimerRange.growth s d s.body.locking aligned h.start h.stop
      have cost : Reach.fuel (gravity w s d) ≤ Reach.fuel s := (Reach.step h.valid (.wait d)).cost
      have stamp : here (gravity w s d) = here s + (d.val+1) := by
        simp only [here,gravity_clock w s d on cut,endTick];omega
      simp only [balance,timer,stamp,scale,Nat.reducePow] at growth ⊢;omega
    · simp [gravity,on]

private theorem spent (h : Source w s) (aligned : s.now.val%5 = 0) (high : 400 ≤ s.gravity)
    (l : List Action) (live : (play w s l).done = false) : balance (play w s l) ≤ balance s := by
  induction l generalizing s with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    let q := (motion w).step s a
    have active : q.done = false := by
      cases done : q.done
      · rfl
      · change (play w q l).done = false at live
        rw [play,Dominance.stopped _ _ _ done,done] at live;cases live
    have align : q.now.val%5 = 0 := by
      rcases clock w s a with same|later
      · change q.now = _ at same;rwa [same]
      · exact later.1
    have fast : 400 ≤ q.gravity := by
      change (400:Scalar).units ≤ s.gravity.units at high
      change (400:Scalar).units ≤ q.gravity.units
      rw [show (400:Scalar).units = 400*(scale:Int) by decide] at high ⊢
      exact Ramp.stays w s [a] high
    exact Int.le_trans (ih (h.follow [a] active) align fast live) (spend h aligned high a active)

def tail : Nat := (2*41*16*30000)/99

theorem above (h : Source w s) (aligned : s.now.val%5 = 0) (high : 400 ≤ s.gravity)
    (l : List Action) (live : (play w s l).done = false) :
    here (play w s l) ≤ here s + tail := by
  have budget := spent h aligned high l live
  have fuel := Reach.fuel_bound s
  have lower := h.start
  have upper := (h.follow l live).stop
  simp only [balance,tail,scale,Nat.reducePow] at upper budget ⊢;omega

-- A cut reaching the ramp threshold can overshoot by at most 9 beats.
-- The very last segment can consume 10 more, including a natural lock.
def liveLimit := Ramp.H + 9 + tail
def limit := liveLimit + 10

theorem alive (h : Source w s) (l : List Action) (live : (play w s l).done = false) :
    here (play w s l) ≤ here s + liveLimit := by
  by_cases late : here s + Ramp.H ≤ here (play w s l)
  · obtain ⟨pre,rest,rfl,aligned,lo,hi⟩ := cross w s l _
      (Nat.lt_add_of_pos_right (by decide : 0 < Ramp.H)) late
    let q := play w s pre
    have run : play w s (pre++rest) = play w q rest := List.foldl_append ..
    rw [run] at live ⊢
    have on : q.done = false := by
      cases e : q.done
      · rfl
      · rw [play,Dominance.stopped _ _ _ e,e] at live;cases live
    have high : 400 ≤ q.gravity := by
      change (400:Scalar).units ≤ q.gravity.units
      rw [show (400:Scalar).units = 400*(scale:Int) by decide]
      exact Ramp.reached w s pre h.rate lo
    have time := above (h.follow pre on) aligned high rest live
    unfold liveLimit;dsimp only [q] at *;omega
  · unfold liveLimit;omega

theorem horizon (h : Source w s) (l : List Action) : here (play w s l) ≤ here s + limit := by
  by_cases early : here (play w s l) ≤ here s + liveLimit
  · unfold limit;omega
  obtain ⟨pre,rest,rfl,_,lo,hi⟩ := cross w s l (here s+liveLimit+1) (by omega) (by omega)
  have ended : (play w s pre).done = true := by
    cases e : (play w s pre).done
    · have := alive h pre e;omega
    · rfl
  rw [show play w s (pre++rest) = play w (play w s pre) rest from List.foldl_append ..,
    show play w (play w s pre) rest = play w s pre from Dominance.stopped _ _ _ ended]
  unfold limit;omega

-- Includes all repeat-controller histories and partial first frames.
theorem replay (w : World) (p : Game) (h : Source w p.1) (l : List Action) :
    (after w p l).1.now.val ≤ p.1.now.val + 5*limit := by
  let xs := normalize (motion w) (repeatController w) p l
  have le := horizon h xs
  have aligned := grid w p.1 xs
  have run : play w p.1 xs = (after w p l).1 := normalize_exact ..
  rw [run] at le aligned
  unfold here at le
  rcases aligned with same|full
  · rw [same];omega
  · omega

-- Once an off-grid first wait finishes, all searches below it use the
-- same aligned domain. DAS/ARR may issue shifts before that wait.
theorem opening {p : Game} (h : Source w p.1) {init : List Action} (legal : init ∈ openings p.1)
    (live : (after w p init).1.done = false) :
    Source w (after w p init).1 ∧ (after w p init).1.now.val%5 = 0 := by
  have run : play w p.1 (normalize (motion w) (repeatController w) p init) =
      (after w p init).1 := normalize_exact ..
  refine ⟨by rw [← run];exact h.follow _ (by rwa [run]),?_⟩
  unfold openings at legal
  split at legal
  · rename_i aligned
    rcases List.mem_cons.mp legal with rfl|bad
    · exact (beq_iff_eq ..).mp aligned
    · cases bad
  have first (xs : List (Fin 10)) (ok : init ∈ xs.filterMap fun d =>
      if legalCut p.1 d then some [.wait d] else none) :
      ∃ d, init = [.wait d] ∧ legalCut p.1 d := by
    induction xs with
    | nil => cases ok
    | cons d xs ih =>
      cases cut : legalCut p.1 d <;> simp [List.filterMap,cut] at ok
      · exact ih ok
      · rcases ok with head|tail
        · exact ⟨d,head,cut⟩
        · exact ih tail
  obtain ⟨d,rfl,cut⟩ := first _ legal
  let shifts := ((repeatController w).tick p.1 p.2 d).2
  let start := (motion w).auto p.1 shifts
  have stationary (s : State) (ks : List Bool) : ((motion w).auto s ks).now = s.now := by
    induction ks generalizing s with
    | nil => rfl
    | cons k ks ih => exact (ih (press w s (horizontal k))).trans (press_clock ..)
  have same : start.now = p.1.now := stationary p.1 shifts
  have allowed : legalCut start d := by simpa only [legalCut,endTick,same] using cut
  change (gravity w start d).done = false at live
  have on : start.done = false := by
    cases e : start.done
    · rfl
    · simp [gravity,e] at live
  change (gravity w start d).now.val%5 = 0
  rw [gravity_clock w start d on allowed,endTick,Nat.mul_mod_left]

-- A bounded menu at this cutoff is already a certificate for the
-- entire remaining clock, even close to the final representable tick.
def cutoff (s : State) := min (2^64-1) (s.now.val + 5*limit)

theorem full {p : Game} {cs : List Claim} (h : Source w p.1)
    (checked : Verified w p cs (cutoff p.1)) : Verified w p cs (2^64-1) := by
  refine ⟨checked.tapes,checked.unique,fun z t => (checked.agrees z t).trans ?_⟩
  constructor
  · rintro ⟨l,ok,le⟩
    exact ⟨l,ok,Nat.le_trans le (Nat.min_le_left ..)⟩
  · rintro ⟨l,ok,le⟩
    have path := allowed_run w p z _ _ (search_sound w p z t l ok)
    change score z (after w p l).1 = some t at path
    unfold score at path
    split at path
    · have endTime := Option.some.inj path
      exact ⟨l,ok,Nat.le_min.mpr ⟨le,endTime ▸ replay w p h l⟩⟩
    · cases path

end FirstLock.Lifetime
