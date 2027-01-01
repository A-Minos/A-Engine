import Spatial
import Drift

/- A finite certificate for an airborne prefix. A stage specifies a
   gravity accumulator, a lower bound on the remaining safety steps,
   and an upper bound on raw height in units of 2^-20 rows. It covers
   all rotation charges and every permitted subdivision of a frame. -/
namespace FirstLock.Flight
open Spatial Scalar

structure Stage where
  base : State
  roof : Int

def Stage.bound (a : Stage) := a.roof*quantum

def Fits (a : Stage) (s : State) :=
  s.now = a.base.now ∧ s.gravity = a.base.gravity ∧
  a.base.safe.val ≤ s.safe.val ∧ s.body.y.units ≤ a.bound

instance (a : Stage) (s : State) : Decidable (Fits a s) := by unfold Fits; infer_instance

def zone (a : Stage) (p : Pose) := (p.row-1)*scale+quantum ≤ a.bound

instance (a : Stage) (p : Pose) : Decidable (zone a p) := by unfold zone;infer_instance

def horizontal (w : World) (a : Stage) (p : Pose) (r : Rotation) :=
  match turn w.board p r with
  | none => true
  | some (q,test) => decide (q.y = p.y ∧
       (test > 1 → (int (p.row-1) + frac 1 10 + int 0).units ≤ a.bound))

def paidAt (cs : List Claim) (z : Target) (a : Stage) :=
  cs.any fun c => decide (c.z.key = z.key ∧ c.time ≤ a.base.now.val)

def checkZone (w : World) (a : Stage) (cs : List Claim) (q : Target) :=
  if zone a q.pose then
    !blocked w.board q.pose && !grounded w.board q.pose &&
    (a.base.safe.val > 0 || paidAt cs (bottom w q) a) &&
    (Space.values 4).all (horizontal w a q.pose)
  else true

def checkSwap (w : World) (a : Stage) :=
  match w.replacement.bind (fun k => spawn w.board k w.lastClear) with
  | none => true
  | some p => decide ((int p.row - frac 4 100).units ≤ a.bound)

def clear (w : World) (xs : Rows Target) (cs : List Claim) (a : Stage) :=
  decide (a.bound ≤ 256*(scale:Int)) && !(w.instant {a.base with soft := true}) &&
    checkSwap w a && xs.states.data.all (checkZone w a cs)

variable {w : World} {xs : Rows Target} {cs : List Claim} {ys : List Signature} {a : Stage}

private theorem facts (ok : clear w xs cs a) (b : Body) (held : Bool) (h : Live xs b held)
    (bound : b.y.units ≤ a.bound) :
    blocked w.board b.pose = false ∧ grounded w.board b.pose = false ∧
    (a.base.safe.val > 0 ∨ paidAt cs (bottom w ⟨b.pose,b.spin,held⟩) a) ∧
    ∀ r, horizontal w a b.pose r := by
  have mem := List.all_eq_true.mp (Bool.and_eq_true .. |>.mp ok).2 _ (xs.member _ h.2)
  have here : zone a b.pose := Int.le_trans (Inside.lo h.1) bound
  simp only [checkZone,here,if_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.all_eq_true] at mem
  exact ⟨by simpa using mem.1.1.1,by simpa using mem.1.1.2,mem.1.2,fun r => mem.2 r (Space.mem_values r)⟩

private theorem gap (ok : clear w xs cs a) (b : Body) (held : Bool) (h : Live xs b held)
    (d : Scalar) (n : Nat)
    (budget : b.y.units + max 0 d.units + (n+1 : Nat)*(7*(quantum:Int)) ≤ a.bound)
    (pos : ¬ d ≤ 0) :
    let step := if d < 1 then d else (1:Scalar)
    ∃ c, fallStep w b step = some c ∧
      c.y.units + max 0 (d-step).units + (n:Int)*(7*(quantum:Int)) ≤ a.bound := by
  let step := if d < 1 then d else (1:Scalar)
  have hp : 0 < step := by dsimp only [step];split; exact Int.lt_of_not_ge pos;decide
  have hu : step ≤ 1 := by
    dsimp only [step];split
    · next small => exact Int.le_of_lt small
    · exact Int.le_refl _
  have less : step.units ≤ d.units := by
    dsimp only [step];split
    · exact Int.le_refl _
    · next tall => change ¬d.units < (1:Scalar).units at tall;omega
  have nn : 0 ≤ step.units := by
    change (0:Scalar).units < step.units at hp
    rw [unit_zero] at hp;omega
  have nonneg : 0 ≤ (n:Int)*(7*(quantum:Int)) := Int.mul_nonneg (by omega) (by decide)
  rw [Int.ofNat_add,Int.add_mul] at budget
  have room := facts ok b held h (by omega)
  obtain ⟨c,stepEq,height⟩ := interior_clear w b h.1 room.1 room.2.1 step hp hu
  obtain ⟨l,u⟩ := row_range b.pose
  have y := Inside.error h.1 l u step hp hu
  have dist : d.units ≤ 500*(scale:Int) := by
    have lo := Inside.lo h.1
    have top := of_decide_eq_true (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp
      (Bool.and_eq_true .. |>.mp ok).1).1).1
    have bd : d.units ≤ a.bound-b.y.units := by omega
    simp only [scale,quantum,Nat.reducePow] at top lo ⊢; omega
  have rest := leftover d step less nn dist
  refine ⟨c,stepEq,?_⟩
  rw [height];change _ + max 0 (d-step).units + _ ≤ _;omega

private theorem free_flight (closed : Closed w xs ys) (ok : clear w xs cs a)
    (dt : Scalar) (n : Nat) (d : Scalar) (s : State) (h : Live xs s.body s.held)
    (budget : s.body.y.units + max 0 d.units + (n:Int)*(7*(quantum:Int)) ≤ a.bound) :
    let z := descend w dt false n d s
    z.now = s.now ∧ z.gravity = s.gravity ∧ z.safe = s.safe ∧ z.locked = s.locked ∧
      z.body.y.units ≤ a.bound := by
  induction n generalizing s d with
  | zero => exact ⟨rfl,rfl,rfl,rfl,by simpa only [descend] using
      (show s.body.y.units ≤ a.bound by omega)⟩
  | succ n ih =>
    rw [descend]
    split
    · refine ⟨rfl,rfl,rfl,rfl,?_⟩
      have nonneg : 0 ≤ (↑(n+1 : Nat):Int)*(7*(quantum:Int)) := Int.mul_nonneg (by omega) (by decide)
      omega
    · rename_i pos
      obtain ⟨b,eq,bd⟩ := gap ok s.body s.held h d n budget pos
      have hb := fell closed s.body b s.held h d pos eq
      let next := if b.pose.y == s.body.pose.y then b else {b with spin := Spin.plain}
      have hnext : next.y = b.y := by dsimp only [next]; split <;> rfl
      dsimp only;rw [eq]
      let step := if d < 1 then d else (1:Scalar)
      have play := ih (d-step) {s with body:=next} hb (by dsimp only;rw [hnext];exact bd)
      exact play

private theorem no_slam (ok : clear w xs cs a) (s : State) (h : Fits a s) :
    w.instant s = false := by
  have disabled := (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp
    (Bool.and_eq_true .. |>.mp ok).1).1).2
  have hg := h.2.1
  cases soft : s.soft <;> simp [World.instant,hg,soft] at disabled ⊢ <;> simp [disabled]
  intro hy;simpa [hy] using disabled.2

private theorem turned (w : World) (a : Stage) (s : State) (h : Fits a s) (hi : Interior s.body)
    (r : Rotation) (hs : horizontal w a s.body.pose r) :
    (rotate w s r).locked = s.locked ∧ Fits a (rotate w s r) := by
  simp only [horizontal] at hs
  simp only [rotate,hi.kick]
  split
  · exact ⟨rfl,h⟩
  · rename_i p test he
    rw [he] at hs
    dsimp only at hs
    obtain ⟨same,kick⟩ := of_decide_eq_true hs
    refine ⟨rfl,h.1,h.2.1,h.2.2.1,?_⟩
    simp only [Body.turn,(after_delay _).2.2,same,Int.sub_self,(Inside.cell hi).2.2,
      Bool.and_false,Bool.false_eq_true,if_false]
    split
    · rename_i used
      rw [(Inside.cell hi).1]
      exact kick (of_decide_eq_true (Bool.and_eq_true .. |>.mp used).1)
    · have small : s.body.y.units.natAbs < 2^1106 := by
        obtain ⟨lo,up⟩ := hi
        obtain ⟨l,u⟩ := row_range s.body.pose
        simp only [scale,quantum,Nat.reducePow] at lo up ⊢
        omega
      rw [zero_translation _ small]
      exact h.2.2.2

private theorem moved (ok : clear w xs cs a) (s : State) (h : Fits a s) (dx : Int) :
    (shift w s dx).locked = s.locked ∧ Fits a (shift w s dx) := by
  simp only [shift,no_slam ok s h,Bool.false_eq_true,if_false]
  split
  · exact ⟨rfl,h⟩
  · refine ⟨rfl,h.1,h.2.1,h.2.2.1,?_⟩
    simp only [(after_delay _).2.2, Body.moved]
    exact h.2.2.2

private theorem held (ok : clear w xs cs a) (s : State) (h : Fits a s) :
    (swap w s).locked = s.locked ∧ Fits a (swap w s) := by
  have birth := (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp ok).1).2
  simp only [swap,no_slam ok s h,Bool.false_eq_true,if_false]
  split
  · exact ⟨rfl,h⟩
  · split
    · exact ⟨rfl,h⟩
    · rename_i p hp
      simp only [checkSwap,hp] at birth
      exact ⟨rfl,h.1,h.2.1,h.2.2.1,of_decide_eq_true birth⟩

private theorem immediate (closed : Closed w xs ys) (ok : clear w xs cs a)
    (s : State) (on : s.done = false) (h : Fits a s) (live : Live xs s.body s.held) (k : Key) :
    let z := press w s k
    if z.locked then paid cs z = true else Fits a z := by
  have un : s.locked = false := by cases e : s.locked <;> simp [State.done,e] at *
  have pass (v : State) (hv : v.locked = s.locked ∧ Fits a v) :
      if v.locked then paid cs v = true else Fits a v := by
    rw [hv.1,un];exact hv.2
  have f := facts ok s.body s.held live h.2.2.2
  simp only [press,on,Bool.false_eq_true,if_false]
  cases k with
  | left => exact pass _ (moved ok s h (-1))
  | right => exact pass _ (moved ok s h 1)
  | cw => exact pass _ (turned w a s h live.1 1 (f.2.2.2 1))
  | half => exact pass _ (turned w a s h live.1 2 (f.2.2.2 2))
  | ccw => exact pass _ (turned w a s h live.1 3 (f.2.2.2 3))
  | hold => exact pass _ (held ok s h)
  | soft => exact pass {s with soft:=true} ⟨rfl,h⟩
  | drop =>
    dsimp only
    by_cases wait : s.safe.val > 0
    · rw [if_pos wait,un];exact h
    · rw [if_neg wait]
      have paidBefore := f.2.2.1.resolve_left (by have := h.2.2.1;omega)
      obtain ⟨_,pos,sp,_⟩ := slide closed 41 s.body s.body.spin s.held live.1 live.2
      have eq : (lock w s).target = bottom w s.target := by
        simp only [lock,State.target,bottom,pos,sp]
      change paid cs (lock w s) = true
      unfold paid
      rw [eq, show (lock w s).now = a.base.now from h.1]
      exact paidBefore

def speed (w : World) (a : Stage) (d : Fin 10) (soft : Bool) (t : Fin 64) :=
  let s := {a.base with soft, body := {a.base.body with turns := t}}
  max 0 (fallDistance w s (duration a.base d) false).units

def nextGravity (s : State) (d : Fin 10) :=
  let stop := endTick s d
  if stop % 50 == 0 && stop / 50 > 7200 then s.gravity + increment else s.gravity

def link (w : World) (a : Stage) (d : Fin 10) (b : Stage) :=
  decide (b.base.now.val = endTick a.base d ∧ b.base.gravity = nextGravity a.base d ∧
    b.base.safe.val ≤ a.base.safe.val-1) &&
  [false,true].all fun soft => (Space.values 64).all fun t =>
    decide (a.bound + speed w a d soft t + 41*(7*(quantum:Int)) ≤ b.bound)

def exits (w : World) (limit : Nat) (stages : List Stage) (a : Stage) :=
  (Space.values 10).all fun d =>
    !legalCut a.base d || endTick a.base d ≥ limit || stages.any (link w a d)

def Protect (cs : List Claim) (limit : Nat) (stages : List Stage) (s : State) :=
  s.now.val ≥ limit ∨ (if s.locked then paid cs s = true else ∃ a ∈ stages, Fits a s)

private theorem travel (closed : Closed w xs ys) (b : Stage) (ok : clear w xs cs b)
    (s : State) (on : s.done = false) (h : Fits a s) (live : Live xs s.body s.held)
    (air : grounded w.board s.body.pose = false) (d : Fin 10) (legal : legalCut s d)
    (edgeOk : link w a d b) :
    (gravity w s d).locked = false ∧ Fits b (gravity w s d) := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at edgeOk
  have bound := edgeOk.2 s.soft (by cases s.soft <;> decide) s.body.turns (Space.mem_values _)
  have durationEq : duration s d = duration a.base d := by simp only [duration,endTick,h.1]
  let dist := fallDistance w s (duration s d) false
  have cost : speed w a d s.soft s.body.turns = max 0 dist.units := by
    simp only [speed,dist,fallDistance,durationEq,h.2.1]
  rw [cost] at bound
  let stop := endTick s d
  let next : State := {s with now := Fin.ofNat' stop (by decide), safe := cap 7 (s.safe.val-1)}
  have budget : next.body.y.units + max 0 dist.units + (↑(41:Nat):Int)*(7*(quantum:Int)) ≤ b.bound := by
    change s.body.y.units + max 0 dist.units + 41*(7*(quantum:Int)) ≤ b.bound
    have := h.2.2.2;omega
  let endState := descend w (duration s d) false 41 dist next
  obtain ⟨time,grav,safe,locked,roof⟩ := free_flight closed ok (duration s d) 41 dist next live budget
  have nt : next.now = b.base.now := by
    have lt : stop < 2^64 := (of_decide_eq_true ((Bool.and_eq_true ..).mp legal).2)
    apply Fin.ext
    simp only [next,Fin.ofNat',Nat.mod_eq_of_lt lt]
    rw [edgeOk.1.1]
    simp only [stop,endTick,h.1]
  have un : s.locked = false := by cases e : s.locked <;> simp [State.done,e] at on ⊢
  have stay : b.base.safe.val ≤ endState.safe.val := by
    dsimp only [endState];rw [safe]
    simp only [next,cap]
    have := edgeOk.1.2.2
    have := h.2.2.1
    omega
  have value := edgeOk.1.2.1
  have endEq : endTick a.base d = stop := by simp only [stop,endTick,h.1]
  simp only [nextGravity,endEq,← h.2.1] at value
  simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,air,Bool.and_false]
  change let z := if stop % 50 == 0 && stop / 50 > 7200 then
                   {endState with gravity := s.gravity + increment} else endState
         z.locked = false ∧ Fits b z
  dsimp only
  split <;> rename_i cond
  · rw [if_pos cond] at value
    exact ⟨locked.trans un,time.trans nt,value.symm,stay,roof⟩
  · rw [if_neg cond] at value
    exact ⟨locked.trans un,time.trans nt,grav.trans value.symm,stay,roof⟩

def checkStart (cs : List Claim) (limit : Nat) (stages : List Stage) (s : State) :=
  s.now.val ≥ limit || if s.locked then paid cs s else stages.any (fun a => decide (Fits a s))

def checkFlight (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (limit : Nat) (stages : List Stage) :=
  cs.all (fun c => decide (c.time ≤ limit)) &&
  (openings p.1).all (fun i => checkStart cs limit stages (after w p i).1) &&
  stages.all fun a => clear w xs cs a && exits w limit stages a

private theorem prefix_safe (closed : Closed w xs ys) (limit : Nat) (stages : List Stage)
    (good : ∀ a ∈ stages, clear w xs cs a ∧ exits w limit stages a)
    (s : State) (inside : Covered xs ys s) (h : Protect cs limit stages s) (l : List Action) :
    Protect cs limit stages (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact h
  | cons action _ ih =>
    apply ih ((motion w).step s action) (stable closed s inside [action])
    cases locked : s.locked with
    | true => rwa [first_lock_absorbs w s locked]
    | false =>
      cases dead : s.dead with
      | true => rwa [dead_absorbs w s dead]
      | false =>
        have live : Live xs s.body s.held := by simpa [Covered,locked,dead] using inside
        have on : s.done = false := by simp [State.done,locked,dead]
        unfold Protect at h
        rw [if_neg (by simp [locked])] at h
        rcases h with late|⟨a,ha,fit⟩
        · exact Or.inl (Nat.le_trans late (step_clock ..))
        obtain ⟨ok,forward⟩ := good a ha
        cases action with
        | press k =>
          right
          have e := immediate closed ok s on fit live k
          change if (press w s k).locked then paid cs (press w s k) = true
            else ∃ a ∈ stages, Fits a (press w s k)
          dsimp only at e
          split at e <;> rename_i test
          · rwa [if_pos test]
          · rw [if_neg test];exact ⟨a,ha,e⟩
        | release k =>
          right
          cases k <;> simp only [motion,Motion.step,on,locked,Bool.false_eq_true,if_false] <;>
            exact ⟨a,ha,fit⟩
        | wait d =>
          change Protect cs limit stages (gravity w s d)
          cases legal : legalCut s d with
          | false =>
            rw [show gravity w s d = s by simp [gravity,legal]]
            right;rw [if_neg (by simp [locked])];exact ⟨a,ha,fit⟩
          | true =>
            have pass := List.all_eq_true.mp forward d (Space.mem_values _)
            have eq : legalCut a.base d = true := by simpa only [legalCut,endTick,fit.1] using legal
            simp only [eq,Bool.or_eq_true,Bool.not_true,Bool.false_eq_true,false_or,
              decide_eq_true_eq,List.any_eq_true] at pass
            rcases pass with late|⟨b,hb,edgeOk⟩
            · left;rw [gravity_clock w s d on legal];simpa only [endTick,fit.1] using late
            · have air := (facts ok s.body s.held live fit.2.2.2).2.1
              obtain ⟨un,hf⟩ := travel closed b (good b hb).1 s on fit live air d legal edgeOk
              right; rw [if_neg (by simp [un])];exact ⟨b,hb,hf⟩

private theorem covered_before {p : Game} {limit : Nat} {stages : List Stage}
    (space : Spatial.check w p xs ys) (passed : checkFlight w p xs cs limit stages)
    {z : Target} {u : Nat} {l : List Action} (run : Allowed w p z l u) (early : u < limit) :
    ∃ c ∈ cs, c.z.key = z.key ∧ c.time ≤ u := by
  simp only [checkFlight,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at passed
  obtain ⟨closed,roots⟩ := premises _ _ _ _ space
  obtain ⟨i,hi,k,rfl,hk⟩ := run
  let root := after w p i
  have init : Protect cs limit stages root.1 := by
    have ok : checkStart cs limit stages root.1 := passed.1.2 i hi
    simp only [checkStart,Bool.or_eq_true,decide_eq_true_eq] at ok
    unfold Protect
    rcases ok with late|ok
    · exact Or.inl late
    right
    split at ok <;> rename_i he
    · rwa [if_pos he]
    · rw [if_neg he];simpa only [List.any_eq_true,decide_eq_true_eq] using ok
  have endOk := prefix_safe closed limit stages passed.2 root.1 (roots i hi) init
    (normalize (motion w) (repeatController w) root k)
  rw [normalize_exact] at endOk
  let s := (after w root k).1
  change score z s = some u at hk
  change Protect cs limit stages s at endOk
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at hk
  split at hk
  · rename_i valid
    have eq : s.now.val = u := Option.some.inj hk
    have earlier := endOk.resolve_left (by omega)
    rw [if_pos valid.1,paid,List.any_eq_true] at earlier
    obtain ⟨b,hb,test⟩ := earlier
    have atMost := of_decide_eq_true test
    exact ⟨b,hb,atMost.1.trans valid.2,eq ▸ atMost.2⟩
  · cases hk

-- A checked upper bound on travel before the last claimed time plus
-- spatial closure for all later ticks proves the whole optimum table.
theorem exact_flight (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (h : checkShapes w p xs cs) (limit : Nat) (stages : List Stage)
    (passed : checkFlight w p xs cs limit stages) (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  apply exact_times w p cs (exhaustive w p xs cs h) _ z t
  intro c hc
  simp only [checkShapes,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨u,l,sol,le⟩ := checked_upper_bound w p c (h.1.1 c hc)
  have lo : c.time ≤ u := by
    by_cases early : u < limit
    · obtain ⟨b,hb,eq,pay⟩ := covered_before h.2 passed (search_sound w p c.z u l sol) early
      rwa [← distinct_claims cs h.1.2 b c hb hc eq]
    · have := of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp
        ((Bool.and_eq_true ..).mp passed).1).1 c hc)
      omega
  exact ⟨_,by rwa [Nat.le_antisymm lo le]⟩

-- The spatial cover may contain later locks. Only the stages through
-- the requested deadline need to match the supplied menu.
def checkWindow (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (deadline : Nat) (stages : List Stage) :=
  checkClaims w p cs deadline &&
    Spatial.check w p xs ((xs.states.data.map fun q => (bottom w q).key).eraseDups) &&
    checkFlight w p xs cs (deadline+1) stages

theorem exact_window (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (deadline : Nat) (stages : List Stage) (ok : checkWindow w p xs cs deadline stages) :
    Verified w p cs deadline := by
  obtain ⟨both,pass⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨claims,space⟩ := (Bool.and_eq_true ..).mp both
  exact Verified.of_coverage claims fun _ _ _ run le =>
    covered_before space pass run (Nat.lt_succ_of_le le)

end FirstLock.Flight
