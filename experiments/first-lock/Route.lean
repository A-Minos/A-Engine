import LastWait
import ApproachRate

namespace FirstLock.Approach
open Scalar Agenda TurnTravel

-- An enabled table has a single, fixed rate at every probe, even
-- when a different, shorter deadline is tested in the same sweep.
structure Profile (u : Window) (d : Suffix.Slice) (inside : State → Bool) (g : Suffix.Stage) : Prop where
  rows : Rows u.world u.goals inside g d.net.vertices
  word : ∀ z, g.steps z ≤ 255
  still : ∀ s, inside s → u.world.instant s = false
  slow : d.oneRow → ∀ s, inside s → s.body.turns.val ≤ 30 → ∀ d, legalCut s d →
    fallDistance u.world s (duration s d) false ≤ 1
  finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ u.world.handling.sdf = int k
  speed : ∃ peak : Scalar, (d.segments 1).soft = softRate peak u.world.handling.sdf ∧
    faster (peak/10) (frac 5 100) * u.world.handling.sdf ≤ 10 ∧
    ∀ s, inside s → s.now.val%5 = 0 ∧ 0 ≤ s.gravity.units ∧ s.gravity.units ≤ peak.units
  active : ∀ s, inside s → d.indexed s → Active u.world s.body
  swap : ∀ s, inside s → s.held = false → ∀ p,
    u.world.replacement.bind (fun k => spawn u.world.board k u.world.lastClear) = some p →
    g.holdRows = some (g.steps ⟨p,.plain,true⟩)

variable {u : Window} {d : Suffix.Slice} {inside : State → Bool} {g : Suffix.Stage}
  {s : State} {cut t : Nat} {l : List Action}

private theorem Profile.corridor (ctx : Profile u d inside g) : Corridor u inside d.oneRow g :=
  ctx.rows.corridor ctx.still ctx.slow

private theorem Profile.travel (ctx : Profile u d inside g) : Reach u.world inside (d.segments 1).soft := by
  obtain ⟨peak,eq,guard,bounds⟩ := ctx.speed
  rw [eq];exact rate_reach ctx.finite guard bounds

private theorem scale_budget {start stop n soft : Nat} {tight : Bool} (time : stop ≤ start+n) :
    ((stop:Int)-start)*price soft tight ≤ (budget soft n tight:Int)*scale := by
  have pay := Int.mul_le_mul_of_nonneg_right (show (stop:Int)-start ≤ n by omega)
    (show 0 ≤ price soft tight by unfold price;exact Int.mul_nonneg (by omega) (by decide))
  rw [budget,Int.ofNat_mul,Int.ofNat_add,Int.mul_assoc];exact pay

-- Changing the branch means a real, successful Hold. In particular
-- the new record low is the spawn origin, the timer is zero, and no
-- part of the current rank's time allowance has been replenished.
private theorem changed (w : World) (s : State) (a : Action) (live : s.done = false)
    (still : w.instant s = false) (different : ((motion w).step s a).held ≠ s.held) :
    let q := (motion w).step s a
    q.done = false ∧ q.held = true ∧ q.body.low = q.body.pose.y ∧ q.body.locking = 0 ∧
    ∃ p, w.replacement.bind (fun k => spawn w.board k w.lastClear) = some p ∧ q.target = ⟨p,.plain,true⟩ := by
  cases a with
  | wait d => exact False.elim (different (gravity_held w s d))
  | release k =>
    exfalso;apply different
    cases k <;> simp [motion,Motion.step,live]
  | press k =>
    simp only [motion,Motion.step,press,live,Bool.false_eq_true,if_false] at different ⊢
    cases k <;> try (solve | exfalso;apply different;simp only [shift,rotate,lock];repeat' first | rfl | split)
    change (swap w s).held ≠ s.held at different
    simp only [swap,still,Bool.false_eq_true,if_false] at different ⊢
    split at different
    · exact False.elim (different rfl)
    · rename_i no;split at different
      · exact False.elim (different rfl)
      · rename_i p eq
        simp only [no,if_false,eq];exact ⟨live,trivial,trivial,trivial,p,rfl,rfl⟩

-- Excludes a later Hold using one full cell of initial phase at the
-- *actual* replacement spawn, not the previous body's phase or height.
theorem swap_bound (ctx : Profile u d inside g)
    (cover : ∀ x, u.reached x → x.done = false → here x ≤ cut → inside x)
    (aligned : u.root.1.now.val%5 = 0) (reach : u.reached s) (live : s.done = false)
    (v : Active u.world s.body) (win : u.Win s l t) (endOK : t ≤ cut)
    (safe : cut-here s < s.safe.val) (diff : (play u.world s l).held ≠ s.held) :
    ∃ n, g.holdRows = some n ∧ n*1000000 ≤ 1000000+budget (d.segments 1).soft (cut-here s-1) := by
  induction l generalizing s with
  | nil => exact False.elim (diff rfl)
  | cons a tail ih =>
    let q := (motion u.world).step s a
    have child : u.Win q tail t := win
    have next : u.reached q := reach.extend [a]
    have thenAt : here s ≤ here q := Agenda.lower u.world s [a]
    have limit := child.after
    have post : Active u.world q.body := (path u.world s [a] v).1
    have guard : cut-here q < q.safe.val := by
      have decay : here s+s.safe.val ≤ here q+q.safe.val := Suffix.safety u.world s [a];omega
    by_cases same : q.held = s.held
    · have changed : (play u.world q tail).held ≠ q.held := fun h => diff (h.trans same)
      have on : q.done = false := by
        apply Bool.eq_false_iff.mpr;intro yes;apply changed
        unfold play;rw [Dominance.stopped _ _ _ yes]
      obtain ⟨n,eq,bound⟩ := ih next on post child guard changed
      exact ⟨n,eq,Nat.le_trans bound (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : cut-here q-1 ≤ cut-here s-1)) _)⟩
    · have mem := cover _ reach live (by omega)
      obtain ⟨on,held,low,zero,p,spawned,target⟩ := changed u.world s a live (ctx.corridor.still s mem) same
      have born : g.holdRows = some (g.steps q.target) := by
        have empty : s.held = false := (Bool.eq_false_iff ..).mpr (fun h => same (held.trans h.symm))
        change q.target = _ at target;rw [target];exact ctx.swap s mem empty p spawned
      have prepared : 0 < g.steps q.target →
          g.high q.target < signed q.body.low ∧ Ready d.oneRow q.body (cut-here q) := by
        intro high
        have atOrigin : q.body.low = q.body.pose.y := low
        have timer : q.body.locking = 0 := zero
        rw [atOrigin]
        exact ⟨ctx.corridor.start q (cover q next on (by omega)) high,.inl (by rw [timer];exact cold _ (by omega))⟩
      have owner : (play u.world q tail).held = q.held := (held_forever _ _ _ held).trans (Eq.symm held)
      obtain ⟨pre,_,_,road,_,beforeTime⟩ := before ctx.corridor cover aligned next on post owner child endOK
        guard true (fun _ => prepared)
      have earlier := beforeTime rfl
      have bound := road_height (tight:=false) ctx.travel ctx.corridor road (by simp)
      have enough := birth post (Int.le_trans bound (scale_budget (n:=cut-here s-1) (by omega)))
      exact ⟨_,born,by omega⟩

def shortened (w : World) (d : Suffix.Slice) (g : Suffix.Stage) (s : State) (k : Nat) :=
  decide (g.high s.target < signed s.body.low ∧
    (early d.oneRow s.body k ∨ Long w (d.segments 1).soft s.body k))

private def highest (vs : List Target) (pick : Target → Bool) (held : Bool) :=
  vs.foldr (fun x y => if x.held == held && pick x then max (signed x.pose.y) y else y) (-128 : Int)

private def downward (w : World) (x : Target) :=
  ([1,2,3] : List Rotation).any fun r =>
    match turn w.board x.pose r with
    | some (p,_) => decide (signed p.y < signed x.pose.y)
    | none => false

def heights (w : World) (g : Suffix.Stage) (vs : List Target) : Heights :=
  ⟨highest vs (fun x => g.steps x == 0),highest vs (downward w)⟩

private theorem highest_spec (vs : List Target) (pick : Target → Bool) (held : Bool) :
    -128 ≤ highest vs pick held ∧
    ∀ x ∈ vs, x.held = held → pick x → signed x.pose.y ≤ highest vs pick held := by
  induction vs with
  | nil => exact ⟨Int.le_refl _,by simp⟩
  | cons v vs ih =>
    have le : highest vs pick held ≤ highest (v::vs) pick held := by
      unfold highest;rw [List.foldr_cons];split
      · exact Int.le_max_right ..
      · exact Int.le_refl _
    refine ⟨Int.le_trans ih.1 le,?_⟩
    intro x mem eq yes
    rcases List.mem_cons.mp mem with rfl|tail
    · simp only [highest,List.foldr_cons,eq,beq_self_eq_true,yes,Bool.and_self,if_true]
      exact Int.le_max_left ..
    · exact Int.le_trans (ih.2 x tail eq yes) le

theorem heights_cover (w : World) (g : Suffix.Stage) (vs : List Target) :
    Covers (heights w g vs) w g vs := by
  let zero := fun x => g.steps x == 0
  refine ⟨fun b => ⟨(highest_spec vs zero b).1,(highest_spec vs (downward w) b).1⟩,?_,?_⟩
  · intro x mem near
    exact (highest_spec vs zero x.held).2 x mem rfl (by simp [zero,near])
  · intro x mem r key p t hit lower
    apply (highest_spec vs (downward w) x.held).2 x mem rfl
    exact List.any_eq_true.mpr ⟨r,key,by rw [hit];exact decide_eq_true lower⟩

def gate (w : World) (d : Suffix.Slice) (s : State) (k : Nat) :=
  match d.stage with
  | none => true
  | some g =>
    let soft := (d.segments 1).soft
    let blocked := match g.holdRows with
      | none => true
      | some rows => decide (1000000+budget soft (k-1) < rows*1000000)
    if d.indexed s && k < s.safe.val && (s.held || blocked) then
      let n := if shortened w d g s k then k-1 else k
      let tight := decide (Coupled s.body)
      let entry := if s.target ∈ d.net.vertices then entryNeed (heights w g d.net.vertices) s soft n tight else 0
      allows s tight (max (g.steps s.target*1000000-budget soft n tight) entry)
    else true

theorem accepted (profile : ∀ g, d.stage = some g → Profile u d inside g)
    (cover : ∀ x, u.reached x → x.done = false → here x ≤ cut → inside x)
    (aligned : u.root.1.now.val%5 = 0) (reach : u.reached s) (live : s.done = false)
    (nonneg : 0 ≤ s.body.locking.units) (win : u.Win s l t) (endOK : t ≤ cut) :
    gate u.world d s (cut-here s) := by
  unfold gate;cases table : d.stage with
  | none => rfl
  | some g =>
    dsimp only;split
    · rename_i enabled
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at enabled
      obtain ⟨⟨idx,safe⟩,forced⟩ := enabled
      have ctx := profile g table
      have mem := cover _ reach live (Nat.le_trans win.after endOK)
      have v := ctx.active s mem idx
      have fixed : (play u.world s l).held = s.held := by
        rcases forced with held|blocked
        · exact (held_forever _ _ _ held).trans held.symm
        · apply Classical.byContradiction;intro diff
          obtain ⟨n,eq,below⟩ := swap_bound ctx cover aligned reach live v win endOK safe diff
          rw [eq] at blocked;exact Nat.not_lt_of_ge below (of_decide_eq_true blocked)
      let flag := shortened u.world d g s (cut-here s)
      have pressure (yes : flag) : g.high s.target < signed s.body.low ∧
          (Ready d.oneRow s.body (cut-here s) ∨ Long u.world (d.segments 1).soft s.body (cut-here s)) := by
        obtain ⟨low,ok⟩ := of_decide_eq_true yes
        exact ⟨low,ok.imp_left (fun a => ready a nonneg (by omega))⟩
      obtain ⟨pre,_,_,road,time,early⟩ := before_room ctx.corridor ctx.travel cover aligned reach live v
        fixed win endOK safe flag (fun h _ => pressure h)
      let tight := decide (Coupled s.body)
      have room : here (play u.world s pre) ≤ here s+(if flag then cut-here s-1 else cut-here s) := by
        split
        · rename_i on;have := early on;omega
        · omega
      rw [merged,Bool.and_eq_true]
      constructor
      · have cap := road_height (tight:=tight) ctx.travel ctx.corridor road of_decide_eq_true
        exact enough (u:=u) v (ctx.word _) (Int.le_trans cap (scale_budget room))
      · split
        · rename_i member
          exact road_entry ctx.travel ctx.rows ctx.corridor (heights_cover ..) v road member of_decide_eq_true room
        · simp [allows,Suffix.threshold]
    · rfl

end FirstLock.Approach
