import Admission

/- Graph::productive. Name vertices by pose, Spin and Hold. The ordinary
   and mandatory searches share the same goal seeds and one-row links.
   Only the latter discards bare Shift and Hold. -/
namespace FirstLock.ForcedClock
open Agenda TurnQueue TurnTravel Scalar

structure Graph where
  net : Network
  below : Target → List Target
  goal : Target → Bool

def keep (mandatory : Bool) (e : TurnQueue.Edge) := !mandatory || (e != .shift && e != .hold)

def Graph.prev (g : Graph) (mandatory : Bool) (v : Target) :=
  ((g.net.incoming v).filter (fun a => keep mandatory a.edge)).map (·.src) ++
    g.net.vertices.filter (fun p => decide ((g.below p).head? = some v))

-- Skip already marked pops in one batch. Every expansion removes at
-- least one vertex from unseen; cycles and duplicate pushes are harmless.
private def drain (prev : Target → List Target) : Nat → List Target → List Target → List Target
  | 0, unseen, _ => unseen
  | n+1, unseen, pending =>
    match pending.filter (fun v => decide (v ∈ unseen)) with
    | [] => unseen
    | v::tail => drain prev n (unseen.filter (· != v)) (prev v ++ tail)

def marked (g : Graph) (mandatory : Bool) (v : Target) :=
  decide (v ∉ drain (g.prev mandatory) g.net.vertices.length g.net.vertices
    (g.net.vertices.filter g.goal))

private theorem shrink {v : Target} {vs : List Target} (mem : v ∈ vs) :
    (vs.filter (· != v)).length < vs.length := by
  induction vs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.filter_cons];split
    · rename_i ne
      have tail := ih ((List.mem_cons.mp mem).resolve_left (fun eq => by subst x;simp at ne))
      simpa only [List.length_cons,Nat.succ_lt_succ_iff] using tail
    · apply Nat.lt_succ_of_le
      clear ih mem
      induction xs with
      | nil => exact Nat.le_refl _
      | cons y ys step => rw [List.filter_cons];split <;> simp only [List.length_cons] <;> omega

structure Closed (g : Graph) (m : Bool) (can : Target → Bool) : Prop where
  seed : ∀ v ∈ g.net.vertices, g.goal v → can v
  back : ∀ v ∈ g.net.vertices, can v → ∀ p ∈ g.prev m v, can p

variable {g : Graph} {m : Bool} {w : World} {s : State}

private theorem finish (n : Nat) (unseen pending : List Target) (size : unseen.length ≤ n)
    (queued : ∀ p ∈ unseen, (g.goal p ∨ ∃ v ∈ g.net.vertices, v ∉ unseen ∧ p ∈ g.prev m v) →
      p ∈ pending) : Closed g m (fun v => decide (v ∉ drain (g.prev m) n unseen pending)) := by
  induction n generalizing unseen pending
  all_goals
    have done (empty : ∀ p ∈ unseen, p ∉ pending) : Closed g m (fun v => decide (v ∉ unseen)) := by
      constructor
      · intro p _ goal;exact decide_eq_true (fun h => empty p h (queued p h (.inl goal)))
      · intro v mem old p edge
        exact decide_eq_true (fun h => empty p h (queued p h (.inr ⟨v,mem,of_decide_eq_true old,edge⟩)))
  case zero =>
    apply done
    cases unseen with
    | nil => simp
    | cons => rw [List.length_cons] at size;omega
  case succ n ih =>
    rw [drain]
    cases eq : pending.filter (fun v => decide (v ∈ unseen)) with
    | nil =>
      apply done;intro p hp h
      have hit : p ∈ pending.filter (fun v => decide (v ∈ unseen)) :=
        List.mem_filter.mpr ⟨h,decide_eq_true hp⟩
      rw [eq] at hit;cases hit
    | cons v tail =>
      have hit : v ∈ pending.filter (fun v => decide (v ∈ unseen)) := by rw [eq];simp
      have smaller := shrink (of_decide_eq_true (List.mem_filter.mp hit).2)
      apply ih _ _ (by omega)
      intro p hp reason
      simp only [List.mem_filter,bne_iff_ne] at hp
      by_cases edge : p ∈ g.prev m v
      · exact List.mem_append_of_mem_left _ edge
      have old : p ∈ pending := by
        apply queued p hp.1
        rcases reason with goal|⟨x,mem,seen,arc⟩
        · exact .inl goal
        · have ne : x ≠ v := by rintro rfl;contradiction
          exact .inr ⟨x,mem,fun h => seen (List.mem_filter.mpr ⟨h,(bne_iff_ne ..).mpr ne⟩),arc⟩
      have back : p ∈ pending.filter (fun v => decide (v ∈ unseen)) :=
        List.mem_filter.mpr ⟨old,decide_eq_true hp.1⟩
      rw [eq] at back
      exact List.mem_append_of_mem_right _ ((List.mem_cons.mp back).resolve_left hp.2)

theorem productive_closed (g : Graph) (m : Bool) : Closed g m (marked g m) := by
  apply finish _ _ _ (Nat.le_refl _)
  rintro p mem (goal|⟨v,h,ne,_⟩)
  · exact List.mem_filter.mpr ⟨mem,goal⟩
  · contradiction

-- A local arc certificate names the actual press successor, including
-- the slam even when its destination coincides with the bare pose.
-- No condition is imposed on a blocked tap or a failed spawn.
def label (instant : Bool) (k : Key) (e : TurnQueue.Edge) : Prop :=
  match k with
  | .cw | .ccw | .half => e = .turn ∨ e = .kick
  | .left | .right => e = (if instant then .slam else .shift)
  | .hold => e = (if instant then .holdSlam else .hold)
  | _ => False

structure Geometry (u : Window) (g : Graph) : Prop where
  goal : ∀ v ∈ g.net.vertices, u.goals (Spatial.bottom u.world v).key → g.goal v
  down : ∀ v ∈ g.net.vertices, grounded u.world.board v.pose = false →
    let q := Spatial.edge u.world v .soft
    q ∈ g.net.vertices ∧ (g.below v).head? = some q
  tap : ∀ s, u.reached s → Active u.world s.body → s.target ∈ g.net.vertices → s.done = false →
    ∀ k, k ≠ .soft → k ≠ .drop →
      let q := press u.world s k
      q ≠ s → q.done = false → q.target ∈ g.net.vertices ∧
        ∃ a ∈ g.net.incoming q.target, a.src = s.target ∧ label (u.world.instant s) k a.edge

private theorem project {b : Body} (h : Active w b) (n : Nat) :
    (slam w n b).pose = Spatial.ray w.board n b.pose ∧ (slam w n b).spin = b.spin := by
  induction n generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [slam,Spatial.ray]
    cases floor : grounded w.board b.pose with
    | true => rw [Dominance.supported w b h.good floor 1];exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨c,e,hc,sp,⟨ne,_⟩|⟨eq,_⟩⟩ := clear_step h floor 1 (by decide) (by decide)
      · exact False.elim (ne rfl)
      · obtain ⟨pos,spin⟩ := ih hc
        rw [e];simp only [Bool.false_eq_true,if_false,pos,spin,eq,sp,and_self]

variable {u : Window}

private def Miss (g : Graph) (m : Bool) (v : Target) :=
  v ∈ g.net.vertices ∧ ¬marked g m v

private def Lost (u : Window) (g : Graph) (m : Bool) (s : State) :=
  (m → 20 ≤ s.gravity) ∧
  if s.locked then ¬u.goals s.target.key else s.dead ∨ Miss g m s.target

private theorem locked (geo : Geometry u g) (h : Active u.world s.body)
    (fast : m → 20 ≤ s.gravity) (miss : Miss g m s.target) : Lost u g m (lock u.world s) := by
  refine ⟨fast,?_⟩
  change ¬u.goals (Target.mk (slam u.world 41 s.body).pose (slam u.world 41 s.body).spin s.held).key
  obtain ⟨pos,sp⟩ := project h 41
  rw [pos,sp]
  exact fun goal => miss.2 ((productive_closed g m).seed _ miss.1 (geo.goal _ miss.1 goal))

private theorem falling (geo : Geometry u g) (dt : Scalar) (force : Bool)
    (n : Nat) (d : Scalar) (h : Active u.world s.body) (on : s.locked = false)
    (fast : m → 20 ≤ s.gravity) (miss : Miss g m s.target) :
    Lost u g m (descend u.world dt force n d s) := by
  induction n generalizing d s with
  | zero => exact ⟨fast,by rw [descend,if_neg (by simp [on])];exact .inr miss⟩
  | succ n ih =>
    rw [descend];split
    · exact ⟨fast,by rw [if_neg (by simp [on])];exact .inr miss⟩
    · rename_i pos
      dsimp only
      cases floor : grounded u.world.board s.body.pose with
      | true =>
        rw [Dominance.supported _ _ h.good floor];dsimp only;split
        · exact locked geo h fast miss
        · exact ⟨fast,by rw [if_neg (by simp [on])];exact .inr miss⟩
      | false =>
        let step := if d < 1 then d else 1
        have size : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · rename_i lt;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt lt⟩
          · decide
        obtain ⟨b,e,hb,spin,whereTo⟩ := clear_step h floor step size.1 size.2
        rw [e];dsimp only
        rcases whereTo with ⟨_,eq⟩|⟨eq,ne⟩
        · rw [if_pos (show (b.pose.y == s.body.pose.y) = true by simp [eq])]
          apply ih (s:={s with body:=b}) _ hb on fast
          simp only [State.target,eq,spin];exact miss
        · rw [if_neg (show ¬(b.pose.y == s.body.pose.y) = true by simpa using ne)]
          apply ih (s:={s with body:={b with spin:=.plain}}) _ hb on fast
          obtain ⟨mem,below⟩ := geo.down _ miss.1 floor
          have next : Miss g m (Spatial.edge u.world s.target .soft) := by
            refine ⟨mem,fun yes => miss.2 ((productive_closed g m).back _ mem yes _ ?_)⟩
            exact List.mem_append_of_mem_right _ (List.mem_filter.mpr ⟨miss.1,decide_eq_true below⟩)
          simp only [Spatial.edge,State.target,floor,Bool.false_eq_true,if_false,eq] at next ⊢
          exact next

-- The segment uses the old rate. At its end the increment, if any,
-- changes the rate for subsequent inputs, never the preceding descent.
private theorem waited (geo : Geometry u g) (h : Active u.world s.body)
    (on : s.locked = false) (fast : m → 20 ≤ s.gravity) (miss : Miss g m s.target)
    (d : Fin 10) : Lost u g m (gravity u.world s d) := by
  unfold gravity;split
  · exact ⟨fast,by rw [if_neg (by simp [on])];exact .inr miss⟩
  · let force := decide (s.body.resets.val ≥ 15) && grounded u.world.board s.body.pose
    let advanced := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
    have result := falling (s:=advanced) geo (duration s d) force 41
      (fallDistance u.world s (duration s d) force) h on fast miss
    dsimp only;split
    · refine ⟨fun enabled => ?_,result.2⟩
      have high : (20:Scalar).units ≤ s.gravity.units := fast enabled
      have plus : 0 ≤ increment.units := by decide
      exact Int.le_trans (by decide) (Dominance.round_le (by decide : 0 ≤ (20:Scalar).units)
        (Int.le_trans high (Int.le_add_of_nonneg_right plus)) (by decide : 0 < 1))
    · exact result

private theorem pressed (geo : Geometry u g) (reach : u.reached s) (h : Active u.world s.body)
    (live : s.done = false) (on : s.locked = false) (fast : m → 20 ≤ s.gravity)
    (miss : Miss g m s.target) (k : Key) : Lost u g m (press u.world s k) := by
  have base : Lost u g m s := ⟨fast,by rw [if_neg (by simp [on])];exact .inr miss⟩
  by_cases same : press u.world s k = s
  · rwa [same]
  by_cases soft : k = .soft
  · subst k;simp only [press,live,Bool.false_eq_true,if_false];exact base
  by_cases drop : k = .drop
  · subst k;simp only [press,live,Bool.false_eq_true,if_false];split
    · exact base
    · exact locked geo h fast miss
  let q := press u.world s k
  have speed : q.gravity = s.gravity :=
    (path u.world s [.press k] h).2 (press_clock ..)
  have free : q.locked = false := by
    cases k <;> try contradiction
    all_goals simp only [q,press,live,Bool.false_eq_true,if_false,shift,rotate,swap] <;>
      repeat' first | exact on | split
  refine ⟨by rw [show (press u.world s k).gravity = s.gravity from speed];exact fast,?_⟩
  rw [if_neg (by change ¬q.locked = true;simp [free])]
  cases dead : q.dead
  · have next : q.done = false := by simp [State.done,free,dead]
    obtain ⟨mem,a,arc,src,kind⟩ := geo.tap _ reach h miss.1 live k soft drop same next
    have enabled : keep m a.edge := by
      cases m with
      | false => rfl
      | true =>
        have instant : u.world.instant s := by simp [World.instant,fast rfl]
        cases k <;> simp only [label,instant,if_true] at kind
        all_goals first | contradiction | (rcases kind with eq|eq <;> rw [eq] <;> decide) | (rw [kind];decide)
    right
    refine ⟨mem,fun yes => miss.2 ((productive_closed g m).back _ mem yes _ ?_)⟩
    exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨arc,enabled⟩,src⟩)
  · exact .inl rfl

private theorem stable (geo : Geometry u g) (reach : u.reached s) (h : Active u.world s.body)
    (lost : Lost u g m s) (l : List Action) : Lost u g m (play u.world s l) := by
  induction l generalizing s with
  | nil => exact lost
  | cons a _ ih =>
    apply ih (reach.extend [a]) (path u.world s [a] h).1
    change Lost u g m ((motion u.world).step s a)
    cases on : s.locked
    · cases dead : s.dead
      · have live : s.done = false := by simp [State.done,on,dead]
        have miss : Miss g m s.target := by simpa [on,dead] using lost.2
        cases a with
        | press k => exact pressed geo reach h live on lost.1 miss k
        | wait d => exact waited geo h on lost.1 miss d
        | release k =>
          cases k <;> try exact lost
          simp only [motion,Motion.step,live,Bool.false_eq_true,if_false];exact lost
      · rwa [dead_absorbs _ _ dead]
    · rwa [first_lock_absorbs _ _ on]

-- No bound on the suffix length or its winning timestamp. In particular
-- survives may be testing a short prefix against a later real lock.
theorem winning_marked (geo : Geometry u g) (reach : u.reached s) (live : s.done = false)
    (h : Active u.world s.body) (mem : s.target ∈ g.net.vertices)
    (fast : m → 20 ≤ s.gravity) {l t} (win : u.Win s l t) : marked g m s.target := by
  apply Classical.byContradiction;intro no
  have on : s.locked = false := by simp [State.done] at live;exact live.1
  have lost : Lost u g m s := ⟨fast,by rw [if_neg (by simp [on])];exact .inr ⟨mem,no⟩⟩
  have endState := (stable geo reach h lost l).2
  rw [if_pos win.1] at endState
  exact endState win.2.1

-- The clock is relative to the snapshot, not to the opening row of a
-- speculative search. Equality includes buttons at the completed frame.
def firstBeat (u : Window) (frame : Nat) := (frame*50-u.root.1.now.val)/5

theorem after_frame (aligned : u.root.1.now.val%5 = 0) {frame : Nat}
    (later : u.root.1.now.val < frame*50) :
    firstBeat u frame ≤ Suffix.elapsed u s ↔ frame*50 ≤ s.now.val := by
  unfold firstBeat Suffix.elapsed here;omega

def canFinish (g : Graph) (first : Option Nat) (v : Target) (elapsed : Nat) :=
  match first with
  | none => true
  | some start => decide (elapsed < start) || marked g true v

def gate (u : Window) (g : Graph) (indexed : State → Bool) (first : Option Nat) (s : State) :=
  !indexed s || canFinish g first s.target (Suffix.elapsed u s)

def productive (u : Window) (g : Graph) (indexed : State → Bool) (first : Option Nat) (s : State) :=
  !indexed s || (marked g false s.target && canFinish g first s.target (Suffix.elapsed u s))

-- indexed is the successful vertex_of test, not just a hash hit on pose.
-- The certificate concerns only current, live snapshots. It does not
-- require re-indexing the intermediate rows of a gravity segment.
structure Profile (u : Window) (g : Graph) (indexed : State → Bool) (first : Option Nat) : Prop where
  geo : Geometry u g
  lookup : ∀ s, u.reached s → s.done = false → indexed s →
    blocked u.world.board s.body.pose = false ∧ Dominance.Regular s.body ∧ s.target ∈ g.net.vertices
  clock : ∀ start, first = some start → ∃ frame, u.root.1.now.val%5 = 0 ∧
    u.root.1.now.val < frame*50 ∧ start = firstBeat u frame ∧
    ∀ s, u.reached s → s.done = false → frame*50 ≤ s.now.val → 20 ≤ s.gravity

variable {indexed : State → Bool} {first : Option Nat}

theorem passes (ok : Profile u g indexed first) (reach : u.reached s) (live : s.done = false)
    {l t} (win : u.Win s l t) : productive u g indexed first s ∧ gate u g indexed first s := by
  cases idx : indexed s with
  | false => simp [productive,gate,idx]
  | true =>
    obtain ⟨free,reg,mem⟩ := ok.lookup s reach live idx
    have h := regular_active (w:=u.world) free reg
    have plain := winning_marked (m:=false) ok.geo reach live h mem (by simp) win
    have can : canFinish g first s.target (Suffix.elapsed u s) := by
      cases eq : first with
      | none => rfl
      | some start =>
        apply (Bool.or_eq_true ..).mpr
        by_cases early : Suffix.elapsed u s < start
        · exact .inl (decide_eq_true early)
        obtain ⟨frame,aligned,later,rfl,high⟩ := ok.clock start eq
        have reached := (after_frame (s:=s) aligned later).mp (Nat.le_of_not_lt early)
        exact .inr (winning_marked ok.geo reach live h mem (fun _ => high s reach live reached) win)
    simp [productive,gate,idx,plain,can]

-- The added conjunct is independent of remaining time. The speculative
-- root probes need no change: their elapsed time is zero before a crossing.
theorem root_gate (ok : Profile u g indexed first) : gate u g indexed first u.root.1 := by
  cases eq : first with
  | none => simp [gate,canFinish]
  | some start =>
    obtain ⟨frame,aligned,later,rfl,_⟩ := ok.clock start eq
    have early := Nat.lt_of_not_ge (fun ge =>
      Nat.not_le_of_gt later ((after_frame (s:=u.root.1) aligned later).mp ge))
    simp [gate,canFinish,early]

theorem scan_correct {d : Suffix.Slice} {inside : State → Bool} {c : Suffix.Cache}
    {below : Target → List Target}
    (setup : Suffix.Setup u d inside) (shared : Suffix.Shared d.build c)
    (tests : Suffix.Probes u d inside) (tie : Tie)
    (ok : Profile u ⟨d.net,below,d.graph.goal⟩ d.indexed first) :
    u.Answer (Suffix.scanWith u d c tie (gate u ⟨d.net,below,d.graph.goal⟩ d.indexed first)) :=
  Suffix.scanWith_correct setup shared tests tie _ fun _ reach live _ _ win _ =>
    (passes ok reach live win).2

end FirstLock.ForcedClock
