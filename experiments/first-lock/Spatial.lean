import Check
import Projection

/- A finite spatial cover for an unbounded clock. The cover can overstate
   mobility and omit every counter: only the supplied button traces need
   to realize the outcomes. Every physical trace must stay inside it. -/
namespace FirstLock.Spatial
open Scalar

abbrev Signature := Kind × List Cell × Spin × Bool

def ray (board : Board) : Nat → Pose → Pose
  | 0,p => p
  | n+1,p => if grounded board p then p else ray board n (p.move 0 (-1))

def bottom (w : World) (q : Target) := {q with pose := ray w.board 41 q.pose}

def side (w : World) (q : Target) (dx : Int) :=
  let p := q.pose.move dx 0
  if blocked w.board p then q else {q with pose := p, spin := Spin.plain}

def twist (w : World) (q : Target) (r : Rotation) :=
  match turn w.board q.pose r with
  | none => q
  | some (p,t) => {q with pose := p, spin := verdict w.board p t}

-- The soft edge here is a single free row. Both slams and positive
-- gravity segments factor into such edges, not necessarily one per cut.
def edge (w : World) (q : Target) : Key → Target
  | .soft => if grounded w.board q.pose then q
    else {q with pose := q.pose.move 0 (-1), spin := .plain}
  | .left => side w q (-1)
  | .right => side w q 1
  | .cw => twist w q 1
  | .half => twist w q 2
  | .ccw => twist w q 3
  | .hold =>
    if q.held then q else
    match w.replacement.bind (fun k => spawn w.board k w.lastClear) with
    | none => q
    | some p => ⟨p,.plain,true⟩
  | .drop => q

def keys : List Key := [.soft,.left,.right,.cw,.half,.ccw,.hold,.drop]

def Closed (w : World) (xs : Rows Target) (ys : List Signature) :=
  ∀ q, xs.has q → -3 ≤ signed q.pose.y ∧ (∀ k, xs.has (edge w q k)) ∧ (bottom w q).key ∈ ys

def Live (xs : Rows Target) (b : Body) (h : Bool) :=
  Interior b ∧ xs.has ⟨b.pose,b.spin,h⟩

def Covered (xs : Rows Target) (ys : List Signature) (s : State) :=
  if s.locked then s.target.key ∈ ys else s.dead = true ∨ Live xs s.body s.held

variable {w : World} {xs : Rows Target} {ys : List Signature}

theorem slide (ok : Closed w xs ys) (n : Nat) (b : Body) (spin : Spin) (held : Bool)
    (h : Interior b) (mem : xs.has ⟨b.pose,spin,held⟩) :
    let c := slam w n b
    Interior c ∧ c.pose = ray w.board n b.pose ∧ c.spin = b.spin ∧
      (spin = .plain → xs.has ⟨c.pose,.plain,held⟩) := by
  induction n generalizing b spin with
  | zero =>
    refine ⟨h,rfl,rfl,?_⟩
    rintro rfl; exact mem
  | succ n ih =>
    have rel := interior_full w b h
    simp only [slam,ray]
    cases e : fallStep w b 1 with
    | none =>
      cases hg : grounded w.board b.pose <;> simp only [e,hg,Option.map,Bool.false_eq_true,
        if_false,if_true] at rel ⊢
      refine ⟨h,trivial,trivial,?_⟩; rintro rfl; exact mem
    | some c =>
      have down := (ok _ mem).2.1 .soft
      have pass := interior_fall w b c h (ok _ mem).1 1 (by decide) (by decide) e
      cases hg : grounded w.board b.pose <;> simp only [edge,e,hg,Option.map,Bool.false_eq_true,
        if_false,if_true,Option.some.injEq] at rel down ⊢
      · have hc : xs.has ⟨c.pose,.plain,held⟩ := by rw [rel];exact down
        obtain ⟨stable,pos,sp,keep⟩ := ih c .plain pass.1 hc
        exact ⟨stable, by rw [pos,rel], sp.trans pass.2.1,fun _ => keep rfl⟩

private theorem kept (ok : Closed w xs ys) (b : Body) (held soft : Bool)
    (h : Interior b) (plain : b.spin = .plain) (mem : xs.has ⟨b.pose,.plain,held⟩) :
    Live xs (if soft then slam w 41 b else b) held := by
  split
  · obtain ⟨hi,_,sp,keep⟩ := slide ok 41 b .plain held h mem
    exact ⟨hi,by rw [sp,plain];exact keep rfl⟩
  · exact ⟨h,by rw [plain];exact mem⟩

private theorem delay (b : Body) (held : Bool) (h : Live xs b held) :
    Live xs b.resetDelay held := by
  simp only [Live,Interior,(after_delay b).1,(after_delay b).2.1,(after_delay b).2.2]
  exact h

private theorem shifted (ok : Closed w xs ys) (s : State) (dx : Int) (h : Live xs s.body s.held)
    (mem : xs.has (side w s.target dx)) (hl : s.locked = false) : Covered xs ys (shift w s dx) := by
  simp only [shift]
  simp only [side,State.target] at mem
  split <;> simp only [Covered,hl,Bool.false_eq_true,if_false] <;> right
  · exact h
  · rename_i free
    rw [if_neg free] at mem
    apply delay
    apply kept ok
    · unfold Interior; dsimp only [Body.moved]
      rw [row_side];exact h.1
    · rfl
    · exact mem

private theorem turned (s : State) (r : Rotation) (h : Live xs s.body s.held)
    (mem : xs.has (twist w s.target r)) (hl : s.locked = false) : Covered xs ys (rotate w s r) := by
  simp only [rotate,h.1.kick]
  simp only [twist,State.target] at mem
  cases e : turn w.board s.body.pose r with
  | none => simp only [Covered,hl,Bool.false_eq_true,if_false]; exact .inr h
  | some v =>
    obtain ⟨q,t⟩ := v
    rw [e] at mem
    obtain ⟨hi,pos,sp⟩ := interior_turn w s.body h.1 r q t e
    simp only [Covered,hl,Bool.false_eq_true,if_false]
    exact .inr ⟨hi,by rw [pos,sp];exact mem⟩

private theorem locked (ok : Closed w xs ys) (s : State) (h : Live xs s.body s.held) :
    Covered xs ys (lock w s) := by
  obtain ⟨_,pos,sp,_⟩ := slide ok 41 s.body s.body.spin s.held h.1 h.2
  change (Target.mk (slam w 41 s.body).pose (slam w 41 s.body).spin s.held).key ∈ ys
  rw [pos,sp]
  exact (ok _ h.2).2.2

private theorem swapped (ok : Closed w xs ys) (s : State) (h : Live xs s.body s.held)
    (hl : s.locked = false) : Covered xs ys (swap w s) := by
  have next := (ok _ h.2).2.1 .hold
  simp only [edge] at next
  unfold swap
  split
  · simp only [Covered,hl,Bool.false_eq_true,if_false]; exact .inr h
  · rename_i free
    rw [if_neg free] at next
    split
    · simp [Covered,hl]
    · rename_i p hp
      rw [hp] at next
      simp only [Covered,hl,Bool.false_eq_true,if_false]
      right
      apply kept ok
      · exact interior_spawn p
      · rfl
      · exact next

private theorem pressed (ok : Closed w xs ys) (s : State) (h : Live xs s.body s.held)
    (hl : s.locked = false) (hd : s.dead = false) (k : Key) : Covered xs ys (press w s k) := by
  have next := (ok _ h.2).2.1
  have on : s.done = false := by simp [State.done,hl,hd]
  simp only [press,on,Bool.false_eq_true,if_false]
  cases k with
  | left => exact shifted ok s (-1) h (next .left) hl
  | right => exact shifted ok s 1 h (next .right) hl
  | cw => exact turned s 1 h (next .cw) hl
  | half => exact turned s 2 h (next .half) hl
  | ccw => exact turned s 3 h (next .ccw) hl
  | hold => exact swapped ok s h hl
  | soft => simp only [Covered,hl,Bool.false_eq_true,if_false]; exact .inr h
  | drop =>
    dsimp only
    split
    · simp only [Covered,hl,Bool.false_eq_true,if_false]; exact .inr h
    · exact locked ok s h

theorem fell (ok : Closed w xs ys) (b c : Body) (held : Bool) (h : Live xs b held)
    (d : Scalar) (hd : ¬ d ≤ 0) (e : fallStep w b (if d < 1 then d else 1) = some c) :
    Live xs (if c.pose.y == b.pose.y then c else {c with spin := .plain}) held := by
  have pos : 0 < (if d < 1 then d else (1:Scalar)) := by
    split
    · exact Int.lt_of_not_ge hd
    · decide
  have small : (if d < 1 then d else (1:Scalar)) ≤ 1 := by
    split
    · rename_i h; exact Int.le_of_lt h
    · exact Int.le_refl _
  obtain ⟨stable,sp,whereTo⟩ := interior_fall w b c h.1 (ok _ h.2).1 _ pos small e
  rcases whereTo with eq|⟨free,eq,diff⟩
  · rw [if_pos (by simp [eq])]
    exact ⟨stable,by rw [eq,sp];exact h.2⟩
  · have next := (ok _ h.2).2.1 .soft
    simp only [edge,free,Bool.false_eq_true,if_false] at next
    rw [if_neg (by simpa using diff)]
    exact ⟨stable,by dsimp only;rw [eq];exact next⟩

private theorem descending (ok : Closed w xs ys) (dt : Scalar) (forced : Bool)
    (n : Nat) (d : Scalar) (s : State) (hl : s.locked = false) (h : Live xs s.body s.held) :
    Covered xs ys (descend w dt forced n d s) := by
  have base : Covered xs ys s := by simp only [Covered,hl,Bool.false_eq_true,if_false];exact .inr h
  induction n generalizing s d with
  | zero => exact base
  | succ n ih =>
    rw [descend]
    split
    · exact base
    · rename_i pos
      dsimp only
      cases e : fallStep w s.body (if d < 1 then d else 1) with
      | none =>
        dsimp only;split
        · apply locked ok;exact h
        · exact base
      | some b =>
        have hb := fell ok s.body b s.held h d pos e
        dsimp only
        apply ih
        · exact hl
        · exact hb
        · simp only [Covered,hl,Bool.false_eq_true,if_false];exact .inr hb

private theorem falling (ok : Closed w xs ys) (s : State) (hl : s.locked = false)
    (h : Live xs s.body s.held) (d : Fin 10) : Covered xs ys (gravity w s d) := by
  unfold gravity
  split
  · simp only [Covered,hl,Bool.false_eq_true,if_false];exact .inr h
  · dsimp only
    split <;> apply descending ok <;> first | exact hl | exact h

theorem stable (ok : Closed w xs ys) (s : State) (h : Covered xs ys s) (l : List Action) :
    Covered xs ys (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a _ ih =>
    apply ih
    cases hl : s.locked with
    | true => rwa [first_lock_absorbs w s hl]
    | false =>
      cases hd : s.dead with
      | true => rwa [dead_absorbs w s hd]
      | false =>
        have live : Live xs s.body s.held := by simpa [Covered,hl,hd] using h
        cases a with
        | press k => exact pressed ok s live hl hd k
        | release k => cases k <;> simpa [motion, Motion.step, State.done, Covered, hl, hd] using h
        | wait d => exact falling ok s hl live d

instance (b : Body) : Decidable (Interior b) :=
  decidable_of_iff ((b.pose.row-1)*scale+quantum ≤ b.y.units ∧ b.y.units ≤ b.pose.row*scale-quantum)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.lo,h.hi⟩⟩

def start (xs : Rows Target) (ys : List Signature) (s : State) :=
  if s.locked then decide (s.target.key ∈ ys) else s.dead ||
    (xs.has s.target && decide (Interior s.body))

def checkNodes (w : World) (xs : Rows Target) (ys : List Signature) :=
  xs.states.data.all fun q => decide (-3 ≤ signed q.pose.y) &&
    keys.all (fun a => xs.has (edge w q a)) && decide ((bottom w q).key ∈ ys)

theorem check_closed (pass : checkNodes w xs ys) : Closed w xs ys := by
  simp only [checkNodes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  intro q hq
  have facts := pass q (xs.member q hq)
  exact ⟨facts.1.1,fun a => facts.1.2 a (by cases a <;> decide),facts.2⟩

theorem check_start (s : State) (init : start xs ys s) : Covered xs ys s := by
  simp only [Covered,start] at init ⊢
  split at init <;> rename_i hl
  · rw [if_pos hl];exact of_decide_eq_true init
  · rw [if_neg hl]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at init
    exact init.imp_right fun ⟨mem,good⟩ => ⟨good,mem⟩

def check (w : World) (p : Game) (xs : Rows Target) (ys : List Signature) :=
  (openings p.1).all (fun i => start xs ys (after w p i).1) && checkNodes w xs ys

theorem premises (w : World) (p : Game) (xs : Rows Target) (ys : List Signature)
    (pass : check w p xs ys) : Closed w xs ys ∧
    ∀ i ∈ openings p.1, Covered xs ys (after w p i).1 := by
  obtain ⟨roots,steps⟩ := (Bool.and_eq_true ..).mp pass
  exact ⟨check_closed steps,fun i hi => check_start _ (List.all_eq_true.mp roots i hi)⟩

theorem checked (w : World) (p : Game) (xs : Rows Target) (ys : List Signature)
    (pass : check w p xs ys) (z : Target) (l t) (run : Allowed w p z l t) : z.key ∈ ys := by
  obtain ⟨i,hi,k,rfl,hk⟩ := run
  obtain ⟨ok,roots⟩ := premises _ _ _ _ pass
  let root := after w p i
  have finish := stable ok root.1 (roots i hi) (normalize (motion w) (repeatController w) root k)
  rw [normalize_exact] at finish
  let s := (after w root k).1
  change score z s = some t at hk
  change Covered xs ys s at finish
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at hk
  split at hk
  · rename_i matchEnd
    rw [Covered,if_pos matchEnd.1,matchEnd.2] at finish
    exact finish
  · cases hk

def checkShapes (w : World) (p : Game) (xs : Rows Target) (cs : List Claim) :=
  cs.all (checkTape w p) && distinctKeys cs && check w p xs (cs.map fun c => c.z.key)

structure Exhaustive (w : World) (p : Game) (cs : List Claim) : Prop where
  tapes : ∀ c ∈ cs, checkTape w p c
  unique : distinctKeys cs
  found : ∀ z l t, Allowed w p z l t → ∃ c ∈ cs, c.z.key = z.key

theorem Exhaustive.verified {w : World} {p : Game} {cs : List Claim}
    (h : Exhaustive w p cs)
    (times : ∀ z t, (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔
      ∃ l, search w p z = some (t,l)) : Verified w p cs (2^64-1) := by
  exact ⟨h.tapes,h.unique,fun z t => (times z t).trans (Verified.clock w p z t).symm⟩

theorem exhaustive (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (h : checkShapes w p xs cs) : Exhaustive w p cs := by
  simp only [checkShapes,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,fun z l t run => List.mem_map.mp (checked w p xs _ h.2 z l t run)⟩

-- The reachable set can be checked independently of which paths are
-- fastest. In particular every omitted shape is permanently unreachable.
theorem exact_shapes (w : World) (p : Game) (cs : List Claim)
    (h : Exhaustive w p cs) (z : Target) :
    (∃ c ∈ cs, c.z.key = z.key) ↔ ∃ t l, Allowed w p z l t := by
  constructor
  · rintro ⟨c,hc,eq⟩
    exact ⟨_,_,same_key eq (checked_tape w p c (h.tapes c hc))⟩
  · rintro ⟨t,l,run⟩
    exact h.found z l t run

theorem exact_times (w : World) (p : Game) (cs : List Claim) (h : Exhaustive w p cs)
    (fast : ∀ c ∈ cs, ∃ l, search w p c.z = some (c.time,l)) (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  have found (c : Claim) (hc : c ∈ cs) (eq : c.z.key = z.key) :
      ∃ l, search w p z = some (c.time,l) := by
    have test := fast c hc
    have obs : score c.z = score z := by funext s; simp only [score,eq]
    have same : candidate w p c.z = candidate w p z := by
      funext i; simp only [candidate,firstLock,obs]
    simpa only [search,same] using test
  constructor
  · rintro ⟨c,hc,eq,rfl⟩;exact found c hc eq
  · rintro ⟨l,sol⟩
    obtain ⟨c,hc,eq⟩ := h.found z l t (search_sound w p z t l sol)
    obtain ⟨k,hk⟩ := found c hc eq
    rw [sol] at hk
    exact ⟨c,hc,eq, (congrArg Prod.fst (Option.some.inj hk)).symm⟩

theorem exact_first_cut (w : World) (p : Game) (cs : List Claim)
    (h : Exhaustive w p cs) (early : cs.all (firstCut w p)) (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  apply exact_times w p cs h _ z t
  intro c hc
  exact checked_first_cut w p c (h.tapes c hc) (List.all_eq_true.mp early c hc)

-- Spatial closure handles all later time. A finite prefix need only
-- exclude paths strictly faster than the last supplied witness.
def checkPrefix (w : World) (p : Game) (cs : List Claim) (pre : Cover) :=
  cs.all (fun c => decide (c.time ≤ pre.limit+1)) && checkCover w p pre cs

theorem exact_prefix (w : World) (p : Game) (cs : List Claim)
    (h : Exhaustive w p cs) (pre : Cover) (passed : checkPrefix w p cs pre)
    (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  apply exact_times w p cs h _ z t
  intro c hc
  simp only [checkPrefix,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at passed
  obtain ⟨u,l,sol,le⟩ := checked_upper_bound w p c (h.tapes c hc)
  have lo : c.time ≤ u := by
    by_cases he : u ≤ pre.limit
    · have actual := search_sound w p c.z u l sol
      obtain ⟨b,hb,eq,best⟩ := checked_cover w p pre cs passed.2 _ _ _ actual he
      rwa [← distinct_claims cs h.unique b c hb hc eq]
    · have := passed.1 c hc
      omega
  exact ⟨l,by rwa [Nat.le_antisymm lo le]⟩

end FirstLock.Spatial
