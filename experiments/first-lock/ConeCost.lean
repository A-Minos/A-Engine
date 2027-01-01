import Capacity
import Admission

/- One physical layer may span several agenda buckets and several label
   snapshots. Keep both lanes of Need separate. Neither the phase nor the
   actual turn count is needed to rule out a whole family of visits. -/
namespace FirstLock.ConeCost
open Agenda Suffix Lifetime Space CounterRange

structure Version where
  slice : Slice
  rows : Suffix.Rows
  sweep : Bool

-- A refined slice uses a fixed deadline even in a sweep. The caller
-- supplies all versions used on insertion, not just the last one.
def Version.bypass (v : Version) (q : State) :=
  v.slice.indexed q = false ∨ (v.slice.boundary ∧ ¬Dominance.Regular q.body)

def Version.passes (v : Version) (u : Window) (q : State) :=
  v.bypass q ∨ if v.sweep then
    ∃ parent bucket, u.first ≤ parent ∧ parent ≤ u.last ∧
      (installed u v.slice v.rows).rank q parent = some bucket
  else allows u v.slice v.rows q (u.last-here q) = true

-- Raw pose (including rotation), Spin and Hold, before visit-key packing.
-- An unindexed or irregular boundary input need not satisfy any label.
def Version.covers (v : Version) (outside : List Target) (q : State) :=
  (v.bypass q → q.target ∈ outside) ∧ (¬v.bypass q → q.target ∈ v.slice.net.vertices)

def Entered (u : Window) (vs : List Version) (outside : List Target) (q : State) :=
  q = u.root.1 ∨ ∃ v ∈ vs, v.covers outside q ∧ v.passes u q

private def probe (v : Version) (young : Bool) (t : Target) (k : Nat) :=
  let need := (v.rows k).cost t
  (v.slice.cap k t).isSome && decide ((if young then need.fresh else need.immune) < impossible)

private def scan (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | n+1 => p (lo+n+1) || scan p lo n

private theorem scanned {p : Nat → Bool} {lo k n : Nat} (a : lo ≤ k) (b : k ≤ lo+n)
    (hit : p k) : scan p lo n := by
  induction n with
  | zero => rw [scan,show lo = k by omega];exact hit
  | succ n ih =>
    rw [scan,Bool.or_eq_true]
    by_cases last : k = lo+n+1
    · left;rwa [← last]
    · exact .inr (ih (by omega))

def Version.visible (v : Version) (u : Window) (stamp : Word) (young : Bool) (t : Target) :=
  let now := stamp.val/5
  let hi := u.last-now
  let lo := if v.sweep then u.first-now else hi
  scan (probe v young t) lo (hi-lo)

-- List union removes duplicate vertices even across slice rebuilds.
private def merge : List Target → List Target → List Target
  | [],ys => ys
  | x::xs,ys => if x ∈ ys then merge xs ys else merge xs (x::ys)

private theorem merged {xs ys : List Target} {t : Target} (mem : t ∈ xs ∨ t ∈ ys) :
    t ∈ merge xs ys := by
  induction xs generalizing ys with
  | nil => exact mem.resolve_left (List.not_mem_nil _)
  | cons x xs ih =>
    rw [merge];split
    · apply ih
      rcases mem with m|m
      · rcases List.mem_cons.mp m with rfl|h
        · exact .inr ‹_›
        · exact .inl h
      · exact .inr m
    · apply ih
      simp only [List.mem_cons] at mem ⊢
      exact mem.elim (fun h => h.elim (fun e => .inr (.inl e)) Or.inl) (fun h => .inr (.inr h))

def vertices (u : Window) (stamp : Word) (outside : List Target) (young : Bool) :
    List Version → List Target
  | [] => merge outside []
  | v::vs => merge (v.slice.net.vertices.filter (v.visible u stamp young))
      (vertices u stamp outside young vs)

variable {u : Window} {stamp : Word} {outside : List Target} {vs : List Version}
  {v : Version} {w : World} {s q r : State}

private theorem tested {k : Nat} (idx : v.slice.indexed q) (ok : allows u v.slice v.rows q k) :
    probe v (decide (q.body.total.val ≤ 30)) q.target k := by
  have yes := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).1
  simp only [base,idx,Bool.not_true,Bool.false_or,Bool.and_eq_true] at yes
  obtain ⟨cap,need⟩ := yes
  apply (Bool.and_eq_true ..).mpr
  constructor
  · unfold capOK at cap
    cases e : v.slice.cap k q.target <;> simp [e] at cap ⊢
  · simp only [Need.allows,threshold,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at need ⊢
    by_cases young : q.body.total.val ≤ 30
    · rw [if_pos young];rw [if_neg (show ¬q.body.total.val > 30 by omega)] at need
      exact need.elim (fun e => by rw [e];decide) And.left
    · rw [if_neg young];rw [if_pos (show q.body.total.val > 30 by omega)] at need
      exact need.elim (fun e => by rw [e];decide) And.left

private theorem visible_of_pass (on : ¬v.bypass q) (pass : v.passes u q) :
    v.visible u q.now (decide (q.body.total.val ≤ 30)) q.target := by
  have idx : v.slice.indexed q := by
    cases e : v.slice.indexed q
    · exact False.elim (on (.inl e))
    · rfl
  have ok := pass.resolve_left on
  let lo := if v.sweep then u.first-here q else u.last-here q
  change scan _ lo (u.last-here q-lo) = true
  dsimp only [lo]
  split at ok
  · rename_i sweep
    obtain ⟨parent,bucket,lo,hi,rank⟩ := ok
    simp only [sweep,if_true]
    simp only [Window.rank,installed] at rank
    split at rank
    · rename_i first
      exact scanned (by omega) (by omega) (tested idx first)
    · split at rank
      · rename_i second
        exact scanned (by omega) (by omega) (tested idx ((Bool.and_eq_true ..).mp second).2)
      · cases rank
  · rename_i fixed
    simp only [fixed,if_false]
    exact scanned (Nat.le_refl _) (Nat.le_add_right ..) (tested idx ok)

private theorem covered (entry : Entered u vs outside q) (other : q ≠ u.root.1) :
    q.target ∈ vertices u q.now outside (decide (q.body.total.val ≤ 30)) vs := by
  obtain ⟨v,m,geo,pass⟩ := entry.resolve_left other
  clear entry
  by_cases off : v.bypass q
  · have free := geo.1 off
    clear m
    induction vs with
    | nil => exact merged (.inl free)
    | cons _ _ ih => exact merged (.inr ih)
  · have keep := List.mem_filter.mpr ⟨geo.2 off,visible_of_pass off pass⟩
    induction vs with
    | nil => exact False.elim (List.not_mem_nil v m)
    | cons x xs ih =>
      rcases List.mem_cons.mp m with rfl|h
      · exact merged (.inl keep)
      · exact merged (.inr (ih h))

-- Five disjoint blocks per target: inherited timer, old record, saturated
-- turns, decimal fall, seed. Only the last two require the fresh label;
-- the saturated block requires the immune label.
private def slots (height : Nat) : Nat → Nat
  | 0 => height * Inherited.width
  | 1 => height * 184
  | 2 => height * CounterRange.width .saturated .any
  | 3 => 39390000000 -- 1,000,000 decimals × 39,390 histories
  | _ => 435510      -- 6 seeds × 72,585 histories

private def histories (t : Target) := slots (PoseRange.heightWidth t.pose.row.toNat)

private def reset (j : Nat) := decide (j ≠ 0)

private def price (j : Nat) (t : Target) :=
  histories t j * TimerRange.laneWidth (reset j)

private inductive Record (s q : State) : Nat → Nat → Prop
  | kept : Record s q 0 (HeightRange.code s q * Inherited.width + Inherited.code s q)
  | old (a : Old s q) : Record s q 1 (HeightRange.code s q * 184 + oldCode s q)
  | saturated (a : Fits .saturated .any q) : Record s q 2
      (HeightRange.code s q * CounterRange.width .saturated .any + code .saturated .any q)
  | decimal (a : Fits .decimal .any q) (b : Altitude.Decimal q) : Record s q 3
      (Altitude.decimalCode q * CounterRange.width .decimal .any + code .decimal .any q)
  | seed (a : Fits .any .any q) (b : Altitude.Seed q) (c : q.body.total.val < 31) :
      Record s q 4 (Altitude.seedCode q * CounterRange.width .any .any + code .any .any q)

private theorem classify (h : Source w s) (live : Capacity.Reachable w s q) :
    ∃ j k, Record s q j k ∧ TimerRange.restarted s q = reset j ∧ j < 5 ∧ k < histories q.target j := by
  obtain ⟨_,l,rfl⟩ := live
  have y := HeightRange.bound w s l h.valid
  cases TimerRange.restarted s (play w s l)
  · exact ⟨_,_,.kept,rfl,by decide,pair_lt y (Inherited.bound ..)⟩
  by_cases old : Old s (play w s l)
  · exact ⟨_,_,.old old,rfl,by decide,pair_lt y (old_lt ..)⟩
  have fresh := (Altitude.reaches h l).resolve_left old
  by_cases young : (play w s l).body.total.val < 31
  · rcases Altitude.phase h l old young with dec|seed
    · have fits : Fits .decimal .any (play w s l) := ⟨fresh,⟨young,dec.1⟩,trivial⟩
      exact ⟨_,_,.decimal fits dec,rfl,by decide,
        Nat.lt_of_lt_of_eq (pair_lt (Altitude.decimal_lt dec) (code_lt fits))
          (by decide : 1000000 * CounterRange.width .decimal .any = 39390000000)⟩
    · have fits : Fits .any .any (play w s l) := ⟨fresh,trivial,trivial⟩
      exact ⟨_,_,.seed fits seed young,rfl,by decide,
        Nat.lt_of_lt_of_eq (pair_lt (Altitude.seed_lt seed) (code_lt fits))
          (by decide : 6 * CounterRange.width .any .any = 435510)⟩
  · have fits : Fits .saturated .any (play w s l) := ⟨fresh,by unfold Phase.accepts;omega,trivial⟩
    exact ⟨_,_,.saturated fits,rfl,by decide,pair_lt y (code_lt fits)⟩

variable {j k l : Nat}

private theorem unbroken {path : List Action} (aligned : s.now.val%5 = 0)
    (on : (play w s path).done = false) (kept : TimerRange.restarted s (play w s path) = false) :
    Inherited.Unbroken w s path := by
  rintro ⟨pre,post,rfl,zero⟩
  have := TimerRange.restarted_of_zero w s pre post aligned on zero
  rw [kept] at this;cases this

private theorem Record.restore (a : Record s q j k) (b : Record s r j l)
    (h : Source w s) (aligned : s.now.val%5 = 0)
    (x : Capacity.Reachable w s q) (y : Capacity.Reachable w s r)
    (p : TimerRange.restarted s q = reset j) (z : TimerRange.restarted s r = reset j)
    (pose : q.body.pose = r.body.pose) (eq : k = l) : q.body.y = r.body.y ∧ Same q r := by
  obtain ⟨on,i,rfl⟩ := x
  obtain ⟨run,m,rfl⟩ := y
  have raw := HeightRange.injective w s i m h.valid pose
  cases a <;> cases b
  · obtain ⟨pos,hist⟩ := pair_inj (Inherited.bound ..) (Inherited.bound ..) eq
    exact ⟨raw pos,Inherited.injective h on (unbroken aligned on p) run (unbroken aligned run z) pose hist⟩
  · rename_i left right
    obtain ⟨pos,hist⟩ := pair_inj (old_lt ..) (old_lt ..) eq
    exact ⟨raw pos,old_inj left right hist⟩
  · rename_i left right
    obtain ⟨pos,hist⟩ := pair_inj (code_lt left) (code_lt right) eq
    exact ⟨raw pos,code_inj left right pose hist⟩
  · rename_i left dec right dec'
    obtain ⟨pos,hist⟩ := pair_inj (code_lt left) (code_lt right) eq
    exact ⟨Altitude.decimal_inj dec dec' pose pos,code_inj left right pose hist⟩
  · rename_i left seed _ right seed' _
    obtain ⟨pos,hist⟩ := pair_inj (code_lt left) (code_lt right) eq
    exact ⟨Altitude.seed_inj seed seed' pose pos,code_inj left right pose hist⟩

structure Cone where
  fresh : List Target
  immune : List Target

def cone (u : Window) (stamp : Word) (vs : List Version) (outside : List Target) : Cone :=
  ⟨vertices u stamp outside true vs,vertices u stamp outside false vs⟩

def Cone.targets (c : Cone) (j : Nat) :=
  if j < 2 then merge c.fresh c.immune else if j = 2 then c.immune else c.fresh

private theorem Record.member (a : Record s q j k) (c : Cone)
    (ok : q.target ∈ (if q.body.total.val ≤ 30 then c.fresh else c.immune)) :
    q.target ∈ c.targets j := by
  have union : q.target ∈ merge c.fresh c.immune := by
    split at ok
    · exact merged (.inl ok)
    · exact merged (.inr ok)
  cases a with
  | kept | old => exact union
  | saturated b =>
    have n : q.body.total.val = 31 := b.2.1
    rw [if_neg (by omega)] at ok;exact ok
  | decimal b =>
    have n : q.body.total.val < 31 := b.2.1.1
    rw [if_pos (by omega)] at ok;exact ok
  | seed _ _ n => rw [if_pos (by omega)] at ok;exact ok

private def bill (j : Nat) : List Target → Nat
  | [] => 0
  | t::ts => price j t + bill j ts

private def address (j : Nat) (t : Target) : List Target → Nat
  | [] => 0
  | x::xs => if t = x then 0 else price j x + address j t xs

variable {ts : List Target} {t z : Target} {c : Cone}

private theorem within (mem : t ∈ ts) (small : k < price j t) :
    address j t ts + k < bill j ts := by
  induction ts with
  | nil => exact False.elim (List.not_mem_nil _ mem)
  | cons x xs ih =>
    rw [address,bill];split
    · subst x;rw [Nat.zero_add];exact Nat.lt_add_right _ small
    · rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (ih ((List.mem_cons.mp mem).resolve_left ‹_›)) _

private theorem decode (x : k < price j t) (y : l < price j z)
    (a : t ∈ ts) (b : z ∈ ts) (eq : address j t ts + k = address j z ts + l) :
    t = z ∧ k = l := by
  induction ts with
  | nil => exact False.elim (List.not_mem_nil _ a)
  | cons u us ih =>
    rw [address,address] at eq
    split at eq <;> split at eq
    · subst t;subst z;exact ⟨rfl,Nat.add_left_cancel eq⟩
    · subst t;omega
    · subst z;omega
    · rw [Nat.add_assoc,Nat.add_assoc (price j u) (address j z us)] at eq
      exact ih ((List.mem_cons.mp a).resolve_left ‹_›) ((List.mem_cons.mp b).resolve_left ‹_›)
        (Nat.add_left_cancel eq)

private def Cone.block (c : Cone) (j : Nat) := bill j (c.targets j)

def Cone.cost (c : Cone) := offset c.block 5

private def Encoded (c : Cone) (s q : State) (n : Nat) :=
  ∃ j k, Record s q j k ∧ TimerRange.restarted s q = reset j ∧
    q.target ∈ c.targets j ∧ j < 5 ∧ k < histories q.target j ∧
    n = offset c.block j + (address j q.target (c.targets j) +
      (k * TimerRange.laneWidth (reset j) + TimerRange.code s q))

private theorem timer (h : Source w s) (grid : s.now.val%5 = 0) (live : Capacity.Reachable w s q)
    (tag : TimerRange.restarted s q = reset j) :
    TimerRange.code s q < TimerRange.laneWidth (reset j) := by
  obtain ⟨on,path,rfl⟩ := live
  rw [← tag];exact TimerRange.code_lt w s path grid h.start h.stop on

private theorem Encoded.small {n : Nat} (a : Encoded c s q n) (h : Source w s)
    (grid : s.now.val%5 = 0) (live : Capacity.Reachable w s q) : n < c.cost := by
  obtain ⟨j,k,_,tag,mem,lt,room,rfl⟩ := a
  exact before lt (within mem (pair_lt room (timer h grid live tag)))

private theorem Encoded.unique {n : Nat} (a : Encoded c s q n) (b : Encoded c s r n)
    (h : Source w s) (grid : s.now.val%5 = 0) (x : Capacity.Reachable w s q)
    (y : Capacity.Reachable w s r) (time : q.now = r.now) :
    q.body = r.body ∧ q.held = r.held ∧ q.safe = r.safe := by
  obtain ⟨i,k,left,p,m,_,u,rfl⟩ := a
  obtain ⟨j,l,right,z,t,_,v,eq⟩ := b
  have a := timer h grid x p
  have b := timer h grid y z
  have first := within m (pair_lt u a)
  have second := within t (pair_lt v b)
  obtain ⟨rfl,same⟩ := same_block (size:=c.block) first second eq
  obtain ⟨target,raw⟩ := decode (pair_lt u a) (pair_lt v b) m t same
  obtain ⟨pose,spin,held⟩ := Target.mk.inj target
  obtain ⟨hist,clock⟩ := pair_inj a b raw
  obtain ⟨alt,low,turns,total,resets⟩ := left.restore right h grid x y p z pose hist
  obtain ⟨on,i,rfl⟩ := x
  obtain ⟨run,j,rfl⟩ := y
  obtain ⟨safe,delay⟩ := TimerRange.injective w s i j grid h.start h.stop on run time (p.trans z.symm) clock
  exact ⟨Eq.mpr (Body.mk.injEq ..) ⟨pose,alt,low,spin,resets,turns,total,delay⟩,held,safe⟩

-- Exactly one extra ticket at launch: the unfiltered root. Prefix
-- arrivals, including same-time taps, must pass a probe like any child.
def width (u : Window) (stamp : Word) (vs : List Version) (outside : List Target) :=
  min (Capacity.atRoot u.world u.root.1)
    ((cone u stamp vs outside).cost + if u.root.1.now = stamp then 1 else 0)

theorem layer (h : Source u.world u.root.1) (grid : u.root.1.now.val%5 = 0) (xs : List State)
    (live : ∀ q ∈ xs, Capacity.Live u.world u.root.1 stamp q)
    (visits : VisitCost.Admitted xs) (passed : ∀ q ∈ xs, Entered u vs outside q) :
    xs.length ≤ width u stamp vs outside := by
  refine Nat.le_min.mpr ⟨Capacity.layer h grid xs live visits,?_⟩
  let c := cone u stamp vs outside
  let slot (q : State) (n : Nat) :=
    (q = u.root.1 ∧ n = c.cost) ∨ Encoded c u.root.1 q n
  have existsSlot (q : State) (m : q ∈ xs) : ∃ n, slot q n := by
    by_cases root : q = u.root.1
    · exact ⟨_,Or.inl ⟨root,rfl⟩⟩
    obtain ⟨reach,time⟩ := live q m
    have ok := covered (passed q m) root
    rw [time] at ok
    obtain ⟨j,k,rec',tag,lt,room⟩ := classify h reach
    have mem := rec'.member c (by split <;> rename_i e <;> simpa [c,cone,e] using ok)
    exact ⟨_,Or.inr ⟨j,k,rec',tag,mem,lt,room,rfl⟩⟩
  let f := fun q => if m : q ∈ xs then Classical.choose (existsSlot q m) else 0
  have found (q : State) (m : q ∈ xs) : slot q (f q) := by
    dsimp only [f];rw [dif_pos m];exact Classical.choose_spec (existsSlot q m)
  apply Space.length_of_injection xs f
  · intro q m
    rcases found q m with ⟨rfl,eq⟩|a
    · rw [eq,if_pos (live _ m).2];exact Nat.lt_succ_self _
    · exact Nat.lt_add_right _ (a.small h grid (live _ m).1)
  · intro i j eq
    have a := List.get_mem xs i.val i.isLt
    have b := List.get_mem xs j.val j.isLt
    have x := live _ a
    have y := live _ b
    have left := found _ a
    rw [eq] at left
    rcases left with ⟨p,n⟩|first <;> rcases found _ b with ⟨z,k⟩|second
    · have same := p.trans z.symm
      exact VisitCost.unique visits i j (congrArg State.body same) (congrArg State.held same)
        (congrArg State.safe same)
    · exact False.elim ((Nat.ne_of_lt (second.small h grid y.1)) n)
    · exact False.elim ((Nat.ne_of_lt (first.small h grid x.1)) k)
    · obtain ⟨body,held,safe⟩ := first.unique second h grid x.1 y.1 (x.2.trans y.2.symm)
      exact VisitCost.unique visits i j body held safe

-- A sufficient condition independent of row heights. The actual width
-- above discounts high rows and blocks with only one enabled lane.
private def worst (j : Nat) := slots (PoseRange.heightWidth 0) j * TimerRange.laneWidth (reset j)

private theorem bill_le (j : Nat) (ts : List Target) : bill j ts ≤ worst j * ts.length := by
  induction ts with
  | nil => simp [bill]
  | cons t ts ih =>
    have bound : price j t ≤ worst j := by
      apply Nat.mul_le_mul_right
      have height := PoseRange.heightWidth_anti (Nat.zero_le t.pose.row.toNat)
      unfold histories
      match j with
      | 0 | 1 | 2 => exact Nat.mul_le_mul_right _ height
      | 3 | _+4 => exact Nat.le_refl _
    rw [bill,List.length_cons,Nat.mul_succ,Nat.add_comm (worst j * ts.length)]
    exact Nat.add_le_add bound ih

theorem Cone.cost_le (c : Cone) (n : Nat) (small : ∀ j < 5, (c.targets j).length ≤ n) :
    c.cost ≤ 985379162950270 * n := by
  have limit (i : Nat) (hi : i ≤ 5) : offset c.block i ≤ offset worst i * n := by
    induction i with
    | zero => simp [offset]
    | succ i ih =>
      rw [offset,offset,Nat.add_mul]
      exact Nat.add_le_add (ih (by omega)) (Nat.le_trans (bill_le i _) (Nat.mul_le_mul_left _ (small i hi)))
  rw [← show offset worst 5 = 985379162950270 by decide]
  exact limit 5 (Nat.le_refl _)

theorem strict (small : ∀ j < 5, ((cone u stamp vs outside).targets j).length ≤ 771) :
    width u stamp vs outside < Capacity.atRoot u.world u.root.1 := by
  have cost := (cone u stamp vs outside).cost_le 771 small
  have floor := Capacity.root_floor u.world u.root.1
  unfold width;split <;> omega

end FirstLock.ConeCost
