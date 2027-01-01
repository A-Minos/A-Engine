import PoseRange
import TurnQueue

/- Graph::reachable. Count all enqueues, not just the surviving labels.
   Overapproximate the travel guards by allowing every resulting update;
   no assumption about the order in which arrivals improve a row. -/
namespace FirstLock.ApproachCost
open TurnQueue

structure Label where
  low : Int
  turns : Fin 64
  resets : Fin 16
  phase : Nat
  expiring : Bool

def fresh (y : Int) (p : Nat) : Label := ⟨y,0,0,p,false⟩

inductive Move where
  | tap (e : Edge)
  | record
  | descend

-- record is the optional new low without crossing a row. A descent
-- loses phase, whereas a slam to a new low keeps the incoming phase.
def advance (a : Label) (p q : Int) : Move → Label
  | .record => fresh p a.phase
  | .descend => if q < a.low then fresh q 0 else {a with phase:=0}
  | .tap e =>
    let b := {a with resets:=cap 15 (a.resets.val+1)}
    match e with
    | .hold | .holdSlam => fresh q 959998
    | .slam => if q < p ∧ q < a.low then fresh q a.phase else b
    | .shift => b
    | .turn => {b with turns:=cap 63 (a.turns.val+1)}
    | .kick => {b with turns:=cap 63 (a.turns.val+1),phase:=min a.phase 99998}

variable {V : Nat} {root a b : Label}

structure Graph (V : Nat) where
  world : World
  pose : Fin V → Pose
  clear : ∀ i, blocked world.board (pose i) = false

def Graph.y (g : Graph V) (i : Fin V) := signed (g.pose i).y

private def Phase (root a : Label) :=
  a.phase = root.phase ∨ a.phase = 0 ∨ a.phase = 99998 ∨ a.phase = 959998

-- Without a refresh the original low and expiry bit persist. Each
-- increase of turns since that snapshot also increases uncapped resets.
private def Original (root a : Label) :=
  a.low = root.low ∧ a.expiring = root.expiring ∧ root.turns.val ≤ a.turns.val ∧
    min 15 (a.turns.val-root.turns.val) ≤ a.resets.val

private instance (r a : Label) : Decidable (Original r a) := by unfold Original;infer_instance

private def Valid (root a : Label) := Phase root a ∧ (Original root a ∨
  (-2 ≤ a.low ∧ a.low ≤ 37 ∧ a.expiring = false ∧ min 15 a.turns.val ≤ a.resets.val))

private theorem reset (g : Graph V) (i : Fin V) (p : Nat)
    (h : p = root.phase ∨ p = 0 ∨ p = 99998 ∨ p = 959998) : Valid root (fresh (g.y i) p) := by
  obtain ⟨l,u⟩ := PoseRange.clear_y (w:=g.world) (g.clear i)
  exact ⟨h,.inr ⟨l,u,rfl,Nat.le_refl 0⟩⟩

private theorem move (g : Graph V) (i j : Fin V) (h : Valid root a) (m : Move) :
    Valid root (advance a (g.y i) (g.y j) m) := by
  cases m with
  | record => exact reset g i _ h.1
  | descend =>
    simp only [advance];split
    · exact reset g j _ (.inr (.inl rfl))
    · exact ⟨.inr (.inl rfl),h.2⟩
  | tap e =>
    have update (t : Fin 64) (p : Nat) (lo : a.turns.val ≤ t.val) (hi : t.val ≤ a.turns.val+1)
        (ph : p = root.phase ∨ p = 0 ∨ p = 99998 ∨ p = 959998) :
        Valid root {a with turns:=t,resets:=cap 15 (a.resets.val+1),phase:=p} := by
      refine ⟨ph,?_⟩
      rcases h.2 with old|new
      · exact .inl ⟨old.1,old.2.1,Nat.le_trans old.2.2.1 lo,by
          have := old.2.2.2;simp only [cap];omega⟩
      · exact .inr ⟨new.1,new.2.1,new.2.2.1,by have := new.2.2.2;simp only [cap];omega⟩
    have side := update _ _ (Nat.le_refl _) (Nat.le_succ _) h.1
    cases e with
    | hold | holdSlam => exact reset g j _ (.inr (.inr (.inr rfl)))
    | shift => exact side
    | slam =>
      simp only [advance];split
      · exact reset g j _ h.1
      · exact side
    | turn | kick =>
      apply update <;> first | exact h.1 | (simp only [cap];omega) | (have := h.1;unfold Phase at this;omega)

-- For an uncapped reset counter r, the turn delta has r+1 choices.
-- At the cap it has 64. Place these blocks at triangular offsets.
private def offset (r : Fin 16) := r.val*(r.val+1)/2

private theorem before (r s : Fin 16) (lt : r.val < s.val) : offset r + r.val < offset s := by
  have all : ∀ r s : Fin 16, r.val < s.val → offset r + r.val < offset s := by
    unfold offset;decide
  exact all r s lt

private def delta (r a : Label) := if Original r a then a.turns.val-r.turns.val else a.turns.val

private def row (r a : Label) := if Original r a then 40 else (a.low+2).toNat

private def phase (a : Label) :=
  if a.phase = 0 then 0 else if a.phase = 99998 then 1 else if a.phase = 959998 then 2 else 3

private def slot (r a : Label) := offset a.resets + delta r a

private theorem bounds (h : Valid root a) : row root a < 41 ∧ phase a < 4 ∧
    slot root a < 184 ∧ min 15 (delta root a) ≤ a.resets.val := by
  have low : row root a < 41 ∧ min 15 (delta root a) ≤ a.resets.val := by
    unfold row delta;split
    · rename_i old;exact ⟨by decide,old.2.2.2⟩
    · rename_i no;obtain ⟨l,u,_,r⟩ := h.2.resolve_left no
      have := Int.toNat_of_nonneg (show 0 ≤ a.low+2 by omega)
      exact ⟨by omega,r⟩
  have top : offset a.resets ≤ 120 := by
    have : ∀ r : Fin 16, offset r ≤ 120 := by unfold offset;decide
    exact this _
  refine ⟨low.1,?_,?_,low.2⟩
  · unfold phase;repeat' first | decide | split
  · unfold slot delta;split <;> omega

private theorem unpack (ha : Valid root a) (hb : Valid root b)
    (e : slot root a = slot root b) : a.resets = b.resets ∧ delta root a = delta root b := by
  have left := (bounds ha).2.2.2
  have right := (bounds hb).2.2.2
  unfold slot at e
  rcases Nat.lt_trichotomy a.resets.val b.resets.val with lt|eq|gt
  · have := before _ _ lt;omega
  · rw [Fin.ext eq] at e;exact ⟨Fin.ext eq,Nat.add_left_cancel e⟩
  · have := before _ _ gt;omega

def width := 41*4*184

def pushBound (V : Nat) := 2*V+2+V*width

def rechargeBound (V : Nat) := 3*V+8*V

abbrev Node (V : Nat) := Fin V × Label

private def code (root : Label) (x : Node V) :=
  ((x.1.val*41+row root x.2)*4+phase x.2)*184+slot root x.2

private theorem code_lt {x : Node V} (h : Valid root x.2) : code root x < V*width := by
  have := bounds h
  unfold code width;omega

private theorem decode (ha : Valid root a) (hb : Valid root b) (r : row root a = row root b)
    (p : phase a = phase b) (e : slot root a = slot root b) : a = b := by
  obtain ⟨resets,d⟩ := unpack ha hb e
  have ph : a.phase = b.phase := by
    have := ha.1;have := hb.1
    unfold Phase at *;unfold phase at p
    repeat' first | contradiction | omega | split at p
  have recover {a : Label} (h : Valid root a) :
      (if row root a = 40 then root.low else (row root a:Int)-2) = a.low ∧
      (if row root a = 40 then root.expiring else false) = a.expiring ∧
      (if row root a = 40 then root.turns.val else 0) + delta root a = a.turns.val := by
    unfold row delta;split
    · rename_i old;simp only [if_true]
      exact ⟨old.1.symm,old.2.1.symm,Nat.add_sub_of_le old.2.2.1⟩
    · rename_i no;obtain ⟨l,u,exp,_⟩ := h.2.resolve_left no
      have := Int.toNat_of_nonneg (show 0 ≤ a.low+2 by omega)
      simp only [if_neg (by omega : (a.low+2).toNat ≠ 40),exp,Nat.zero_add]
      exact ⟨by omega,trivial,trivial⟩
  have same := recover ha
  rw [r,d] at same
  obtain ⟨low,exp,turns⟩ := recover hb
  cases a;cases b
  simp only [Label.mk.injEq]
  exact ⟨same.1.symm.trans low,Fin.ext (same.2.2.symm.trans turns),resets,ph,same.2.1.symm.trans exp⟩

private theorem code_inj {x y : Node V} (hx : Valid root x.2) (hy : Valid root y.2)
    (e : code root x = code root y) : x = y := by
  have := bounds hx;have := bounds hy
  unfold code at e
  exact Prod.ext (Fin.ext (by omega)) (decode hx hy (by omega) (by omega) (by omega))

private def Unique {α : Type} (xs : List α) :=
  ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j

private theorem cons {α : Type} {xs : List α} {x : α} (tail : Unique xs) (new : x ∉ xs) :
    Unique (x::xs) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j;change x = xs.get j at eq;exact False.elim (new (eq.symm ▸ List.get_mem xs j.val j.isLt))
  · rename_i i;change xs.get i = x at eq;exact False.elim (new (eq ▸ List.get_mem xs i.val i.isLt))
  · exact congrArg Fin.succ (tail _ _ eq)

-- An Entrance is keyed by vertex and fresh bit, not by its resulting
-- label. Hold and HoldSlam are seeded separately even if they coincide.
inductive Seeds (g : Graph V) (r : Label) : List (Node V) → Prop where
  | regular (i : Fin V) : Seeds g r [(i,r)]
  | boundary (entries : List (Fin V × Bool)) (holds : List (Fin V))
      (set : ∀ i j : Fin entries.length, entries.get i = entries.get j → i = j)
      (sides : holds.length ≤ 2) :
    Seeds g r (entries.map (fun x => (x.1,if x.2 then fresh (g.y x.1) 0 else {r with phase:=0})) ++
      holds.map (fun i => (i,fresh (g.y i) 959998)))

variable {g : Graph V} {seed seen history : List (Node V)}

private theorem starts (h : Seeds g root seed) :
    seed.length ≤ 2*V+2 ∧ ∀ x ∈ seed, Valid root x.2 := by
  have old : Original root root := ⟨rfl,rfl,Nat.le_refl _,by omega⟩
  cases h with
  | regular i =>
    refine ⟨by simp,?_⟩
    intro x mem;rcases List.mem_cons.mp mem with rfl|bad
    · exact ⟨.inl rfl,.inl old⟩
    · cases bad
  | boundary entries holds set sides =>
    have n : entries.length ≤ 2*V := by
      apply Space.length_of_injection entries (fun x => x.1.val*2+if x.2 then 1 else 0)
      · rintro ⟨i,b⟩ _;cases b <;> simp <;> omega
      · intro i j eq;apply set i j
        generalize entries.get i = x at eq ⊢
        generalize entries.get j = y at eq ⊢
        obtain ⟨a,u⟩ := x;obtain ⟨b,v⟩ := y
        cases u <;> cases v <;> simp [Fin.ext_iff] at eq ⊢ <;> omega
    refine ⟨by rw [List.length_append,List.length_map,List.length_map];omega,?_⟩
    intro x mem
    have left {α : Type} {x : α} (xs ys : List α) (h : x ∈ xs++ys) : x ∈ xs ∨ x ∈ ys := by
      induction xs with
      | nil => exact .inr h
      | cons a xs ih =>
        rcases List.mem_cons.mp h with rfl|m
        · exact .inl (List.mem_cons_self ..)
        · exact (ih m).imp_left (List.mem_cons_of_mem _)
    rcases left _ _ mem with m|m
    · obtain ⟨⟨i,f⟩,_,rfl⟩ := List.mem_map.mp m
      cases f
      · exact ⟨.inr (.inl rfl),.inl old⟩
      · exact reset g i _ (.inr (.inl rfl))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact reset g i _ (.inr (.inr (.inr rfl)))

-- Flatten the rows, comparing labels only at the same vertex.
def dominates (x y : Node V) :=
  x.1 = y.1 ∧ y.2.low ≤ x.2.low ∧ x.2.turns.val ≤ y.2.turns.val ∧
    x.2.resets.val ≤ y.2.resets.val ∧ x.2.phase ≤ y.2.phase ∧ (x.2.expiring → y.2.expiring)

private instance (x y : Node V) : Decidable (dominates x y) := by unfold dominates;infer_instance

private theorem trans {x y z : Node V} (a : dominates x y) (b : dominates y z) : dominates x z := by
  obtain ⟨i,l,t,r,p,e⟩ := a
  obtain ⟨j,m,u,s,q,f⟩ := b
  exact ⟨i.trans j,Int.le_trans m l,Nat.le_trans t u,Nat.le_trans r s,Nat.le_trans p q,fun h => f (e h)⟩

-- The history counts every successful push, including stale queue items.
-- A source need only have been enqueued; removing the current label during
-- expansion does not prevent the rest of its outgoing edges from running.
inductive Trace (g : Graph V) (seed : List (Node V)) : List (Node V) → List (Node V) → Prop where
  | start : Trace g seed seed []
  | push {row xs} (prev : Trace g seed row xs) (x : Node V) (j : Fin V) (m : Move)
      (source : x ∈ seed ∨ x ∈ xs) (y : Node V)
      (step : y = (j,advance x.2 (g.y x.1) (g.y j) m))
      (pass : ¬∃ z ∈ row, dominates z y) :
    Trace g seed (y :: row.filter (fun old => !decide (dominates y old))) (y::xs)

private theorem log (start : Seeds g root seed) (h : Trace g seed seen history) :
    Unique history ∧ ∀ x ∈ history, Valid root x.2 ∧ ∃ z ∈ seen, dominates z x := by
  induction h with
  | start => exact ⟨fun i => Fin.elim0 i,by simp⟩
  | @push row xs _ x j m source y step pass ih =>
    have valid : Valid root x.2 := source.elim ((starts start).2 x) (fun h => (ih.2 x h).1)
    refine ⟨cons ih.1 (fun mem => pass (ih.2 y mem).2),?_⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl|old
    · refine ⟨by rw [step];exact move g _ _ valid _,_,List.mem_cons_self ..,?_⟩
      exact ⟨rfl,Int.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩
    · obtain ⟨good,w,member,cover⟩ := ih.2 z old
      refine ⟨good,?_⟩
      by_cases better : dominates y w
      · exact ⟨y,List.mem_cons_self ..,trans better cover⟩
      · exact ⟨w,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member,by simp [better]⟩),cover⟩

theorem pushes (start : Seeds g root seed) (h : Trace g seed seen history) :
    seed.length + history.length ≤ pushBound V := by
  obtain ⟨unique,ok⟩ := log start h
  have n : history.length ≤ V*width := by
    apply Space.length_of_injection history (code root) (fun x m => code_lt (ok x m).1)
    intro i j eq
    exact unique i j (code_inj (ok _ (List.get_mem ..)).1 (ok _ (List.get_mem ..)).1 eq)
  exact Nat.add_le_add (starts start).1 n

-- may_recharge has a separate queue. The two checks on outgoing edges
-- differ: only Slam seeds the queue; all but the Hold pair propagate.
private def slam (a : Fin V × Edge) := a.2 == .slam
private def localEdge (a : Fin V × Edge) := a.2 != .hold && a.2 != .holdSlam

-- Each face has at most three turns, two sides and one Hold. A side
-- or Hold may have both a bare and a slammed edge. A ray is below the
-- current cell in a field of 39 rows, so it has at most 38 entries.
structure Fan (V : Nat) where
  ray : List (Fin V)
  out : List (Fin V × Edge)
  height : ray.length ≤ 38
  degree : out.length ≤ 9
  sides : (out.filter slam).length ≤ 2
  localDegree : (out.filter localEdge).length ≤ 7

private def single (x : Option (Fin V)) := match x with
  | none => []
  | some i => [i]

private theorem one (x : Option (Fin V)) : (single x).length ≤ 1 := by cases x <;> simp [single]

def Fan.seeds (f : Fan V) (g : Graph V) (i : Fin V) (high : Int) (boundary : Bool) :=
  let below := if g.y i < high && (boundary || !f.ray.isEmpty) then some i
    else f.ray.find? fun j => decide (g.y j < high)
  single below ++ ((f.out.filter slam).map Prod.fst).filter (fun j => decide (g.y j < high))

def Fan.follow (f : Fan V) := single f.ray.head? ++ (f.out.filter localEdge).map Prod.fst

private theorem follow_bound (f : Fan V) : f.follow.length ≤ 8 := by
  rw [Fan.follow,List.length_append,List.length_map]
  exact Nat.add_le_add (one _) f.localDegree

structure Sweep (V : Nat) where
  graph : Graph V
  fan : Fin V → Fan V
  high : Fin V → Int
  boundary : Bool

-- Charge the entire ray even when find stops early.
def Sweep.init (s : Sweep V) : List (Fin V) → List (Fin V) × Nat
  | [] => ([],0)
  | i::is =>
    let f := s.fan i
    let tail := s.init is
    (f.seeds s.graph i (s.high i) s.boundary ++ tail.1, f.ray.length + f.out.length + tail.2)

private theorem start_cost (s : Sweep V) (xs : List (Fin V)) :
    (s.init xs).1.length ≤ 3*xs.length ∧ (s.init xs).2 ≤ 47*xs.length := by
  induction xs with
  | nil => simp [Sweep.init]
  | cons i xs ih =>
    have shorter (l : List (Fin V)) (p : Fin V → Bool) : (l.filter p).length ≤ l.length := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons x l ih => rw [List.filter_cons];split <;> simp only [List.length_cons] <;> omega
    have bound : ((s.fan i).seeds s.graph i (s.high i) s.boundary).length ≤ 3 := by
      simp only [Fan.seeds,List.length_append]
      rw [show 3 = 1+2 from rfl]
      refine Nat.add_le_add (one _) (Nat.le_trans (shorter _ _) ?_)
      rw [List.length_map];exact (s.fan i).sides
    have := (s.fan i).degree;have := (s.fan i).height
    simp only [Sweep.init,List.length_cons,List.length_append];omega

-- done represents the set of may_recharge bits. A second pop counts
-- even when the bit is already set; only the first scans adjacency.
inductive Recharge (s : Sweep V) : List (Fin V) → List (Fin V) → Nat → Nat → Prop where
  | start : Recharge s (s.init (Space.values V)).1 [] 0 (s.init (Space.values V)).2
  | stale {i rest done pops scans} (prev : Recharge s (i::rest) done pops scans) (h : i ∈ done) :
    Recharge s rest done (pops+1) scans
  | expand {i rest done pops scans} (prev : Recharge s (i::rest) done pops scans) (h : i ∉ done) :
    Recharge s (rest ++ (s.fan i).follow) (i::done) (pops+1) (scans+1+(s.fan i).out.length)

def scanBound (V : Nat) := 47*V+10*V

theorem recharge {s : Sweep V} {work done : List (Fin V)} {pops scans : Nat}
    (h : Recharge s work done pops scans) :
    pops + work.length ≤ rechargeBound V ∧ done.length ≤ V ∧ scans ≤ scanBound V := by
  have inv : Unique done ∧ pops + work.length ≤ 3*V+8*done.length ∧
      scans ≤ 47*V+10*done.length := by
    induction h with
    | start =>
      have n (k : Nat) : (Space.values k).length = k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Space.values,List.length_cons,List.length_map,ih]
      have := start_cost s (Space.values V)
      rw [n] at this
      exact ⟨fun i => Fin.elim0 i,by simp;exact this⟩
    | stale _ _ ih =>
      refine ⟨ih.1,?_,ih.2.2⟩
      rw [List.length_cons] at ih;omega
    | @expand i rest done pops scans _ new ih =>
      have := follow_bound (s.fan i);have := (s.fan i).degree
      refine ⟨cons ih.1 new,?_⟩
      simp only [List.length_cons,List.length_append] at ih ⊢;omega
  have size : done.length ≤ V := Space.length_of_injection done Fin.val
    (fun i _ => i.isLt) (fun i j eq => inv.1 i j (Fin.ext eq))
  unfold rechargeBound scanBound;omega

end FirstLock.ApproachCost
