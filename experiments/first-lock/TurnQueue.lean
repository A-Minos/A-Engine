import TurnTravel

/- The last_turns worklist, with vertices named by their pose, Spin and
   Hold flag. Lists preserve the order of incoming arcs, including loops
   and duplicates. Each pop reads the destination's three words once. -/
namespace FirstLock.TurnQueue
open TurnMask

abbrev Turns := Lane → Mask

def empty : Turns := fun _ => 0
def all : Turns := fun _ => BitVec.allOnes 64

def join (a b : Turns) : Turns := fun lane => a lane ||| b lane

private instance : DecidableEq Turns := fun x y =>
  decidable_of_iff (x .free = y .free ∧ x .spent = y .spent ∧ x .expiring = y .expiring)
    ⟨fun h => funext fun l => by cases l;exact h.1;exact h.2.1;exact h.2.2,
     by rintro rfl;exact ⟨rfl,rfl,rfl⟩⟩

inductive Edge where
  | turn | kick | hold | holdSlam | shift | slam
  deriving DecidableEq

structure Arc (vertices : List Target) where
  src : Target
  edge : Edge
  member : src ∈ vertices

structure Network where
  vertices : List Target
  incoming : Target → List (Arc vertices)

def Edge.enabled (instant : Bool) : Edge → Bool
  | .slam | .holdSlam => instant
  | _ => true

def before (highest : Highest) (src dst : Target) (m : Turns) : Edge → Turns
  | .turn | .kick => fun l => turnBack (m l)
  | .hold | .holdSlam => if (m .free).getLsb 0 then all else empty
  | .slam =>
    let y := signed dst.pose.y
    if y < signed src.pose.y && y < highest src && (m .free).getLsb 0 then all else m
  | .shift => m

structure Work where
  masks : TurnMask.Table
  queue : List Target

def initial (g : Network) (seed : TurnMask.Table) : Work :=
  ⟨seed,g.vertices.filter (fun v => decide (seed v ≠ empty))⟩

-- Store all three words eagerly. A chain of unevaluated joins would
-- recompute an entire cycle every time a successor queried a lane.
private def words (free spent expiring : Mask) : Turns
  | .free => free
  | .spent => spent
  | .expiring => expiring

@[noinline] private def push (a : Work) (src : Target) (free spent expiring : Mask) : Work :=
  ⟨fun v => if v = src then words free spent expiring else a.masks v, a.queue ++ [src]⟩

private theorem pushed (a : Work) (src : Target) (m : Turns) :
    push a src (m .free) (m .spent) (m .expiring) =
      ⟨fun v => if v = src then m else a.masks v, a.queue ++ [src]⟩ := by
  have packed : words (m .free) (m .spent) (m .expiring) = m := by
    funext l;cases l <;> rfl
  unfold push;rw [packed]

-- The table's mathematical domain extends past the vertex list so
-- last_wait can read it directly. Only graph vertices can be updated.
def relax {vs : List Target} (height : Highest) (instant : Bool) (dst : Target)
    (m : Turns) (a : Work) (arc : Arc vs) : Work :=
  let old := a.masks arc.src
  if old = all ∨ ¬arc.edge.enabled instant then a else
  let new := join old (before height arc.src dst m arc.edge)
  if new = old then a else push a arc.src (new .free) (new .spent) (new .expiring)

def pop (g : Network) (height : Highest) (instant : Bool) (table : TurnMask.Table)
    (dst : Target) (tail : List Target) : Work :=
  (g.incoming dst).foldl (relax height instant dst (table dst)) ⟨table,tail⟩

private def drain (g : Network) (height : Highest) (instant : Bool) : Nat → Work → Work
  | 0,a => a
  | _+1,⟨t,[]⟩ => ⟨t,[]⟩
  | n+1,⟨t,d::ds⟩ => drain g height instant n (pop g height instant t d ds)

def solve (g : Network) (height : Highest) (instant : Bool) (seed : TurnMask.Table) :=
  drain g height instant (192*g.vertices.length) (initial g seed)

-- A queued vertex costs one unit. Every enqueue, including the initial
-- one for a nonempty seed, is paid for by a newly set bit. This avoids
-- assuming the queue has distinct vertices or the graph is acyclic.
def Sub (x y : Turns) := ∀ lane bit, has (x lane) bit → has (y lane) bit

variable {x y z : Turns}

private theorem Sub.refl (x : Turns) : Sub x x := fun _ _ h => h
private theorem Sub.trans (a : Sub x y) (b : Sub y z) : Sub x z :=
  fun l i h => b l i (a l i h)
private theorem bottom (x : Turns) : Sub empty x := by
  intro l i h
  have no : has (empty l) i = false := BitVec.getLsb_zero
  rw [no] at h;cases h
private theorem top (x : Turns) : Sub x all := by
  intro l i _
  exact BitVec.getLsb_allOnes.trans (decide_eq_true i.isLt)
private theorem both (x y : Turns) : Sub x (join x y) ∧ Sub y (join x y) :=
  ⟨fun _ _ h => (union_bit ..).mpr (.inl h),fun _ _ h => (union_bit ..).mpr (.inr h)⟩

theorem Sub.absorb (h : Sub x y) (lane : Lane) : y lane ||| x lane = y lane := by
  apply BitVec.eq_of_getLsb_eq;intro i
  rw [BitVec.getLsb_or]
  have le := h lane i
  unfold has at le
  cases hx : (x lane).getLsb i.val with
  | false => simp
  | true => simp [le hx]

private def holes (m : Mask) (indices : List (Fin 64)) :=
  indices.foldr (fun i n => n + if has m i then 0 else 1) 0

private theorem holes_order (u v : Mask) (le : ∀ i, has u i → has v i) (xs : List (Fin 64)) :
    holes v xs ≤ holes u xs ∧
    (holes v xs = holes u xs → ∀ i ∈ xs, has u i = has v i) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons i xs ih =>
    have step (m : Mask) : holes m (i::xs) = holes m xs + if has m i then 0 else 1 := rfl
    rw [step,step]
    have bit := le i
    have a : (if has v i then 0 else 1 : Nat) ≤ (if has u i then 0 else 1) := by
      cases hu : has u i <;> cases hv : has v i <;> simp [hu,hv] at bit ⊢
    refine ⟨Nat.add_le_add ih.1 a,?_⟩
    intro eq j mem
    have same : has u i = has v i ∧ holes v xs = holes u xs := by
      cases hu : has u i <;> cases hv : has v i <;> simp [hu,hv] at bit eq ⊢ <;> omega
    rcases List.mem_cons.mp mem with rfl|tail
    · exact same.1
    · exact ih.2 same.2 _ tail

private def missing (m : Mask) := holes m (Space.values 64)
private def room (m : Turns) := missing (m .free) + missing (m .spent) + missing (m .expiring)

private theorem strict (sub : Sub x y) (ne : y ≠ x) : room y < room x := by
  have atLane (l : Lane) : missing (y l) ≤ missing (x l) ∧
      (missing (y l) = missing (x l) → y l = x l) := by
    have h := holes_order _ _ (sub l) (Space.values 64)
    exact ⟨h.1,fun e => BitVec.eq_of_getLsb_eq fun i => (h.2 e i (Space.mem_values i)).symm⟩
  have f := atLane .free
  have s := atLane .spent
  have e := atLane .expiring
  unfold room
  apply Nat.lt_of_not_ge;intro h
  apply ne;funext l
  cases l
  · exact f.2 (by omega)
  · exact s.2 (by omega)
  · exact e.2 (by omega)

private def slots (t : TurnMask.Table) (vs : List Target) :=
  vs.foldr (fun v k => room (t v)+k) 0

private def cost (vs : List Target) (a : Work) := a.queue.length + slots a.masks vs

private theorem initial_cost (g : Network) (seed : TurnMask.Table) :
    cost g.vertices (initial g seed) ≤ 192*g.vertices.length := by
  have zero : room empty = 192 := by
    have none (xs : List (Fin 64)) : holes 0 xs = xs.length := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        have off : has 0 i = false := BitVec.getLsb_zero
        simp only [holes,List.foldr_cons,List.length_cons,off,Bool.false_eq_true,if_false] at ih ⊢
        rw [ih]
    have len (n : Nat) : (Space.values n).length = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Space.values,List.length_cons,List.length_map,ih]
    simp only [room,missing,empty,none,len]
  simp only [cost,initial]
  induction g.vertices with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [List.filter_cons,List.length_cons,show slots seed (v::vs) = room (seed v)+slots seed vs from rfl]
    split
    · rename_i h
      have smaller := strict (bottom _) (of_decide_eq_true h)
      rw [List.length_cons];omega
    · rename_i h
      have eq : seed v = empty := by simpa using h
      rw [eq];omega

private theorem updated (t : TurnMask.Table) (vs : List Target) (v : Target) (new : Turns)
    (smaller : room new < room (t v)) :
    let next := slots (fun q => if q = v then new else t q) vs
    next ≤ slots t vs ∧ (v ∈ vs → next < slots t vs) := by
  induction vs with
  | nil => simp [slots]
  | cons q vs ih =>
    simp only [slots,List.foldr_cons,List.mem_cons] at ih ⊢
    by_cases same : q = v
    · subst q;rw [if_pos rfl];omega
    · rw [if_neg same];exact ⟨Nat.add_le_add_left ih.1 _,fun mem =>
        Nat.add_lt_add_left (ih.2 (mem.resolve_left (Ne.symm same))) _⟩

-- During a scan no existing work is removed. In particular, changing
-- the vertex currently being scanned must queue it again.
private structure Scan (vs : List Target) (a b : Work) : Prop where
  grows : ∀ q, Sub (a.masks q) (b.masks q)
  todo : ∀ q ∈ a.queue, q ∈ b.queue
  same : ∀ q, q ∉ b.queue → b.masks q = a.masks q
  paid : cost vs b ≤ cost vs a

variable {vs : List Target} {a b c : Work}

private theorem Scan.refl (vs : List Target) (a : Work) : Scan vs a a :=
  ⟨fun _ => Sub.refl _,fun _ h => h,fun _ _ => rfl,Nat.le_refl _⟩

private theorem Scan.trans (left : Scan vs a b) (right : Scan vs b c) : Scan vs a c :=
  ⟨fun q => (left.grows q).trans (right.grows q),
   fun q h => right.todo q (left.todo q h),
   fun q absent => (right.same q absent).trans (left.same q (fun h => absent (right.todo q h))),
   Nat.le_trans right.paid left.paid⟩

private theorem relaxed (height : Highest) (instant : Bool) (dst : Target) (m : Turns)
    (a : Work) (arc : Arc vs) :
    let b := relax height instant dst m a arc
    Scan vs a b ∧ (arc.edge.enabled instant →
      Sub (before height arc.src dst m arc.edge) (b.masks arc.src)) := by
  simp only [relax]
  split
  · rename_i skip
    refine ⟨Scan.refl ..,fun enabled => ?_⟩
    rw [skip.resolve_right (fun notEnabled => notEnabled enabled)]
    exact top _
  · let extra := before height arc.src dst m arc.edge
    let new := join (a.masks arc.src) extra
    have le : Sub (a.masks arc.src) new := (both ..).1
    have got : Sub extra new := (both ..).2
    split
    · rename_i noChange
      change new = a.masks arc.src at noChange
      rw [noChange] at got
      exact ⟨Scan.refl ..,fun _ => got⟩
    · rename_i fresh
      rw [pushed]
      refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
      · intro q
        dsimp only;split
        · rename_i eq;rw [eq];exact le
        · exact Sub.refl _
      · exact fun q h => List.mem_append_of_mem_left _ h
      · intro q absent
        have ne : q ≠ arc.src := by
          rintro rfl
          exact absent (List.mem_append_of_mem_right _ (List.mem_cons_self ..))
        exact if_neg ne
      · have less := (updated a.masks vs arc.src new (strict le fresh)).2 arc.member
        change (a.queue ++ [arc.src]).length + slots (fun q => if q = arc.src then new else a.masks q) vs ≤
          a.queue.length + slots a.masks vs
        rw [List.length_append,List.length_cons,List.length_nil];omega
      · intro _
        dsimp only;rw [if_pos rfl];exact got

private theorem scanned (height : Highest) (instant : Bool) (dst : Target) (m : Turns)
    (a : Work) (arcs : List (Arc vs)) :
    let b := arcs.foldl (relax height instant dst m) a
    Scan vs a b ∧ ∀ arc ∈ arcs, arc.edge.enabled instant →
      Sub (before height arc.src dst m arc.edge) (b.masks arc.src) := by
  induction arcs generalizing a with
  | nil => exact ⟨Scan.refl ..,by simp⟩
  | cons arc arcs ih =>
    obtain ⟨first,here⟩ := relaxed height instant dst m a arc
    obtain ⟨later,there⟩ := ih (relax height instant dst m a arc)
    refine ⟨first.trans later,fun edge mem ok => ?_⟩
    rcases List.mem_cons.mp mem with rfl|tail
    · exact (here ok).trans (later.grows _)
    · exact there _ tail ok

def Covers (g : Network) (height : Highest) (instant : Bool) (t : TurnMask.Table) (dst : Target) :=
  ∀ arc ∈ g.incoming dst, arc.edge.enabled instant →
    Sub (before height arc.src dst (t dst) arc.edge) (t arc.src)

private structure Valid (g : Network) (height : Highest) (instant : Bool)
    (seed : TurnMask.Table) (a : Work) : Prop where
  kept : ∀ v, Sub (seed v) (a.masks v)
  closed : ∀ v ∈ g.vertices, v ∉ a.queue → Covers g height instant a.masks v

private theorem before_empty (height : Highest) (src dst : Target) (edge : Edge) :
    before height src dst empty edge = empty := by
  have zero : (empty .free).getLsb 0 = false := by decide
  cases edge with
  | turn | kick => funext _;change turnBack 0 = 0;decide
  | shift => rfl
  | hold | holdSlam | slam => simp [before,zero]

private theorem started (g : Network) (height : Highest) (instant : Bool) (seed : TurnMask.Table) :
    Valid g height instant seed (initial g seed) := by
  refine ⟨fun _ => Sub.refl _,?_⟩
  intro v member absent arc _ _
  have off : seed v = empty := by
    by_cases h : seed v = empty
    · exact h
    · exact False.elim (absent (List.mem_filter.mpr ⟨member,decide_eq_true h⟩))
  simp only [initial,off,before_empty];exact bottom _

variable {g : Network} {height : Highest} {instant : Bool} {seed : TurnMask.Table}

private theorem popped (table : TurnMask.Table) (dst : Target) (tail : List Target)
    (ok : Valid g height instant seed ⟨table,dst::tail⟩) :
    let b := pop g height instant table dst tail
    Valid g height instant seed b ∧ cost g.vertices b < cost g.vertices ⟨table,dst::tail⟩ := by
  obtain ⟨scan,post⟩ := scanned height instant dst (table dst) ⟨table,tail⟩ (g.incoming dst)
  refine ⟨⟨fun v => (ok.kept v).trans (scan.grows v),?_⟩,?_⟩
  · intro v mem done arc edge enabled
    have fixed : (pop g height instant table dst tail).masks v = table v := scan.same v done
    rw [fixed]
    by_cases self : v = dst
    · subst v;exact post arc edge enabled
    · have absent : v ∉ dst::tail := fun h =>
        done (scan.todo _ ((List.mem_cons.mp h).resolve_left self))
      exact (ok.closed v mem absent arc edge enabled).trans (scan.grows _)
  · have paid : cost g.vertices (pop g height instant table dst tail) ≤
        cost g.vertices ⟨table,tail⟩ := scan.paid
    apply Nat.lt_of_le_of_lt paid
    simp only [cost,List.length_cons];omega

private theorem finished (n : Nat) (a : Work) (ok : Valid g height instant seed a)
    (budget : cost g.vertices a ≤ n) :
    let b := drain g height instant n a
    b.queue = [] ∧ Valid g height instant seed b := by
  induction n generalizing a with
  | zero =>
    have h : a.queue.length = 0 := by unfold cost at budget;omega
    exact ⟨List.length_eq_zero.mp h,ok⟩
  | succ n ih =>
    obtain ⟨table,q⟩ := a
    cases q with
    | nil => exact ⟨rfl,ok⟩
    | cons d tail =>
      obtain ⟨next,less⟩ := popped table d tail ok
      exact ih _ next (by omega)

-- The empty queue is proved, not assumed at fuel exhaustion. One unit
-- of fuel represents one pop and one whole scan of its incoming list.
theorem complete (g : Network) (height : Highest) (instant : Bool) (seed : TurnMask.Table) :
    let b := solve g height instant seed
    b.queue = [] ∧ (∀ v, Sub (seed v) (b.masks v)) ∧
      ∀ v ∈ g.vertices, Covers g height instant b.masks v := by
  obtain ⟨done,ok⟩ := finished _ _ (started g height instant seed) (initial_cost g seed)
  exact ⟨done,ok.kept,fun v mem => ok.closed v mem (by rw [done];simp)⟩

-- Edge labels are geometric facts, independent of the worklist and
-- of any counter bits. Ordinary horizontal edges cannot change height.
def Edge.matches (w : World) (s q : State) (k : Key) : Edge → Prop
  | .turn | .kick => k = .cw ∨ k = .ccw ∨ k = .half
  | .shift => (k = .left ∨ k = .right) ∧ q.body.pose.y = s.body.pose.y
  | .slam => (k = .left ∨ k = .right) ∧ w.instant s
  | .hold => k = .hold
  | .holdSlam => k = .hold ∧ w.instant s

def Geometry (g : Network) (w : World) (root : State) :=
  ∀ s k, AtCut w root s → k ≠ .soft → k ≠ .drop →
    let q := press w s k
    q ≠ s → q.done = false → q.target ∈ g.vertices ∧
      ∃ arc ∈ g.incoming q.target, arc.src = s.target ∧ arc.edge.matches w s q k

private theorem or_zero (m : Mask) : m ||| 0 = m := by
  apply BitVec.eq_of_getLsb_eq;intro i
  rw [BitVec.getLsb_or,show (0 : Mask).getLsb i.val = false from BitVec.getLsb_zero,Bool.or_false]

private theorem or_all (m : Mask) : m ||| BitVec.allOnes 64 = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getLsb_eq;intro i
  rw [BitVec.getLsb_or,BitVec.getLsb_allOnes,decide_eq_true i.isLt,Bool.or_true]

variable {w : World} {s q root : State} {k : Key} {edge : Edge}

private theorem slam (height : Highest) (m : Turns) (s q : State) (l : Lane) :
    before height s.target q.target m .slam l =
      shiftBack (decide (lower height s q.body)) (m l) (m .free) := by
  have low : (decide (signed q.target.pose.y < signed s.target.pose.y) &&
      decide (signed q.target.pose.y < height s.target)) = decide (lower height s q.body) := by
    simp [lower,State.target]
  simp only [before,low,shiftBack,resetBack]
  cases decide (lower height s q.body) <;> cases (m .free).getLsb 0 <;>
    simp only [all,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true,or_zero,or_all]

private theorem corresponds (height : Highest) (m : Turns) (l : Lane)
    (matchEdge : edge.matches w s q k) :
    before height s.target q.target m edge l = pull height s q m l k := by
  cases edge with
  | turn | kick => rcases matchEdge with rfl|rfl|rfl <;> rfl
  | shift =>
    obtain ⟨side,eq⟩ := matchEdge
    have no : ¬lower height s q.body := by unfold lower;rw [eq];omega
    rcases side with rfl|rfl <;> simp [before,pull,shiftBack,no]
  | slam => rcases matchEdge.1 with rfl|rfl <;> exact slam ..
  | hold | holdSlam =>
    have hold : k = .hold := by first | exact matchEdge | exact matchEdge.1
    subst k
    simp only [pull,resetBack,before];split <;> rfl

open TurnTravel (instantAt)

-- A disabled peak cannot hide a real instant edge in this layer.
private theorem enabled (peak : Scalar) (sdf : TurnTravel.Sdf w.handling.sdf)
    (pos : 0 ≤ root.gravity.units) (max : root.gravity.units ≤ peak.units)
    (eq : s.gravity = root.gravity) (matchEdge : edge.matches w s q k) :
    edge.enabled (instantAt w root peak) := by
  cases edge <;> first | rfl | exact TurnTravel.peak_instant peak sdf pos max eq matchEdge.2

-- Recover the old physical Closed condition from the computed arc
-- closure. Soft changes no graph key. A hard drop either does nothing
-- or terminates the first piece, so it is not an instantaneous live edge.
theorem closed (geometry : Geometry g w root) (height : Highest)
    (peak : Scalar) (sdf : TurnTravel.Sdf w.handling.sdf)
    (pos : 0 ≤ root.gravity.units) (max : root.gravity.units ≤ peak.units)
    (start : TurnTravel.Active w root.body) (seed : TurnMask.Table) :
    TurnMask.Closed w root height (solve g height (instantAt w root peak) seed).masks := by
  intro s k reach
  dsimp only
  intro changed live lane
  by_cases soft : k = .soft
  · subst k
    have same : (press w s .soft).target = s.target := by unfold press;split <;> rfl
    simp only [pull,same]
    exact (Sub.refl _).absorb lane
  have notDrop : k ≠ .drop := by
    intro drop;subst k
    simp only [press] at changed live
    split at changed
    · contradiction
    · rename_i on;rw [if_neg on] at live
      split at changed
      · contradiction
      · rename_i ok;rw [if_neg ok] at live;simp [State.done,lock] at live
  obtain ⟨vertex,arc,mem,src,tag⟩ := geometry s k reach soft notDrop changed live
  obtain ⟨date,path,exec⟩ := reach
  have current := TurnTravel.path w root path start
  rw [exec] at current
  have active := enabled peak sdf pos max (current.2 date) tag
  have covered := (complete g height _ seed).2.2 _ vertex arc mem active
  rw [src] at covered
  have result := covered.absorb lane
  rw [corresponds _ _ _ tag] at result
  exact result

-- Rust builds an optional second table when a held goal exists and
-- instant shifts are impossible. Selecting its seed before running the
-- pure solver is equivalent to reading the chosen table afterwards.
def selectLow (w : World) (s : State) (peak : Scalar) (graph : TurnTravel.Graph) (g : Network) :=
  let available := !instantAt w s peak && g.vertices.any (fun v => graph.goal v && v.held)
  available && s.held && TurnTravel.lowPhase s.body

-- No kept/Closed hypothesis: the finite incoming graph and the actual
-- three seed masks determine the tested word. The independent premises
-- concern only the snapshot, gravity bracket, geometry and target flags.
theorem last_wait (w : World) (initialGame p : Game) (pre keys tail : List Action) (rawResets : Nat)
    (z : Target) (graph : TurnTravel.Graph) (g : Network) (peak : Scalar)
    (regular : Dominance.Regular initialGame.1.body)
    (free : blocked w.board initialGame.1.body.pose = false)
    (count : initialGame.1.body.resets = cap 15 rawResets) (arrived : after w initialGame pre = p)
    (on : p.1.done = false) (aligned : p.1.now.val%5 = 0) (legal : legalCut p.1 0)
    (sdf : TurnTravel.Sdf w.handling.sdf) (nn : 0 ≤ initialGame.1.gravity.units)
    (start : initialGame.1.gravity.units ≤ p.1.gravity.units) (stop : p.1.gravity.units ≤ peak.units)
    (geometry : Geometry g w p.1) (bound : Bounds w p.1 graph.highest) (tags : graph.accepts w p.1 z)
    (same : (after w p keys).1.now = p.1.now)
    (run : Run w p z (keys ++ .wait 0 :: tail) (endTick p.1 0)) :
    let tight := selectLow w p.1 peak graph g
    let masks := TurnTravel.seeds tight graph w initialGame.1.gravity peak (initialGame.1.body.turns.val-rawResets)
    allows (solve g graph.highest (instantAt w p.1 peak) masks).masks p.1 := by
  let tight := selectLow w p.1 peak graph g
  have gate : tight → TurnTravel.LowGate w p.1 peak := by
    intro yes
    simp only [tight,selectLow,Bool.and_eq_true] at yes
    exact ⟨yes.1.2,yes.2,by simpa using yes.1.1.1⟩
  let masks := TurnTravel.seeds tight graph w initialGame.1.gravity peak (initialGame.1.body.turns.val-rawResets)
  have active : TurnTravel.Active w p.1.body := by
    have h := TurnTravel.path w initialGame.1
      (normalize (motion w) (repeatController w) initialGame pre) (TurnTravel.regular_active free regular)
    rw [normalize_exact] at h
    rw [← arrived];exact h.1
  have steps := closed geometry graph.highest peak sdf (Int.le_trans nn start) stop active masks
  have covers := complete g graph.highest (instantAt w p.1 peak) masks
  exact TurnTravel.last_wait w initialGame p pre keys tail rawResets z graph _ peak tight gate
    regular free count arrived on aligned legal sdf nn start stop steps bound tags
    (fun v => (covers.2.1 v).absorb) same run

end FirstLock.TurnQueue
