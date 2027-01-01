import Travel

namespace FirstLock.Timed
open Scalar Spatial

-- Splitting at every subframe consumes the safety steps fastest.
-- An unsplit flight arriving here can have more steps left.
def Aligned (base s : State) :=
  s.now = base.now ∧ s.gravity = base.gravity ∧ base.safe.val ≤ s.safe.val

instance (base s : State) : Decidable (Aligned base s) := by unfold Aligned;infer_instance

def advance (base : State) (d : Fin 10) : State :=
  {base with
    now := Fin.ofNat' (endTick base d) (by decide), gravity := Flight.nextGravity base d
    safe := cap 7 (base.safe.val-1)}

variable {w : World} {s base : State} {m : Mark} {xs : Rows Target} {ys : List Signature}

theorem Aligned.cut (h : Aligned base s) (d : Fin 10) :
    legalCut s d = legalCut base d ∧ endTick s d = endTick base d ∧ duration s d = duration base d := by
  simp only [legalCut,duration,endTick,h.1,and_self]

theorem Aligned.advanced (h : Aligned base s) (w : World) (d : Fin 10) (on : s.done = false)
    (ok : legalCut s d) : Aligned (advance base d) (gravity w s d) := by
  constructor
  · apply Fin.ext
    rw [gravity_clock w s d on ok,(h.cut d).2.1]
    have lt := of_decide_eq_true ((Bool.and_eq_true ..).mp ok).2
    rw [(h.cut d).2.1] at lt
    exact (Nat.mod_eq_of_lt lt).symm
  · simp only [gravity,on,ok,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,advance,
      Flight.nextGravity,(h.cut d).2.1]
    have safe := h.2.2
    split <;> simp only [fixed_clock,h.2.1,cap,true_and] <;> omega

-- The two soft-drop settings can cross a row at different charges.
-- Group each independently, then check that both physical paths of
-- every charge are covered by the combined list.
structure Run where
  lo : Nat
  hi : Nat
  path : Travel

def Travel.join : Travel → Travel → Option Travel
  | .stop,.stop => some .stop
  | .row a,.row b => (a.join b).map Travel.row
  | .part l u x y,.part a b i j => some (.part (min l a) (max u b) (min x i) (max y j))
  | _,_ => none

def Run.add (rs : List Run) (r : Run) : List Run :=
  match rs with
  | [] => [r]
  | a::tail =>
    match a.path.join r.path with
    | some t => ⟨min a.lo r.lo,max a.hi r.hi,t⟩::tail
    | none => r::rs

def Run.covers (r : Run) (n : Nat) (cost : Travel) :=
  decide (r.lo ≤ n ∧ n ≤ r.hi) && r.path.covers cost

structure Speeds where
  data : Array (Travel × Travel)
  size : data.size = 64
  runs : List Run

def Speeds.cost (f : Speeds) (t : Fin 64) := f.data[t.val]'(by rw [f.size];exact t.isLt)

def Speeds.check (f : Speeds) :=
  f.runs.isEmpty || (Space.values 64).all fun t =>
    let cost := f.cost t
    f.runs.any (fun r => r.covers t.val cost.1) &&
      f.runs.any (fun r => r.covers t.val cost.2)

def speeds (w : World) (base : State) (d : Fin 10) (grouped : Bool) : Speeds :=
  let dt := duration base d
  let pair := fun t : Fin 64 =>
    let cost := fun soft => measured (fallDistance w {base with soft, body := {base.body with turns := t}} dt false)
    (cost false, cost true)
  let idle := pair 0
  let entries := Array.ofFn fun t : Fin 64 => if t.val ≤ 30 then idle else pair t
  let cost := fun t : Fin 64 => entries[t.val]'(by rw [Array.size_ofFn];exact t.isLt)
  let ranges := fun (pick : Travel × Travel → Travel) => (Space.values 64).foldl (fun rs t =>
    Run.add rs ⟨t.val,t.val,pick (cost t)⟩) []
  let runs := if grouped then ranges Prod.fst ++ ranges Prod.snd else []
  ⟨entries,Array.size_ofFn _,runs⟩

-- Exact partitions index the physical table directly, without searching
-- a list of singleton groups or checking them against the same table.
def Speeds.exact (f : Speeds) : Nat → Nat → List Run
  | _, 0 => []
  | lo, n+1 =>
    let cost := f.cost (Fin.ofNat lo)
    ⟨lo,lo,cost.1⟩ :: ⟨lo,lo,cost.2⟩ :: f.exact (lo+1) n

private theorem exact_mem (f : Speeds) (t : Fin 64) (soft : Bool) (lo n : Nat)
    (l : lo ≤ t.val) (u : t.val < lo+n) :
    Run.mk t.val t.val (if soft then (f.cost t).2 else (f.cost t).1) ∈ f.exact lo n := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rw [Speeds.exact]
    by_cases eq : lo = t.val
    · have same : Fin.ofNat (n:=63) lo = t := by
        apply Fin.ext;rw [eq];exact Nat.mod_eq_of_lt t.isLt
      rw [same,eq]
      cases soft <;> simp
    · simp only [List.mem_cons]
      exact .inr (.inr (ih (lo+1) (by omega) (by omega)))

def charges (f : Speeds) (a : Band) :=
  if f.runs.isEmpty || decide (a.least = a.most) then f.exact a.least (a.most+1-a.least)
  else f.runs.filter fun r => decide (a.least ≤ r.hi ∧ r.lo ≤ a.most)

def landing (room : Nat) (m : Mark) (r : Run) : Exits :=
  arrive room r.path {m with band := m.band.focus r.lo r.hi}

def rest (m : Mark) : Exits := ⟨some m.q,[m]⟩

def eachExit (room : Nat) (f : Speeds) (m : Mark) (test : Exits → Bool) :=
  if room = 0 then test (rest m) else
  (charges f m.band).all fun r => test (landing room m r)

private theorem on_floor (h : m.Fits s.body s.held) (un : s.locked = false)
    (onFloor : grounded w.board m.q.pose) (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar) :
    (rest m).has (descend w dt forced n d s) := by
  have same : (rest m).has s := by
    rw [Exits.has,if_neg (by simp [un])];exact ⟨m,by simp [rest],h⟩
  cases n with
  | zero => exact same
  | succ n =>
    rw [descend];split
    · exact same
    · rename_i pos
      have widen (v : State) (hh : (hit m).has v) : (rest m).has v := by
        unfold Exits.has at hh ⊢
        split at hh <;> rename_i locked
        · rw [if_pos locked];exact hh
        · rw [if_neg locked]
          obtain ⟨x,hx,fit⟩ := hh
          refine ⟨x,?_,fit⟩
          simp only [hit] at hx;split at hx <;> first | exact hx | cases hx
      have hh := struck h un onFloor dt forced n d pos
      rw [descend,if_neg pos] at hh
      exact widen _ hh

private theorem same_exit (e : Exits) (g : Scalar) (s : State) :
    e.has {s with gravity := g} = e.has s := rfl

private theorem counted (h : m.Fits s.body s.held) (clock : Aligned base s) (d : Fin 10)
    (grouped : Bool) (ok : (speeds w base d grouped).check) :
    ∃ r ∈ charges (speeds w base d grouped) m.band,
      (r.lo ≤ s.body.turns.val ∧ s.body.turns.val ≤ r.hi) ∧
      r.path.covers (travel 41 (fallDistance w s (duration s d) false)) := by
  let f := speeds w base d grouped
  let t := s.body.turns
  let cost := f.cost t
  have route : (if s.soft then cost.2 else cost.1) =
      travel 41 (fallDistance w s (duration s d) false) := by
    by_cases low : s.body.turns.val ≤ 30
    · have idle : s.body.turns.val-30 = 0 := by omega
      simp only [cost,f,t,Speeds.cost,speeds,Array.getElem_ofFn,low,if_true,measured_eq,
        fallDistance,(clock.cut d).2.2,clock.2.1,idle]
      cases s.soft <;> rfl
    · simp only [cost,f,t,Speeds.cost,speeds,Array.getElem_ofFn,low,if_false,measured_eq,
        fallDistance,(clock.cut d).2.2,clock.2.1]
      cases s.soft <;> rfl
  have ⟨_,lo,hi,_⟩ := h.2.1
  unfold charges;split
  · refine ⟨_,exact_mem f t s.soft _ _ lo (by dsimp only [t];omega),
      ⟨Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    change (if s.soft then cost.2 else cost.1).covers _ = true
    rw [route];exact travel_self ..
  · rename_i groupedRun
    have full := ((Bool.or_eq_true ..).mp ok).resolve_left
      (fun empty => groupedRun ((Bool.or_eq_true ..).mpr (.inl empty)))
    have checked := (Bool.and_eq_true ..).mp (List.all_eq_true.mp full t (Space.mem_values _))
    have found : f.runs.any (fun r => r.covers t.val (if s.soft then cost.2 else cost.1)) := by
      cases s.soft
      · exact checked.1
      · exact checked.2
    obtain ⟨r,hr,cov⟩ := List.any_eq_true.mp found
    simp only [Run.covers,Bool.and_eq_true,decide_eq_true_eq] at cov
    have range : r.lo ≤ s.body.turns.val ∧ s.body.turns.val ≤ r.hi := cov.1
    refine ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (by omega)⟩,range,?_⟩
    rw [← route];exact cov.2

theorem delivered (closed : Closed w xs ys) (clear : Clear w xs) (h : m.Fits s.body s.held)
    (mem : xs.has m.q) (clock : Aligned base s) (d : Fin 10) (on : s.done = false)
    (legal : legalCut s d) (test : Exits → Bool) (grouped : Bool) (ok : (speeds w base d grouped).check)
    (pass : eachExit (clearance w 41 m.q.pose) (speeds w base d grouped) m test) :
    ∃ e, test e ∧ e.has (gravity w s d) := by
  have un : s.locked = false := by cases hs : s.locked <;> simp [State.done,hs] at on ⊢
  let next := {s with now := Fin.ofNat' (endTick s d) (by decide), safe := cap 7 (s.safe.val-1)}
  have fit : m.Fits next.body next.held := h
  have live : next.locked = false := un
  have floor : clearance w 41 m.q.pose = 0 ↔ grounded w.board m.q.pose := by
    rw [clearance];cases grounded w.board m.q.pose <;> simp
  simp only [eachExit,floor] at pass
  split at pass
  · rename_i g
    refine ⟨rest m,pass,?_⟩
    simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split
    · rw [same_exit];exact on_floor fit live g _ _ _ _
    · exact on_floor fit live g _ _ _ _
  · rename_i g
    obtain ⟨r,hr,range,cover⟩ := counted h clock d grouped ok
    let e := landing (clearance w 41 m.q.pose) m r
    have checked : test e := List.all_eq_true.mp pass r hr
    have air : grounded w.board s.body.pose = false := by rw [h.1] at g;simpa using g
    have focused : Mark.Fits {m with band:=m.band.focus r.lo r.hi} next.body next.held :=
      ⟨h.1,Band.focused h.2 range⟩
    let dt := duration s d
    let dist := fallDistance w s dt false
    have arrival : e.has (descend w dt false 41 dist next) :=
      transfer closed clear _ _ _ _ focused mem live _ cover
    refine ⟨e,checked,?_⟩
    simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,air,Bool.and_false]
    split <;> exact arrival

end FirstLock.Timed
