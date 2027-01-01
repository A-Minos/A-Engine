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

-- A run combines consecutive charges with matching whole probes. Neither
-- the grouping nor the monotonicity of floating-point speeds is trusted:
-- check both paths of all 64 charges before using the runs.
structure Run where
  lo : Nat
  hi : Nat
  normal : Travel
  soft : Travel

def Travel.join : Travel → Travel → Option Travel
  | .stop,.stop => some .stop
  | .row a,.row b => (a.join b).map Travel.row
  | .part l u x y,.part a b i j => some (.part (min l a) (max u b) (min x i) (max y j))
  | _,_ => none

def Run.add (rs : List Run) (r : Run) : List Run :=
  match rs with
  | [] => [r]
  | a::tail =>
    match a.normal.join r.normal,a.soft.join r.soft with
    | some n,some s => ⟨min a.lo r.lo,max a.hi r.hi,n,s⟩::tail
    | _,_ => r::rs

def Run.covers (r : Run) (n : Nat) (cost : Travel × Travel) :=
  decide (r.lo ≤ n ∧ n ≤ r.hi) && r.normal.covers cost.1 && r.soft.covers cost.2

structure Speeds where
  data : Array (Travel × Travel)
  size : data.size = 64
  runs : List Run

def Speeds.cost (f : Speeds) (t : Fin 64) := f.data[t.val]'(by rw [f.size];exact t.isLt)

def Speeds.check (f : Speeds) :=
  (Space.values 64).all fun t => f.runs.any fun r => r.covers t.val (f.cost t)

def speeds (w : World) (base : State) (d : Fin 10) (grouped : Bool) : Speeds :=
  let dt := duration base d
  let pair := fun t : Fin 64 =>
    let cost := fun soft => measured (fallDistance w {base with soft, body := {base.body with turns := t}} dt false)
    (cost false, cost true)
  let idle := pair 0
  let entries := Array.ofFn fun t : Fin 64 => if t.val ≤ 30 then idle else pair t
  let single := (Space.values 64).map fun t =>
    let cost := entries[t.val]'(by rw [Array.size_ofFn];exact t.isLt)
    Run.mk t.val t.val cost.1 cost.2
  ⟨entries,Array.size_ofFn _,if grouped then single.foldl Run.add [] else single⟩

def charges (f : Speeds) (a : Band) :=
  if a.least = a.most then
    let cost := f.cost (Fin.ofNat a.least)
    [Run.mk a.least a.most cost.1 cost.2]
  else f.runs.filter fun r => decide (a.least ≤ r.hi ∧ r.lo ≤ a.most)

def landing (room : Nat) (m : Mark) (r : Run) (soft : Bool) : Exits :=
  arrive room (if soft then r.soft else r.normal) {m with band := m.band.focus r.lo r.hi}

def rest (m : Mark) : Exits := ⟨some m.q,[m]⟩

def eachExit (room : Nat) (f : Speeds) (m : Mark) (test : Exits → Bool) :=
  if room = 0 then test (rest m) else
  (charges f m.band).all fun r => test (landing room m r false) && test (landing room m r true)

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
      (if s.soft then r.soft else r.normal).covers (travel 41 (fallDistance w s (duration s d) false)) := by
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
  · have eq : Fin.ofNat (n:=63) m.band.least = t := by
      apply Fin.ext
      rw [show m.band.least = s.body.turns.val by omega];exact Nat.mod_eq_of_lt s.body.turns.isLt
    rw [eq]
    refine ⟨⟨m.band.least,m.band.most,cost.1,cost.2⟩,List.mem_cons_self ..,⟨lo,hi⟩,?_⟩
    dsimp only
    rw [route];exact travel_self ..
  · obtain ⟨r,hr,cov⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok t (Space.mem_values _))
    simp only [Run.covers,Bool.and_eq_true,decide_eq_true_eq] at cov
    have range : r.lo ≤ s.body.turns.val ∧ s.body.turns.val ≤ r.hi := cov.1.1
    refine ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (by omega)⟩,range,?_⟩
    rw [← route]
    cases s.soft
    · exact cov.1.2
    · exact cov.2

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
    have both := (Bool.and_eq_true ..).mp (List.all_eq_true.mp pass r hr)
    let e := landing (clearance w 41 m.q.pose) m r s.soft
    have checked : test e := by
      dsimp only [e]
      cases s.soft
      · exact both.1
      · exact both.2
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
