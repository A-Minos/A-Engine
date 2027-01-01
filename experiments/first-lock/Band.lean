import Micro
import Pressure

/- The lower and upper endpoints of a band may come from different
   approaches. Keep the record low exact: it determines which contacts
   clear the counters. The local charge in a restored snapshot may exceed
   both other counters. Its initial excess disappears on a new low. -/
namespace FirstLock.Timed
open Scalar Micro Spatial

structure Band where
  low : Coord
  lo : Int
  hi : Int
  least : Nat
  most : Nat
  resets : Nat
  excess : Nat
  -- A lower bound on lifetime turns survives every new record low.
  total : Nat
  fresh : Bool
  wide : Bool
  deriving DecidableEq, Repr

def Band.Counts (a : Band) (b : Body) :=
  b.low = a.low ∧ a.least ≤ b.turns.val ∧ b.turns.val ≤ a.most ∧ a.resets ≤ b.resets.val ∧
  min 15 (b.turns.val-a.excess) ≤ b.resets.val ∧
  max a.total (min 31 (b.turns.val-a.excess)) ≤ b.total.val ∧
  (a.fresh = true → b.total.val = min 31 b.turns.val)

def Band.Fits (a : Band) (b : Body) :=
  a.Counts b ∧ ∃ i, a.lo ≤ i ∧ i ≤ a.hi ∧ Phase b i a.wide

def Band.includes (a v : Band) := decide (a.low = v.low ∧ a.lo ≤ v.lo ∧ v.hi ≤ a.hi ∧
  a.least ≤ v.least ∧ v.most ≤ a.most ∧ a.resets ≤ v.resets ∧ v.excess ≤ a.excess ∧
  a.total ≤ v.total ∧ (a.fresh → v.fresh) ∧ (v.wide → a.wide))

variable {a v : Band} {w : World} {b c : Body} {i : Int}

theorem Band.widen (h : v.Fits b) (le : a.includes v) : a.Fits b := by
  obtain ⟨hc,j,lo,hi,hj⟩ := h
  obtain ⟨low,l,u,t,n,r,old,total,f,width⟩ := of_decide_eq_true le
  obtain ⟨y,x,z,m,rs,all,eq⟩ := hc
  exact ⟨⟨y.trans low.symm,by omega,by omega,by omega,by omega,by omega,eq ∘ f⟩,j,by omega,by omega,
    hj.lo,hj.hi,hj.inside,hj.exact.widen width⟩

def Band.focus (a : Band) (lo hi : Nat) : Band :=
  let n := max a.least lo
  {a with
    least := n, most := min a.most hi, resets := max a.resets (min 15 (n-a.excess))
    total := max a.total (min 31 (n-a.excess))}

theorem Band.focused (h : a.Fits b) {lo hi : Nat} (bounds : lo ≤ b.turns.val ∧ b.turns.val ≤ hi) :
    (a.focus lo hi).Fits b := by
  refine ⟨?_,h.2⟩
  have c := h.1
  simp only [Counts,focus] at c ⊢
  exact ⟨c.1,by omega,by omega,by omega,c.2.2.2.2.1,by omega,c.2.2.2.2.2.2⟩

def Band.moved (a : Band) : Band := {a with resets := min 15 (a.resets+1)}

def Band.turned (a : Band) (test : Nat) : Band :=
  let limits := if test ≤ 1 || a.least-a.excess > 30 || a.total > 30 then (a.lo, a.hi)
    else if a.fresh && a.most ≤ 30 then (100000, 100000)
    else (min a.lo 100000, max a.hi 100000)
  {a.moved with
    least := min 63 (a.least+1), most := min 63 (a.most+1)
    total := min 31 (a.total+1), lo := limits.1, hi := limits.2}

def Band.fell (a : Band) (y : Coord) : Band :=
  if y.val < a.low.val then ⟨y, a.lo, a.hi, 0, 0, 0, 0, a.total, false, false⟩
  else {a with wide:=false}

theorem Band.delayed (h : a.Fits b) : a.Fits b.resetDelay := by
  unfold Body.resetDelay;split
  · obtain ⟨cnt,j,lo,hi,phase⟩ := h
    exact ⟨cnt,j,lo,hi,phase.lo,phase.hi,phase.inside,phase.exact⟩
  · exact h

theorem Band.side (h : a.Fits b) (dx : Int) :
    a.moved.Fits {b.moved with pose:=b.pose.move dx 0,spin:=.plain} := by
  obtain ⟨c,j,lo,hi,phase⟩ := h
  refine ⟨?_,j,lo,hi,phase.lo,phase.hi,?_,?_⟩
  · simp only [Counts,moved,Body.moved,cap] at c ⊢
    exact ⟨c.1,c.2.1,c.2.2.1,by omega,by omega,c.2.2.2.2.2⟩
  · unfold Interior;dsimp only [Body.moved]; rw [row_side];exact phase.inside
  · dsimp only [Body.moved]; rw [row_side];exact phase.exact

theorem Band.twist (h : a.Fits b) (r : Rotation) (p : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (p,n)) : (a.turned n).Fits (b.turn w p n) := by
  obtain ⟨c,j,lo,hi,phase⟩ := h
  have hp := phase.turn w r p n ok
  let t : Int := if n > 1 && b.total.val ≤ 30 then 100000 else j
  obtain ⟨low,x,z,m,rs,all,eq⟩ := c
  have counter : (a.turned n).Counts (b.turn w p n) := by
    simp only [Counts,turned,moved,Body.turn,Body.moved,Body.resetDelay,cap]
    split <;> simp only <;>
      exact ⟨low,by omega,by omega,by omega,by omega,by omega,fun fresh => by have := eq fresh; omega⟩
  have bound : (a.turned n).lo ≤ t ∧ t ≤ (a.turned n).hi := by
    simp only [turned,moved,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    split
    · dsimp only [t]; split <;> rename_i tap
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at tap; omega
      · exact ⟨lo,hi⟩
    · split
      · rename_i free
        have := eq free.1
        have full : n > 1 ∧ b.total.val ≤ 30 := by omega
        simp [t,full.1,full.2]
      · dsimp only [t];split <;> omega
  exact ⟨counter,t,bound.1,bound.2,hp⟩

private theorem after_fall (h : a.Counts b) (hc : Interior c) (d : Scalar)
    (e : fallStep w b d = some c) : (a.fell c.pose.y).Counts c := by
  unfold fallStep at e
  cases r : fallMotion w b.pose b.y d with
  | none => rw [r] at e;cases e
  | some pair =>
    rw [r] at e
    obtain ⟨p,y⟩ := pair
    have eq : b.recordFall p y = c := Option.some.inj e
    subst c
    have lower : signed p.y < signed b.low ↔ p.y.val < b.low.val := by
      change (p.y.val:Int)-128 < (b.low.val:Int)-128 ↔ _
      omega
    unfold Body.recordFall at hc ⊢
    split at hc <;> rename_i low
    · rw [if_pos low]
      have yes := lower.mp ((Pressure.new_low p y b hc).mp low)
      have total := h.2.2.2.2.2.1
      simp only [Band.fell,← h.1,yes,if_true,Band.Counts]; simp; omega
    · rw [if_neg low]
      have no := mt ((Pressure.new_low p y b hc).trans lower).mpr low
      simp only [Band.fell,← h.1,no,if_false];exact ⟨rfl,h.2⟩

-- The direct projection removes a whole-row step without changing the
-- phase interval. A shift slam and a gravity crossing use the same rule.
theorem Band.full (h : a.Fits b) (floor : -3 ≤ signed b.pose.y) (e : fallStep w b 1 = some c) :
    c.pose = b.pose.move 0 (-1) ∧ (a.fell c.pose.y).Fits c ∧ c.spin = b.spin := by
  obtain ⟨cnt,j,l,u,hj⟩ := h
  obtain ⟨k,x,y,pos,phase,sp⟩ := hj.fall (a:=1000000) (z:=1000000) w floor
    (by decide) (by decide) (by cases a.wide <;> decide) e
  rw [show k=1000000 by omega] at pos phase
  have same : Micro.next j 1000000 = j := by have := hj.lo;unfold Micro.next;split <;> omega
  rw [same] at phase
  rw [if_neg (by have := hj.lo; omega)] at pos
  refine ⟨pos,⟨after_fall cnt phase.inside 1 e,j,?_,?_,?_⟩,sp⟩ <;>
    unfold fell <;> split <;> first | exact phase | assumption

structure Mark where
  q : Target
  band : Band
  deriving DecidableEq, Repr

def Mark.Fits (m : Mark) (b : Body) (held : Bool) :=
  m.q = ⟨b.pose,b.spin,held⟩ ∧ m.band.Fits b

def Mark.below (m : Mark) : Mark :=
  let p := m.q.pose.move 0 (-1)
  ⟨⟨p,.plain,m.q.held⟩,m.band.fell p.y⟩

private def down (m : Mark) : Mark :=
  let y := m.q.pose.y - 1
  ⟨⟨{m.q.pose with y},.plain,m.q.held⟩,m.band.fell y⟩

@[csimp] theorem Mark.below_eq : Mark.below = down := by
  funext m
  have prev (x : Coord) : coord (signed x + -1) = x-1 := by
    apply Fin.ext
    simp only [coord,show signed x = (x.val:Int)-128 from rfl,Fin.ofNat,Fin.sub_def,
      show (1:Coord).val = 1 from rfl]
    have := Int.toNat_of_nonneg (show 0 ≤ ((x.val:Int)-128 + -1 + 128)%256 by omega)
    omega
  simp only [below,Pose.move,Pose.make,Int.add_zero,restore_coord,prev,down]

private theorem fell_twice (a : Band) (y z x : Coord) (h : x.val = min y.val z.val) :
    (a.fell y).fell z = a.fell x := by
  by_cases le : y.val ≤ z.val
  · rw [show x = y from Fin.ext (by omega)]
    simp only [Band.fell]
    split <;> simp only <;> rw [if_neg (by omega)]
  · rw [show x = z from Fin.ext (by omega)]
    simp only [Band.fell]
    split <;> simp only
    rw [if_pos (by omega),if_pos (by omega)]

-- A nonempty fall clears spin and width once. Subtraction in Coord wraps
-- at -128; the minimum over the rows crossed saturates there instead.
def Mark.jump (m : Mark) : Nat → Mark
  | 0 => m
  | k+1 =>
    let first := m.q.pose.y - 1
    let low : Coord := ⟨first.val-k,by omega⟩
    let y := first - Fin.ofNat k
    ⟨⟨{m.q.pose with y},.plain,m.q.held⟩,m.band.fell low⟩

theorem Mark.jump_succ (m : Mark) (n : Nat) : m.jump (n+1) = (m.jump n).below := by
  cases n with
  | zero =>
    have eq (y : Coord) : y - Fin.ofNat 0 = y := by
      apply Fin.ext
      simp only [Fin.sub_def,Fin.ofNat]
      omega
    simp only [jump,below_eq,down,eq,Nat.sub_zero]
  | succ k =>
    have eq (y : Coord) : y - Fin.ofNat (k+1) = y - Fin.ofNat k - 1 := by
      apply Fin.ext
      simp only [Fin.sub_def,Fin.ofNat,show (1:Coord).val = 1 from rfl]
      omega
    simp only [jump,below_eq,down,← eq]
    congr 1
    apply Eq.symm
    apply fell_twice
    simp only [Fin.sub_def,Fin.ofNat,show (1:Coord).val = 1 from rfl]
    omega

-- The final partial step intersects at most two rows. Rounding to an
-- integer puts the raw height one millionth into the new row.
def Mark.split (m : Mark) (l u : Int) : List Mark :=
  let lo := m.band.lo+l
  let hi := m.band.hi+u
  let stay := if lo < 1000000 then
      [⟨m.q,{m.band.fell m.q.pose.y with lo, hi := min 999999 hi}⟩] else []
  if hi < 1000000 then stay else
    let a := m.below
    ⟨a.q,{a.band with lo := max 1 (lo-1000000), hi := max 1 (hi-1000000)}⟩ :: stay

def erased (b c : Body) := if c.pose.y == b.pose.y then c else {c with spin:=.plain}

variable {m : Mark} {held : Bool}

theorem Mark.cross (h : m.Fits b held) (floor : -3 ≤ signed b.pose.y) (e : fallStep w b 1 = some c) :
    m.below.Fits (erased b c) held := by
  obtain ⟨pos,fit,_⟩ := Band.full h.2 floor e
  have diff := (row_below _ floor).2
  rw [← pos] at diff
  simp only [erased,(beq_eq_false_iff_ne ..).mpr diff,Bool.false_eq_true,if_false,
    Fits,below,h.1,← pos]
  obtain ⟨cnt,j,l,u,phase⟩ := fit
  exact ⟨trivial,cnt,j,l,u,phase.lo,phase.hi,phase.inside,phase.exact⟩

theorem Mark.partial_step (h : m.Fits b held) (floor : -3 ≤ signed b.pose.y)
    (d : Scalar) (l u : Int) (dist : Step d l u 1000000 m.band.wide) (pos : 0 < d) (small : d ≤ 1)
    (e : fallStep w b d = some c) :
    ∃ v ∈ m.split l u, Mark.Fits v (erased b c) held := by
  obtain ⟨target,cnt,j,hj,ju,phase⟩ := h
  obtain ⟨k,kl,ku,whereTo,hc,sp⟩ := phase.fall w floor pos small dist e
  have next := after_fall cnt hc.inside d e
  have move : (erased b c).pose = c.pose ∧ (erased b c).y = c.y ∧
      (m.band.fell c.pose.y).Counts (erased b c) := by
    unfold erased;split <;> exact ⟨rfl,rfl,next⟩
  have stable (y : Coord) : Phase (erased b c) (Micro.next j k) (m.band.fell y).wide := by
    have width : (m.band.fell y).wide = false := by unfold Band.fell;split <;> rfl
    rw [width]
    exact ⟨hc.lo,hc.hi,by unfold Interior;rw [move.1,move.2.1];exact hc.inside,
      by rw [move.1,move.2.1];exact hc.exact⟩
  by_cases same : j+k < 1000000
  · rw [if_pos same] at whereTo
    let v : Mark := ⟨m.q,{m.band.fell m.q.pose.y with lo:=m.band.lo+l,hi:=min 999999 (m.band.hi+u)}⟩
    refine ⟨v,?_,?_,?_,Micro.next j k,?_,?_,stable v.q.pose.y⟩
    · simp only [split,show m.band.lo+l < 1000000 by omega,if_true]
      split <;> simp [v]
    · simp only [v,erased,target,whereTo,sp,beq_self_eq_true,if_true]
    · have eq : c.pose.y = m.q.pose.y := by rw [target,whereTo]
      have h := move.2.2
      rw [eq] at h;exact h
    · simp only [v,Micro.next,same,if_true]; omega
    · simp only [v,Micro.next,same,if_true]; omega
  · rw [if_neg same] at whereTo
    let v : Mark := ⟨m.below.q,{m.below.band with
      lo := max 1 (m.band.lo+l-1000000),hi := max 1 (m.band.hi+u-1000000)}⟩
    refine ⟨v,?_,?_,?_,Micro.next j k,?_,?_,stable v.q.pose.y⟩
    · simp only [split,show ¬m.band.hi+u < 1000000 by omega,if_false]
      exact List.mem_cons.mpr (Or.inl rfl)
    · have ne : c.pose.y ≠ b.pose.y := by rw [whereTo]; exact (row_below _ floor).2
      simp only [v,below,erased,target,(beq_eq_false_iff_ne ..).mpr ne,Bool.false_eq_true,if_false]
      rw [whereTo]
    · have eq : c.pose = m.q.pose.move 0 (-1) := by rw [target];exact whereTo
      have h := move.2.2
      rw [eq] at h;exact h
    · simp only [v,Micro.next,same,if_false]; omega
    · simp only [v,Micro.next,same,if_false]; omega

def plunge (w : World) : Nat → Mark → Mark
  | 0, m => m
  | n+1, m => if grounded w.board m.q.pose then m else plunge w n m.below

variable {xs : Rows Target} {ys : List Signature}

theorem plunged (ok : Closed w xs ys) (n : Nat) (h : m.Fits b held)
    (mem : xs.has m.q) (plain : m.q.spin = .plain) :
    (plunge w n m).Fits (slam w n b) held := by
  induction n generalizing m b with
  | zero => exact h
  | succ n ih =>
    have hi := h.2.2
    obtain ⟨_,_,_,phase⟩ := hi
    rw [plunge,slam]
    cases hg : grounded w.board m.q.pose with
    | true =>
      rw [if_pos rfl]
      rw [h.1] at hg
      rw [grounded_stop _ _ phase.inside hg]; exact h
    | false =>
      have floor : -3 ≤ signed b.pose.y := by have := (ok _ mem).1; rwa [h.1] at this
      have member : xs.has m.below.q := by
        have := (ok _ mem).2.1 .soft
        simp only [edge,hg,Bool.false_eq_true,if_false] at this
        exact this
      rw [if_neg (by simp [hg])]
      rw [h.1] at hg plain
      obtain ⟨c,e,_,_⟩ := Pressure.full w b phase.inside floor hg
      have next := Mark.cross h floor e
      have eq : erased b c = c := by
        have sp : c.spin = .plain := (Band.full h.2 floor e).2.2.trans plain
        unfold erased;split
        · rfl
        · rw [← sp]
      rw [eq] at next
      rw [e]
      exact ih next member rfl

end FirstLock.Timed
