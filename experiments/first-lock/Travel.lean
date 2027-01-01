import Band
import Flight

/- A speed depends on the two timestamps, gravity, soft drop and the
   charge at departure. Compile it once per cut and reuse it for every
   pose. A fractional probe and an excess blocked probe are distinct. -/
namespace FirstLock.Timed
open Scalar Spatial Micro

inductive Travel where
  | stop
  | part (lo hi wideLo wideHi : Int)
  | row (tail : Travel)
  deriving BEq, Repr

def lower (d : Scalar) (wide : Bool) := (10000000000*d.units + margin wide*scale) / (10000*(scale:Int))
def upper (d : Scalar) (wide : Bool) := -((margin wide*scale - 10000000000*d.units) / (10000*(scale:Int)))

theorem limits (d : Scalar) (l : 0 < d) (u : d < 1) (wide : Bool) :
    Step d (if wide then lower d true else lower d false) (if wide then upper d true else upper d false)
      1000000 wide := by
  change (0:Scalar).units < d.units at l
  change d.units < (1:Scalar).units at u
  rw [unit_one] at u
  rw [unit_zero] at l
  cases wide <;> simp [Step,lower,upper,margin,scale] at u ⊢ <;> omega

def travel : Nat → Scalar → Travel
  | 0, _ => .stop
  | n+1, d => if d ≤ 0 then .stop else if d < 1 then
      .part (lower d false) (upper d false) (lower d true) (upper d true)
    else .row (travel n (d-1))

-- A sufficiently deep drop consumes all remaining probes. In particular,
-- the 400G option usually has no observable final fractional step.
private def full : Nat → Travel
  | 0 => .stop
  | n+1 => .row (full n)

private theorem saturated (n : Nat) (d : Scalar) (small : n ≤ 41)
    (high : (n:Int)*scale ≤ d.units) : travel n d = full n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have lo : ¬d ≤ 0 := by
      change ¬d.units ≤ (0:Scalar).units
      rw [unit_zero];simp only [scale,Nat.reducePow] at high;omega
    have row : ¬d < 1 := by
      change ¬d.units < (1:Scalar).units
      rw [unit_one];simp only [scale,Nat.reducePow] at high ⊢;omega
    rw [travel,if_neg lo,if_neg row,full,ih (d-1) (by omega)]
    change (n:Int)*scale ≤ (round (d.units-(1:Scalar).units) 1).units
    rw [unit_one]
    have lower := round_lower (d.units-(scale:Int)) 1 (n*1048576) (by decide) (by omega)
    simp only [scale,quantum,Nat.reducePow] at high lower ⊢;omega

def measured (d : Scalar) :=
  if 41*(scale:Int) ≤ d.units then full 41 else travel 41 d

theorem measured_eq (d : Scalar) : measured d = travel 41 d := by
  unfold measured;split
  · next h => exact (saturated 41 d (by decide) h).symm
  · rfl

structure Exits where
  lock : Option Target
  live : List Mark

def Exits.has (es : Exits) (s : State) :=
  if s.locked then es.lock = some s.target else ∃ m ∈ es.live, Mark.Fits m s.body s.held

def stay (m : Mark) : Exits := ⟨none,[m]⟩
def hit (m : Mark) : Exits := ⟨some m.q, if m.band.resets < 15 then [m] else []⟩

-- Collision distance is shared by both soft states and all 64 charges.
def clearance (w : World) : Nat → Pose → Nat
  | 0, _ => 0
  | n+1, p => if grounded w.board p then 0 else clearance w n (p.move 0 (-1))+1

def arrive : Nat → Travel → Mark → Exits
  | _, .stop, m => stay m
  | 0, .part .., m | 0, .row .., m => hit m
  | _+1, .part lo hi wideLo wideHi, m =>
    ⟨none,m.split (if m.band.wide then wideLo else lo) (if m.band.wide then wideHi else hi)⟩
  | k+1, .row t, m => arrive k t m.below

-- Count only whole rows that fit. An extra probe at zero clearance
-- still hits; an exact stop on that same row stays live.
private def project (m : Mark) : Nat → Travel → Nat → Exits
  | k+1, .row t, n => project m k t (n+1)
  | k, t, n => arrive k t (m.jump n)

private def projected (room : Nat) (t : Travel) (m : Mark) := project m room t 0

@[csimp] theorem arrive_eq : arrive = projected := by
  funext room t m
  suffices ∀ n, arrive room t (m.jump n) = project m room t n from this 0
  induction room generalizing t with
  | zero => intro n; cases t <;> rfl
  | succ k ih =>
    intro n
    cases t with
    | stop | part => rfl
    | row t => rw [arrive,project,← Mark.jump_succ,ih]

-- Several charges may share a flight if every whole probe agrees.
-- Only the last fractional probe may widen, never a stop or collision.
def Travel.covers : Travel → Travel → Bool
  | .stop,.stop => true
  | .row p,.row q => p.covers q
  | .part l u x y,.part a b i j => decide (0 ≤ l ∧ l ≤ a ∧ b ≤ u ∧ u ≤ 1000000 ∧
      0 ≤ x ∧ x ≤ i ∧ j ≤ y ∧ y ≤ 1000000)
  | _,_ => false

theorem travel_self (n : Nat) (d : Scalar) : (travel n d).covers (travel n d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [travel]
    split
    · rfl
    · rename_i pos
      split
      · rename_i short
        have a := limits d (Int.lt_of_not_ge pos) short false
        have b := limits d (Int.lt_of_not_ge pos) short true
        simp only [Step,Bool.false_eq_true,if_false,if_true] at a b
        rw [Travel.covers,decide_eq_true_eq]
        exact ⟨a.1,Int.le_refl _,Int.le_refl _,a.2.1,b.1,Int.le_refl _,Int.le_refl _,b.2.1⟩
      · exact ih (d-1)

def Clear (w : World) (xs : Rows Target) := ∀ q, xs.has q → blocked w.board q.pose = false

variable {m : Mark} {w : World} {s : State} {xs : Rows Target} {ys : List Signature}

private theorem stationary (h : m.Fits s.body s.held) (un : s.locked = false) :
    (stay m).has s := by
  rw [Exits.has,if_neg (by simp [un])];exact ⟨m,by simp [stay],h⟩

theorem struck (h : m.Fits s.body s.held) (un : s.locked = false)
    (onFloor : grounded w.board m.q.pose) (dt : Scalar) (forced : Bool)
    (n : Nat) (d : Scalar) (pos : ¬d ≤ 0) :
    (hit m).has (descend w dt forced (n+1) d s) := by
  obtain ⟨_,_,_,phase⟩ := h.2.2
  have support : grounded w.board s.body.pose := by rw [h.1] at onFloor;exact onFloor
  have stop := grounded_stop w s.body phase.inside support
  let b := {s.body with locking := s.body.locking + dt}
  have still : slam w 41 b = b := by
    have interior : Interior b := phase.inside
    rw [slam,grounded_stop _ _ interior support 1]
  rw [descend,if_neg pos]
  dsimp only
  rw [stop]
  dsimp only
  split
  · simp only [Exits.has,lock,if_true,State.target,hit,h.1]
    change some _ = some (Target.mk (slam w 41 b).pose (slam w 41 b).spin _)
    rw [still]
  · rename_i keep
    have small : m.band.resets < 15 := by
      simp only [Bool.or_eq_true,decide_eq_true_eq] at keep
      have lower := h.2.1.2.2.2.1;omega
    simp only [Exits.has,un,Bool.false_eq_true,if_false,hit,small,if_true]
    refine ⟨m,by simp,h.1,h.2.1,?_⟩
    obtain ⟨i,l,u,ok⟩ := h.2.2
    exact ⟨i,l,u,ok.lo,ok.hi,ok.inside,ok.exact⟩

private theorem end_of_part (w : World) (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar)
    (s : State) : descend w dt forced n (d-d) s = s := by
  have zero : d-d ≤ 0 := by
    change (round (d.units-d.units) 1).units ≤ (0:Scalar).units
    rw [Int.sub_self];decide
  cases n
  · rfl
  · rw [descend,if_pos zero]

theorem transfer (closed : Closed w xs ys) (clear : Clear w xs) (dt : Scalar) (forced : Bool)
    (n : Nat) (d : Scalar) (h : m.Fits s.body s.held) (mem : xs.has m.q) (un : s.locked = false)
    (path : Travel) (ok : path.covers (travel n d)) :
    (arrive (clearance w n m.q.pose) path m).has (descend w dt forced n d s) := by
  induction n generalizing s m d path with
  | zero =>
    cases path <;> first | exact stationary h un | cases ok
  | succ n ih =>
    rw [travel] at ok
    by_cases non : d ≤ 0
    · rw [if_pos non] at ok
      rw [descend,if_pos non]
      cases path <;> simp only [Travel.covers] at ok <;> first | contradiction | rw [arrive];exact stationary h un
    rw [if_neg non] at ok
    cases ground : grounded w.board m.q.pose with
    | true =>
      rw [clearance,if_pos ground]
      cases path
      · split at ok <;> cases ok
      · exact struck h un ground dt forced n d non
      · exact struck h un ground dt forced n d non
    | false =>
      have height : -3 ≤ signed s.body.pose.y := by have := (closed _ mem).1; rwa [h.1] at this
      have inside := h.2.2
      obtain ⟨_,_,_,phase⟩ := inside
      have air : grounded w.board s.body.pose = false := by rw [h.1] at ground;exact ground
      by_cases short : d < 1
      · have free : blocked w.board s.body.pose = false := by have := clear _ mem;rwa [h.1] at this
        have pos : 0 < d := Int.lt_of_not_ge non
        have bound : d ≤ 1 := Int.le_of_lt short
        obtain ⟨b,e,_⟩ := interior_clear w s.body phase.inside free air d pos bound
        rw [if_pos short] at ok
        cases path with
        | stop | row => cases ok
        | part l u x y =>
          have step : Step d (if m.band.wide then x else l) (if m.band.wide then y else u)
              1000000 m.band.wide := by
            rw [Travel.covers,decide_eq_true_eq] at ok
            have z := limits d pos short m.band.wide
            cases hw : m.band.wide <;> simp only [hw,Step,if_true,if_false,Bool.false_eq_true,
              scale,Nat.reducePow] at z ⊢ <;> omega
          obtain ⟨v,here,good⟩ := Mark.partial_step h height d _ _ step pos bound e
          simp only [short,if_true,arrive,clearance,ground,Bool.false_eq_true,if_false,descend,non,e,
            end_of_part,Exits.has,un]
          exact ⟨v,here,good⟩
      · obtain ⟨b,e,_,_⟩ := Pressure.full w s.body phase.inside height air
        have next := Mark.cross h height e
        have child : xs.has m.below.q := by
          have below := (closed _ mem).2.1 .soft
          simp only [edge,ground,Bool.false_eq_true,if_false] at below;exact below
        rw [if_neg short] at ok
        cases path with
        | stop | part => cases ok
        | row tail =>
          simp only [short,if_false,arrive,clearance,ground,Bool.false_eq_true,descend,non,e]
          exact ih (s:={s with body := erased s.body b}) _ next child un tail ok

theorem fixed_clock (w : World) (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar) (s : State) :
    (descend w dt forced n d s).gravity = s.gravity ∧
    (descend w dt forced n d s).safe = s.safe := by
  induction n generalizing s d with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [descend]
    split
    · exact ⟨rfl,rfl⟩
    · dsimp only
      generalize (if d < 1 then d else 1) = step
      cases fallStep w s.body step with
      | none => dsimp only;split <;> exact ⟨rfl,rfl⟩
      | some b => dsimp only;exact ih _ _

end FirstLock.Timed
