import Approach

/- The reverse graph needs only single-row edges. A physical segment
   may consume several of them and clear Spin on its first crossing.
   Saturating the graph distances is harmless: only inequalities matter. -/
namespace FirstLock.Approach
open Scalar Dominance TurnTravel Agenda

structure Rows (w : World) (goals : Spatial.Signature → Bool) (inside : State → Bool)
    (g : Suffix.Stage) (vertices : List Target) : Prop where
  indexed : ∀ s, inside s → 0 < g.steps s.target → s.target ∈ vertices
  zero : ∀ z ∈ vertices, signed z.pose.y ≤ g.high z → g.steps z = 0
  goal : ∀ z ∈ vertices, grounded w.board z.pose → goals z.key → signed z.pose.y ≤ g.high z
  down : ∀ z ∈ vertices, grounded w.board z.pose = false →
    below z ∈ vertices ∧ g.high (below z) ≤ g.high z ∧ g.steps z ≤ g.steps (below z)+1
  tap : ∀ s, inside s → Active w s.body → 0 < g.steps s.target → s.done = false →
    0 < s.safe.val → ∀ key, let q := press w s key
    q.held = s.held → g.high q.target ≤ g.high s.target ∧ g.steps s.target ≤ g.steps q.target

private structure Fall (w : World) (g : Suffix.Stage) (vertices : List Target)
    (z : Target) (s : State) : Prop where
  member : s.target ∈ vertices
  high : g.high s.target ≤ g.high z
  steps : (g.steps z:Int) ≤ g.steps s.target + (signed z.pose.y - signed s.body.pose.y)
  floor : s.locked → grounded w.board s.body.pose

variable {w : World} {goals : Spatial.Signature → Bool} {inside : State → Bool}
  {g : Suffix.Stage} {vertices : List Target} {s : State}

private theorem same (mem : s.target ∈ vertices) (live : s.locked = false) :
    Fall w g vertices s.target s :=
  ⟨mem,Int.le_refl _,by simp [State.target],fun yes => False.elim (Bool.noConfusion (live.symm.trans yes))⟩

private theorem stuck (mem : s.target ∈ vertices) (valid : Active w s.body)
    (floor : grounded w.board s.body.pose) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar)
    (pos : ¬d ≤ 0) : Fall w g vertices s.target (descend w dt force (n+1) d s) := by
  let b := {s.body with locking:=s.body.locking+dt}
  have stop : slam w 41 b = b := by rw [slam,supported w b valid.good floor 1]
  have resting (q : State) (eq : q.target = s.target) : Fall w g vertices s.target q := by
    have place : q.body.pose = s.body.pose := congrArg Target.pose eq
    exact ⟨by rw [eq];exact mem,by rw [eq];omega,by rw [eq,place];simp [State.target],
      fun _ => by rw [place];exact floor⟩
  rw [descend,if_neg pos];dsimp only;rw [supported w s.body valid.good floor];dsimp only;split
  · apply resting;simp only [State.target,lock,stop]
  · exact resting _ rfl

private theorem descent (rows : Rows w goals inside g vertices) (mem : s.target ∈ vertices)
    (valid : Active w s.body) (live : s.locked = false) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Fall w g vertices s.target (descend w dt force n d s) := by
  induction n generalizing s d with
  | zero => exact same mem live
  | succ n ih =>
    by_cases stop : d ≤ 0
    · rw [descend,if_pos stop];exact same mem live
    cases floor : grounded w.board s.body.pose with
    | true => exact stuck mem valid floor dt force n d stop
    | false =>
      let step := if d < 1 then d else (1:Scalar)
      have size : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · rename_i lt;exact ⟨Int.lt_of_not_ge stop,Int.le_of_lt lt⟩
        · decide
      obtain ⟨c,e,active,spin,loc⟩ := clear_step valid floor step size.1 size.2
      let q := {s with body:=Timed.erased s.body c}
      have on : Active w q.body := by dsimp only [q,Timed.erased];split <;> exact active
      rw [descend,if_neg stop];dsimp only;rw [e]
      change Fall w g vertices s.target (descend w dt force n (d-step) q)
      rcases loc with ⟨_,stationary⟩|⟨move,diff⟩
      · have eq : q.target = s.target := by simp [q,Timed.erased,State.target,stationary,spin]
        rw [← eq];exact ih (by rw [eq];exact mem) on live _
      · have eq : q.target = below s.target := by
          rw [move] at diff
          simp only [q,Timed.erased,(beq_eq_false_iff_ne ..).mpr diff,Bool.false_eq_true,if_false,
            State.target,move,below]
        obtain ⟨next,down,cost⟩ := rows.down s.target mem floor
        obtain ⟨hit,base,bound,endAt⟩ := ih (s:=q) (by rw [eq];exact next) on live (d-step)
        rw [eq] at base bound
        have height : signed (below s.target).pose.y = signed s.target.pose.y-1 := by
          have row := (row_below s.body.pose (clear_y _ _ valid.1).1).1
          simp only [below,State.target,Pose.row,Pose.move,Pose.make] at row ⊢;omega
        rw [height] at bound
        exact ⟨hit,Int.le_trans base down,by omega,endAt⟩

private theorem arrived (rows : Rows w goals inside g vertices) (mem : inside s)
    (valid : Active w s.body) (high : 0 < g.steps s.target) (live : s.done = false)
    (d : Fin 10) (legal : legalCut s d) : Fall w g vertices s.target (gravity w s d) := by
  have off : s.locked = false := by simp [State.done] at live;exact live.1
  let p := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let force := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let dt := duration s d
  have valid' := descent (s:=p) rows (rows.indexed s mem high) valid off dt force 41 (fallDistance w s dt force)
  simp only [gravity,live,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split
  · exact ⟨valid'.member,valid'.high,valid'.steps,valid'.floor⟩
  · exact valid'

theorem Rows.wait_member (rows : Rows w goals inside g vertices) (mem : inside s)
    (valid : Active w s.body) (high : 0 < g.steps s.target) (live : s.done = false)
    (d : Fin 10) (legal : legalCut s d) : (gravity w s d).target ∈ vertices :=
  (arrived rows mem valid high live d legal).member

theorem Rows.corridor {u : Window} {one : Bool} (rows : Rows u.world u.goals inside g vertices)
    (still : ∀ s, inside s → u.world.instant s = false)
    (slow : one → ∀ s, inside s → s.body.turns.val ≤ 30 → ∀ d, legalCut s d →
      fallDistance u.world s (duration s d) false ≤ 1) : Corridor u inside one g := by
  refine ⟨still,?_,?_,slow,?_⟩
  · intro s mem high
    apply Int.not_le.mp;intro atOrBelow
    have := rows.zero _ (rows.indexed _ mem high) atOrBelow;omega
  · intro s mem v high on safe a
    dsimp only;intro sameHeld
    cases a with
    | press key =>
      obtain ⟨h,cost⟩ := rows.tap s mem v high on safe key sameHeld
      exact ⟨h,by simp only [fee,Int.add_zero];exact Int.ofNat_le.mpr cost⟩
    | release key =>
      cases key <;> constructor <;> simp [motion,Motion.step,State.target,fee,on]
    | wait d =>
      cases legal : legalCut s d with
      | false => constructor <;> simp [motion,Motion.step,gravity,legal,fee]
      | true =>
        have hit := arrived rows mem v high on d legal
        exact ⟨hit.high,hit.steps⟩
  · intro s mem v high on d legal
    dsimp only;intro locked goal
    have hit := arrived rows mem v high on d legal
    have target := rows.goal _ hit.member (hit.floor locked) goal
    exact ⟨target,rows.zero _ hit.member target⟩

end FirstLock.Approach
