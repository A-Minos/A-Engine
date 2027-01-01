import Height
import Physics

namespace FirstLock
open Scalar

-- Coordinate of the top of the cell in the client's downward system.
def Pose.row (p : Pose) := p.piece.origin - signed p.y

def Interior (b : Body) := Inside b.y b.pose.row

theorem Interior.kick {b : Body} (h : Interior b) : b.lowerKick = false := by
  simp only [Body.lowerKick,(Inside.cell h).2.2,Bool.false_and]

private theorem cast_coord (x : Coord) : signed x = (x.val:Int) - 128 := rfl

theorem row_range (p : Pose) : -199 ≤ p.row ∧ p.row < 200 := by
  simp only [Pose.row,Kind.origin,cast_coord]
  split <;> omega

theorem restore_coord (x : Coord) : coord (signed x) = x := by
  apply Fin.ext
  simp only [coord,cast_coord,Fin.ofNat,Int.sub_add_cancel]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Nat.mod_eq_of_lt x.isLt

theorem signed_coord (x : Int) (l : -128 ≤ x) (h : x < 128) : signed (coord x) = x := by
  simp only [cast_coord,coord,Fin.ofNat]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have eq := Int.toNat_of_nonneg (show 0 ≤ x+128 by omega)
  rw [Nat.mod_eq_of_lt (show (x+128).toNat < 255+1 by omega)]
  omega

theorem row_side (p : Pose) (dx : Int) : (p.move dx 0).row = p.row := by
  simp only [Pose.row, Pose.move, Pose.make, Int.add_zero, restore_coord]

theorem row_below (p : Pose) (h : -3 ≤ signed p.y) :
    (p.move 0 (-1)).row = p.row+1 ∧ (p.move 0 (-1)).y ≠ p.y := by
  have v : signed (p.move 0 (-1)).y = signed p.y + (-1) := by
    apply signed_coord _ (by omega)
    rw [cast_coord];omega
  constructor
  · change p.piece.origin - signed (p.move 0 (-1)).y = p.row+1
    rw [v,Pose.row];omega
  · intro eq;rw [eq] at v;omega

private theorem project_same {p : Pose} {y : Scalar} (h : Inside y p.row) : p.project y = p := by
  simp only [Pose.project,h.cell.2.1,Pose.row,Int.sub_sub_self,restore_coord]

private theorem project_below {p : Pose} {y : Scalar} (h : Inside y (p.row+1)) :
    p.project y = p.move 0 (-1) := by
  have e : p.piece.origin - (p.row + 1) = signed p.y + (-1) := by unfold Pose.row;omega
  simp only [Pose.project,h.cell.2.1,e,Pose.move,Pose.make,Int.add_zero,restore_coord]

private theorem probe_below (b : Body) (h : Interior b) :
    b.pose.project (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = b.pose.move 0 (-1) := by
  obtain ⟨l,u⟩ := row_range b.pose
  have next : Inside (b.y+1) (b.pose.row+1) :=
    Inside.translate h 1 (by decide) (by decide) (by omega) (by omega)
  rw [next.cell.2.2,if_neg (by decide)]
  exact project_below next

private theorem recorded (b : Body) (p : Pose) (y : Scalar) :
    (b.recordFall p y).pose = p ∧ (b.recordFall p y).y = y ∧ (b.recordFall p y).spin = b.spin := by
  unfold Body.recordFall;split <;> exact ⟨rfl,rfl,rfl⟩

theorem fall_height (w : World) (b c : Body) (d : Scalar) (h : Interior b)
    (ok : fallStep w b d = some c) : c.y = advanceY b.y d := by
  simp only [fallStep,fallMotion,probe_below b h] at ok
  generalize advanceY b.y d = y at ok ⊢
  split at ok
  · cases ok
  · have eq : b.recordFall (b.pose.project y) y = c := Option.some.inj ok
    rw [← eq]; exact (recorded ..).2.1

-- A successful fractional step either stays in the row or reaches the
-- adjacent free row. A full step must reach that row unless grounded.
theorem interior_fall (w : World) (b c : Body) (h : Interior b) (hy : -3 ≤ signed b.pose.y)
    (d : Scalar) (a : 0 < d) (u : d ≤ 1) (ok : fallStep w b d = some c) :
    Interior c ∧ c.spin = b.spin ∧ (c.pose = b.pose ∨
      (grounded w.board b.pose = false ∧ c.pose = b.pose.move 0 (-1) ∧ c.pose.y ≠ b.pose.y)) := by
  obtain ⟨l,r⟩ := row_range b.pose
  have below := row_below b.pose hy
  simp only [fallStep,fallMotion,probe_below b h] at ok
  have rows := Inside.step h l r d a u
  generalize advanceY b.y d = y at ok rows
  split at ok
  · cases ok
  · rename_i free
    have eq : b.recordFall (b.pose.project y) y = c := Option.some.inj ok
    clear ok
    subst c
    have recd := recorded b (b.pose.project y) y
    refine ⟨?_,recd.2.2,?_⟩
    · unfold Interior
      rw [recd.1,recd.2.1]
      rcases rows with same|next
      · rwa [project_same same]
      · rwa [project_below next,below.1]
    · rw [recd.1]
      rcases rows with same|next
      · exact .inl (project_same same)
      · right
        rw [project_below next]
        refine ⟨?_,rfl,below.2⟩
        unfold grounded
        cases hg : blocked w.board (b.pose.move 0 (-1)) with
        | false => rfl
        | true => simp [hg] at free

theorem interior_clear (w : World) (b : Body) (h : Interior b)
    (free : blocked w.board b.pose = false) (air : grounded w.board b.pose = false)
    (d : Scalar) (a : 0 < d) (u : d ≤ 1) :
    ∃ c, fallStep w b d = some c ∧ c.y = advanceY b.y d := by
  obtain ⟨l,r⟩ := row_range b.pose
  have unblocked : blocked w.board (b.pose.project (advanceY b.y d)) = false := by
    rcases Inside.step h l r d a u with same | next
    · rwa [project_same same]
    · rw [project_below next];exact air
  refine ⟨b.recordFall (b.pose.project (advanceY b.y d)) (advanceY b.y d),?_,(recorded ..).2.1⟩
  unfold grounded at air
  simp only [fallStep,fallMotion,probe_below b h,unblocked,air,Bool.or_self,Bool.false_eq_true,
    if_false,Option.map]

theorem grounded_stop (w : World) (b : Body) (h : Interior b)
    (ground : grounded w.board b.pose) (d : Scalar) : fallStep w b d = none := by
  unfold grounded at ground
  simp only [fallStep,fallMotion,probe_below b h,ground,Bool.or_true,if_true,Option.map]

theorem interior_full (w : World) (b : Body) (h : Interior b) :
    (fallStep w b 1).map Body.pose =
      if grounded w.board b.pose then none else some (b.pose.move 0 (-1)) := by
  obtain ⟨l,r⟩ := row_range b.pose
  have proj := project_below (p:=b.pose) (Inside.full h l r)
  simp only [fallStep,fallMotion,probe_below b h,proj,Bool.or_self,grounded]
  split
  · simp only [Option.map]
  · simp only [Option.map,(recorded ..).1]

private theorem found {α : Type} (pred : α → Bool) (l : List α) (a : α)
    (h : l.find? pred = some a) : a ∈ l := by
  induction l with
  | nil => cases h
  | cons v vs ih =>
    rw [List.find?_cons] at h
    split at h
    · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    · exact List.mem_cons.mpr (.inr (ih h))

-- Test 1 is independent of the kick phase. Every element in the tail
-- has a positive zero-based index and hence a test number of at least 2.
theorem turn_at {board : Board} {p q : Pose} {r : Rotation} {test : Nat}
    (ok : turn board p r = some (q,test)) (lower : Bool) (keep : test = 1 ∨ lower = false) :
    turn board p r lower = some (q,test) := by
  rcases keep with rfl|rfl
  · simp only [turn,List.enum,List.enumFrom,List.map,List.find?_cons] at ok ⊢
    split at ok
    · exact ok
    · obtain ⟨⟨i,x,y⟩,mem,eq⟩ := List.mem_map.mp (found _ _ _ ok)
      have after (ds : List Cell) (n : Nat) (h : (i,(x,y)) ∈ ds.enumFrom n) : n ≤ i := by
        induction ds generalizing n with
        | nil => cases h
        | cons d ds ih =>
          rcases List.mem_cons.mp h with e|t
          · have : i = n := congrArg Prod.fst e;omega
          · exact Nat.le_trans (Nat.le_succ _) (ih _ t)
      have := after _ _ mem
      have : i+1 = 1 := congrArg Prod.snd eq
      omega
  · exact ok

theorem kind_turn (board : Board) (p q : Pose) (r : Rotation) (test : Nat)
    (h : turn board p r = some (q,test)) : q.piece = p.piece := by
  unfold turn at h
  obtain ⟨⟨i,x,y⟩,_,eq⟩ := List.mem_map.mp (found _ _ _ h)
  cases eq; rfl

theorem after_delay (b : Body) :
    b.resetDelay.pose = b.pose ∧ b.resetDelay.spin = b.spin ∧ b.resetDelay.y = b.y := by
  unfold Body.resetDelay; split <;> exact ⟨rfl,rfl,rfl⟩

theorem interior_turn (w : World) (b : Body) (h : Interior b) (r : Rotation) (q : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (q,n)) :
    Interior (b.turn w q n) ∧ (b.turn w q n).pose = q ∧ (b.turn w q n).spin = verdict w.board q n := by
  let dy := signed b.pose.y - signed q.y
  let raw := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  have old : Inside raw b.pose.row := by
    dsimp only [raw]; split
    · rw [Inside.cell h |>.1]
      exact kick_inside _ (by have := row_range b.pose;omega) (by have := row_range b.pose;omega)
    · exact h
  have new : Inside (raw + int dy) q.row := by
    have change : b.pose.row + dy = q.row := by
      simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok]; omega
    have range : -300 ≤ dy ∧ dy ≤ 300 := by simp only [dy,cast_coord];omega
    rw [← change]
    have bounds := row_range q
    exact old.translate _ range.1 range.2 (by omega) (by omega)
  simp only [Interior,Body.turn,(after_delay _).1,(after_delay _).2.1,(after_delay _).2.2,
    (Inside.cell h).2.2,Bool.and_false,Bool.false_eq_true,if_false]
  exact ⟨new,trivial,trivial⟩

theorem interior_spawn (p : Pose) : Inside (int p.row - frac 4 100) p.row :=
  spawn_inside _ (by have := row_range p;omega) (by have := row_range p;omega)

end FirstLock
