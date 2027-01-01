import PhaseMotion
import Travel

/- Eligibility is tested once at the root. For the slow case the last
   increment may happen on arrival, but must not affect any departure.
   No assertion about the fractional phase of a reached state is needed. -/
namespace FirstLock.Phase
open Scalar Dominance TurnTravel

def eligible (w : World) (last : Nat) (s : State) :=
  Regular s.body ∧ nearHeight s.body.y ∧
  ((Space.values 42).any fun k => 5 ≤ k.val && w.handling.sdf == int k.val) ∧
  0 ≤ s.gravity.units ∧ (10 ≤ s.gravity ∨
    ((last*5-1)/50 ≤ max (s.now.val/50) 7200 ∧ nearRate s.gravity))

instance (w : World) (last : Nat) (s : State) : Decidable (eligible w last s) := by
  unfold eligible Regular nearHeight nearRate;dsimp only;infer_instance

-- On the supported domain the additional handling and sign checks
-- disappear, leaving just the runtime guard on the two rounded products.
theorem eligible_iff (w : World) (last : Nat) (s : State)
    (sdf : Sdf w.handling.sdf) (pos : 0 ≤ s.gravity.units) :
    eligible w last s ↔ Regular s.body ∧ nearHeight s.body.y ∧
      (10 ≤ s.gravity ∨ ((last*5-1)/50 ≤ max (s.now.val/50) 7200 ∧ nearRate s.gravity)) := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,fun h => ⟨h.1,h.2.1,?_,pos,h.2.2⟩⟩
  obtain ⟨k,lo,hi,eq⟩ := sdf
  let i : Fin 42 := ⟨k,by omega⟩
  exact List.any_eq_true.mpr ⟨i,Space.mem_values i,(Bool.and_eq_true ..).mpr
    ⟨decide_eq_true lo,(beq_iff_eq ..).mpr eq⟩⟩

-- Only the key, never the simulated body, loses bits.
def matchKey (w : World) (last : Nat) (s : State) (x y : Scalar) :=
  if eligible w last s then bucket x = bucket y else x = y

instance (w : World) (last : Nat) (s : State) (x y : Scalar) : Decidable (matchKey w last s x y) := by
  if h : eligible w last s then
    simp only [matchKey,h,if_true];infer_instance
  else
    simp only [matchKey,h,if_false];infer_instance

private def Track (last : Nat) (s : State) :=
  s.now.val%5 = 0 ∧ (s.now.val/5 < last → 0 ≤ s.gravity.units ∧
    (10 ≤ s.gravity ∨ ((last*5-1)/50 ≤ max (s.now.val/50) 7200 ∧ nearRate s.gravity)))

variable {w : World} {a b root : State} {last : Nat}

private theorem after (time : Track last b) (w : World) (action : Action) :
    Track last ((motion w).step b action) := by
  cases action with
  | press k =>
    have g : (press w b k).gravity = b.gravity := by
      unfold press;split
      · rfl
      · cases k <;> simp only [shift,rotate,swap,lock] <;> repeat' first | rfl | split
    simp only [motion,Motion.step,Track,press_clock,g];exact time
  | release k =>
    cases k <;> try exact time
    simp only [motion,Motion.step];split <;> exact time
  | wait d =>
    change Track last (gravity w b d)
    cases active : b.done with
    | true => simpa only [gravity,active,Bool.true_or,if_true] using time
    | false =>
      cases legal : legalCut b d with
      | false => simpa only [gravity,legal,Bool.not_false,Bool.or_true,if_true] using time
      | true =>
        rw [Track,gravity_clock _ _ _ active legal]
        refine ⟨by simp only [endTick,Nat.mul_mod_left],?_⟩
        intro earlier
        have future := endTick_later b d
        obtain ⟨pos,rate⟩ := time.2 (by omega)
        simp only [gravity,active,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
        split
        · rename_i advance
          have high : 10 ≤ b.gravity := by
            rcases rate with h|⟨limit,_⟩
            · exact h
            obtain ⟨eq,above⟩ := (Bool.and_eq_true ..).mp advance
            have := eq_of_beq eq
            have := of_decide_eq_true above
            omega
          have rose : (10:Scalar).units ≤ (b.gravity+increment).units := by
            have h : 0 ≤ increment.units := by decide
            change (10:Scalar).units ≤ b.gravity.units at high
            exact Int.le_trans (by decide) (round_le (by decide : 0 ≤ (10:Scalar).units)
              (Int.le_trans high (Int.le_add_of_nonneg_right h)) (by decide : 0 < 1))
          exact ⟨Int.le_trans (by decide) rose,.inl rose⟩
        · rw [(Timed.fixed_clock ..).1]
          exact ⟨pos,rate.imp_right (fun h => ⟨by have := h.1;omega,h.2⟩)⟩

private theorem walk (rel : Same a b) (sdf : Sdf w.handling.sdf) (time : Track last b)
    (l : List Action) (limit : (l.foldl (motion w).step b).now.val/5 ≤ last) :
    Same (l.foldl (motion w).step a) (l.foldl (motion w).step b) ∧
    Track last (l.foldl (motion w).step b) := by
  induction l generalizing a b with
  | nil => exact ⟨rel,time⟩
  | cons action tail ih =>
    refine ih (rel.step w action sdf ?_) (after time w action) limit
    intro d eq live legal
    subst action
    have later := clock_lower w (gravity w b d) tail
    rw [gravity_clock _ _ _ live legal] at later
    change (tail.foldl (motion w).step (gravity w b d)).now.val/5 ≤ last at limit
    obtain ⟨pos,rate⟩ := time.2 (by unfold endTick at later;omega)
    exact ⟨⟨pos,rate.imp_right And.right⟩,time.1⟩

private theorem allowed (ok : eligible w last root) : Sdf w.handling.sdf := by
  obtain ⟨k,_,good⟩ := List.any_eq_true.mp ok.2.2.1
  obtain ⟨lo,eq⟩ := (Bool.and_eq_true ..).mp good
  exact ⟨k.val,of_decide_eq_true lo,by omega,eq_of_beq eq⟩

private theorem reached (ok : eligible w last root) (align : root.now.val%5 = 0)
    (l : List Action) (limit : (l.foldl (motion w).step root).now.val/5 ≤ last) :
    Same (l.foldl (motion w).step root) (l.foldl (motion w).step root) ∧
    Track last (l.foldl (motion w).step root) := by
  have sdf := allowed ok
  obtain ⟨reg,near,_,rate⟩ := ok
  have win := regular_window _ reg
  have center := enter _ (window_bound win (row_range _)) near
  have start : Pair root.body root.body := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,win,win,_,center,center⟩
  exact walk ⟨start,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ sdf ⟨align,fun _ => rate⟩ l limit

-- x and y are reached states. The comparison state z has the pose of
-- x after O normalization, y's soft flag and height, and x's counters.
-- z itself need not have been reached by the forward search.
theorem replay (w : World) (last : Nat) (root x y : State) (align : root.now.val%5 = 0)
    (left : ∃ l : List Action, l.foldl (motion w).step root = x)
    (right : ∃ l : List Action, l.foldl (motion w).step root = y)
    (time : x.now = y.now) (row : x.body.pose.row = y.body.pose.row)
    (key : matchKey w last root x.body.y y.body.y) (l : List Action) :
    let a := {x.square with soft:=y.soft}
    let z := {a with body:={a.body with y:=y.body.y}}
    let p := l.foldl (motion w).step a
    let q := l.foldl (motion w).step z
    q.now.val/5 ≤ last → p.now = q.now ∧ p.locked = q.locked ∧ p.target = q.target := by
  dsimp only
  intro limit
  unfold matchKey at key;split at key
  · rename_i ok
    let a := {x.square with soft:=y.soft}
    let z := {a with body:={a.body with y:=y.body.y}}
    have before := clock_lower w z l
    change x.now.val ≤ (l.foldl (motion w).step z).now.val at before
    change (l.foldl (motion w).step z).now.val/5 ≤ last at limit
    have valid (b : State) (path : ∃ k : List Action, k.foldl (motion w).step root = b) (eq : x.now = b.now) :
        Same b b ∧ Track last b := by
      obtain ⟨k,rfl⟩ := path
      exact reached ok align k (by rw [← eq];omega)
    obtain ⟨hx,clock⟩ := valid x left rfl
    have hy := (valid y right time).1
    obtain ⟨m,cx,_⟩ := hx.body.cell
    obtain ⟨n,cy,_⟩ := hy.body.cell
    have same := unique cx cy (window_bound hx.body.left (row_range _)) key
    rw [← same] at cy
    have ry : Window y.body.y x.body.pose.row := by rw [row];exact hy.body.left
    have pair : Pair a.body z.body := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hx.body.left,ry,m,cx,cy⟩
    have rel : Same a z := ⟨pair,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have finish := (walk rel (allowed ok) clock l limit).1
    exact ⟨finish.now,finish.locked,finish.target⟩
  · rw [← key]
    exact ⟨rfl,rfl,rfl⟩

end FirstLock.Phase
