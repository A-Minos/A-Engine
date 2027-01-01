import TurnRate
import Travel

/- The last-turn table is enabled at a regular root. Preserve a slightly
   smaller binary margin through zero-time kicks. Unlike a plain ceil
   invariant, it also controls the six-digit nudge near the next row. -/
namespace FirstLock.TurnTravel
open Scalar Dominance TurnMask

-- The subtraction used to test the starting fraction can round down
-- by half an ulp at one. Keep that slack through integer translations.
private def edge : Nat := margin.units.toNat - 2^1020
private def Span (y : Scalar) (l u : Int) :=
  (l-1)*scale+lowPad ≤ y.units ∧ y.units ≤ u*scale-edge

def Active (w : World) (b : Body) :=
  blocked w.board b.pose = false ∧ Span b.y b.pose.row b.pose.row

variable {w : World} {b c : Body}

private theorem range (w : World) (p : Pose) (h : blocked w.board p = false) :
    -2 ≤ p.row ∧ p.row ≤ 41 := by
  have y := clear_y w.board p h
  simp only [Pose.row,Kind.origin];split <;> omega

private theorem of_inside {y : Scalar} {r : Int} (h : Inside y r) : Span y r r := by
  have : edge ≤ quantum := by decide
  have : lowPad ≤ quantum := by decide
  exact ⟨by have := h.lo;omega,by have := h.hi;omega⟩

theorem Active.good (h : Active w b) : Good b := by
  have le : 2^1053 ≤ edge := by decide
  have gap := h.2
  change (b.pose.row-1)*scale + lowPad ≤ b.y.units ∧
    b.y.units ≤ b.pose.row*scale - ↑(2^1053:Nat)
  unfold Span at gap;omega

theorem regular_active (free : blocked w.board b.pose = false) (h : Regular b) : Active w b := by
  let n := b.y.units - (int (b.pose.row-1)).units
  have r := row_range b.pose
  have lower := (regular_window b h).1
  change lowerMargin.units ≤ (round n 1).units ∧ (round n 1).units ≤ (1-margin).units at h
  have upper : n ≤ (scale:Int)-edge := by
    apply Int.not_lt.mp;intro lt
    have := round_le (by decide : 0 ≤ (scale:Int)-edge+1) (show (scale:Int)-edge+1 ≤ n by omega)
      (by decide : 0 < 1)
    have : (1-margin).units < (round ((scale:Int)-edge+1) 1).units := by decide
    omega
  dsimp only [n] at upper
  rw [integral _ (by omega) (by omega)] at upper
  exact ⟨free,lower,by simp only [scale,Nat.reducePow] at upper ⊢;omega⟩

-- The raw sum and the scaled height can have either sign.
theorem ordered {x y : Int} {n : Nat} (le : x ≤ y) (nz : 0 < n) :
    (round x n).units ≤ (round y n).units := by
  by_cases pos : 0 ≤ x
  · exact round_le pos le nz
  by_cases neg : y < 0
  · have h := round_le (by omega : 0 ≤ -y) (Int.neg_le_neg le) nz
    rw [round_value,round_value,if_neg (by omega),if_neg (by omega),Int.natAbs_neg,Int.natAbs_neg] at h
    rw [round_value,round_value,if_pos (by omega),if_pos neg];exact Int.neg_le_neg h
  · rw [round_value,round_value,if_pos (by omega),if_neg neg];omega

theorem quantize_le {x y : Scalar} (h : x.units ≤ y.units) :
    (x*1000000 + frac 1 2).floor ≤ (y*1000000 + frac 1 2).floor := by
  have mul : (x*1000000).units ≤ (y*1000000).units :=
    ordered (Int.mul_le_mul_of_nonneg_right h (by decide)) (by decide)
  have plus : (x*1000000 + frac 1 2).units ≤ (y*1000000 + frac 1 2).units :=
    ordered (Int.add_le_add_right mul _) (by decide)
  exact Int.ediv_le_ediv (by decide : 0 < (scale:Int)) plus

-- Check both endpoints on each board row and its whole probe. Rounding
-- is monotone, so these comparisons cover the entire interval.
private def endpoints (r : Int) : Bool :=
  let a := (r-1)*scale+lowPad
  let z := r*scale-edge
  decide (a ≤ (round a 1).units ∧ (round z 1).units ≤ z ∧
    (r-1)*1000000 ≤ (round a 1*1000000 + frac 1 2).floor ∧
    (round z 1*1000000 + frac 1 2).floor < r*1000000)

set_option maxRecDepth 4096 in
private theorem checked (r : Int) (hr : -3 ≤ r ∧ r ≤ 42) :
    let a := (r-1)*scale+lowPad
    let z := r*scale-edge
    a ≤ (round a 1).units ∧ (round z 1).units ≤ z ∧
    (r-1)*1000000 ≤ (round a 1*1000000 + frac 1 2).floor ∧
    (round z 1*1000000 + frac 1 2).floor < r*1000000 := by
  have check : ∀ i : Fin 46, endpoints ((i.val:Int)-3) = true := by decide
  have := Int.toNat_of_nonneg (show 0 ≤ r+3 by omega)
  have ok := check ⟨(r+3).toNat,by omega⟩
  simpa only [endpoints,decide_eq_true_eq,show ((r+3).toNat:Int)-3 = r by omega] using ok

private theorem sum (x y : Scalar) (l u : Int) (lo : -3 ≤ l) (hi : u ≤ 42)
    (a : (l-1)*scale+lowPad ≤ x.units+y.units) (b : x.units+y.units ≤ u*scale-edge) :
    Span (x+y) l u := by
  have le : l ≤ u := by simp only [scale,lowPad,Nat.reducePow] at a b;omega
  exact ⟨Int.le_trans (checked l (by omega)).1 (ordered a (by decide)),
    Int.le_trans (ordered b (by decide)) (checked u (by omega)).2.1⟩

private theorem scaled_band (x : Scalar) (l u : Int) (lo : -3 ≤ l) (hi : u ≤ 42)
    (h : Span x l u) :
    let m := (x*1000000+frac 1 2).floor
    (l-1)*1000000 ≤ m ∧ m < u*1000000 := by
  have le : l ≤ u := by simp only [Span,scale,lowPad,Nat.reducePow] at h;omega
  have exactX : (round x.units 1).units = x.units := by
    have hz := zero_translation x (by simp only [Span,scale,Nat.reducePow] at h ⊢;omega)
    change (round (x.units+(int 0).units) 1).units = x.units at hz
    simpa only [show (int 0).units = 0 by decide,Int.add_zero] using hz
  have a := ordered h.1 (by decide : 0 < 1)
  have b := ordered h.2 (by decide : 0 < 1)
  rw [exactX] at a b
  exact ⟨Int.le_trans (checked l (by omega)).2.2.1 (quantize_le a),
    Int.lt_of_le_of_lt (quantize_le b) (checked u (by omega)).2.2.2⟩

private theorem advance (h : Active w b) (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    let y := advanceY b.y d
    (d ≠ 1 ∧ Inside y b.pose.row) ∨ Inside y (b.pose.row+1) := by
  let r := b.pose.row
  let l := if d = 1 then r+1 else r
  have bounds : -2 ≤ r ∧ r ≤ 41 := range w b.pose h.1
  have lo : -3 ≤ l := by dsimp only [l];split <;> omega
  have band : Span (b.y+d) l (r+1) := by
    change (0:Scalar).units < d.units at pos
    change d.units ≤ (1:Scalar).units at small
    rw [unit_zero] at pos
    rw [unit_one] at small
    have cell : Span b.y r r := h.2
    apply sum _ _ _ _ lo (by omega)
    · dsimp only [l];split
      · rename_i full;rw [full,unit_one]
        simp only [Span,scale,Nat.reducePow] at cell ⊢;omega
      · have := cell.1;omega
    · simp only [Span,scale,Nat.reducePow] at cell small ⊢;omega
  have m := scaled_band _ _ _ lo (by omega) band
  let y := advanceY b.y d
  let k := (b.y+d)*1000000+frac 1 2
  change (l-1)*1000000 ≤ k.floor ∧ k.floor < (r+1)*1000000 at m
  have next : Inside y (k.floor/1000000+1) := unscale k.floor (by omega) (by omega)
  have rows : l ≤ k.floor/1000000+1 ∧ k.floor/1000000+1 ≤ r+1 := by omega
  by_cases down : k.floor/1000000+1 = r+1
  · right;rw [down] at next;exact next
  · left
    have stay : d ≠ 1 ∧ k.floor/1000000+1 = r := by
      by_cases eq : d = 1
      · rw [show l = r+1 from if_pos eq] at rows;omega
      · rw [show l = r from if_neg eq] at rows
        exact ⟨eq,by omega⟩
    rw [stay.2] at next;exact ⟨stay.1,next⟩

private theorem probe (h : Active w b) :
    b.pose.project (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = b.pose.move 0 (-1) := by
  have cell := (Window.translate h.good (row_range _) 1 (by decide) (by decide)).cell
  rw [show int 1 = (1:Scalar) from rfl] at cell
  have p : b.pose.piece.origin - (b.pose.row+1) = signed b.pose.y+(-1) := by unfold Pose.row;omega
  simp only [cell.2.2,cell.2.1,Bool.false_eq_true,if_false,Pose.project,p,
    Pose.move,Pose.make,Int.add_zero,restore_coord]

theorem clear_step (h : Active w b) (air : grounded w.board b.pose = false) (d : Scalar)
    (pos : 0 < d) (small : d ≤ 1) :
    ∃ c, fallStep w b d = some c ∧ Active w c ∧ c.spin = b.spin ∧
      ((d ≠ 1 ∧ c.pose = b.pose) ∨ (c.pose = b.pose.move 0 (-1) ∧ c.pose.y ≠ b.pose.y)) := by
  let y := advanceY b.y d
  let q := b.pose.project y
  have dest : Span y q.row q.row ∧
      ((d ≠ 1 ∧ q = b.pose) ∨ (q = b.pose.move 0 (-1) ∧ q.y ≠ b.pose.y)) := by
    have below := row_below b.pose (clear_y _ _ h.1).1
    rcases advance h d pos small with ⟨part,same⟩|next
    · have eq : q = b.pose := by
        simp only [q,y,Pose.project,same.cell.2.1,Pose.row,Int.sub_sub_self,restore_coord]
      exact ⟨by rw [eq];exact of_inside same,.inl ⟨part,eq⟩⟩
    · have p : b.pose.piece.origin - (b.pose.row+1) = signed b.pose.y+(-1) := by unfold Pose.row;omega
      have eq : q = b.pose.move 0 (-1) := by
        simp only [q,y,Pose.project,next.cell.2.1,p,Pose.move,Pose.make,Int.add_zero,restore_coord]
      exact ⟨by rw [eq,below.1];exact of_inside next,.inr ⟨eq,by rw [eq];exact below.2⟩⟩
  obtain ⟨band,whereTo⟩ := dest
  have free : blocked w.board q = false := by
    rcases whereTo with ⟨_,eq⟩|⟨eq,_⟩
    · rw [eq];exact h.1
    · rw [eq];exact air
  have motion : fallMotion w b.pose b.y d = some (q,y) := by
    unfold grounded at air
    change blocked w.board (b.pose.project (advanceY b.y d)) = false at free
    simp only [fallMotion,probe h,air,free,Bool.or_self,Bool.false_eq_true,if_false]
  refine ⟨b.recordFall q y,by rw [fallStep,motion];rfl,?_⟩
  have update (p : Pose) (z : Scalar) : (b.recordFall p z).pose = p ∧
      (b.recordFall p z).y = z ∧ (b.recordFall p z).spin = b.spin := by
    unfold Body.recordFall;split <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨loc,raw,spin⟩ := update q y
  rw [Active,loc,raw,spin]
  exact ⟨⟨free,band⟩,rfl,whereTo⟩

private theorem found {α : Type} {xs : List α} {test : α → Bool} {p : α}
    (ok : xs.find? test = some p) : test p := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [List.find?_cons] at ok;split at ok
    · cases ok;assumption
    · exact ih ok

private theorem delay (h : Active w b) : Active w b.resetDelay := by
  simp only [Active,(after_delay _).1,(after_delay _).2.2];exact h

theorem turned (h : Active w b) (r : Rotation) (q : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (q,n)) : Active w (b.turn w q n) := by
  have valid : blocked w.board q = false := by
    unfold turn at ok
    have test := found ok
    simpa using test
  let raw := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  have old : Span raw b.pose.row b.pose.row := by
    dsimp only [raw];split
    · rw [(Window.cell h.good).1]
      have bounds := row_range b.pose
      exact of_inside (kick_inside _ (by omega) (by omega))
    · exact h.2
  let dy := signed b.pose.y - signed q.y
  have change : b.pose.row+dy = q.row := by
    simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok];omega
  have cast (c : Coord) : signed c = (c.val:Int)-128 := rfl
  have diff : -300 ≤ dy ∧ dy ≤ 300 := by simp only [dy,cast];omega
  have bounds := range w q valid
  have translated : Span (raw+int dy) q.row q.row := by
    apply sum _ _ _ _ (by omega) (by omega) <;>
      rw [integral _ (by omega) (by omega)] <;>
      simp only [Span,scale,Nat.reducePow] at old ⊢ <;> omega
  simp only [Body.turn,(Window.cell h.good).2.2,Bool.and_false,Bool.false_eq_true,if_false]
  exact delay ⟨valid,translated⟩

private theorem rotate_active {s : State} (h : Active w s.body) (r : Rotation) :
    Active w (rotate w s r).body := by
  simp only [rotate,h.good.kick];split
  · exact h
  · rename_i p n ok;exact turned h r p n ok

private theorem slam_active (h : Active w b) (n : Nat) : Active w (slam w n b) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    rw [slam]
    cases floor : grounded w.board b.pose with
    | true => rw [supported w b h.good floor 1];exact h
    | false =>
      obtain ⟨c,e,hc,_⟩ := clear_step h floor 1 (by decide) (by decide)
      rw [e];exact ih hc

private theorem shift_active {s : State} (h : Active w s.body) (dx : Int) :
    Active w (shift w s dx).body := by
  simp only [shift];split
  · exact h
  · rename_i free
    let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    have valid : Active w b := by
      refine ⟨Bool.not_eq_true .. |>.mp free,?_⟩
      simp only [b,Body.moved,row_side];exact h.2
    apply delay
    split
    · exact slam_active valid 41
    · exact valid

private theorem button {s : State} (h : Active w s.body) (k : Key) :
    Active w (press w s k).body ∧ (press w s k).gravity = s.gravity := by
  have g : (press w s k).gravity = s.gravity := by
    unfold press;split
    · rfl
    · cases k <;> simp only [shift,rotate,swap,lock] <;> repeat' first | rfl | split
  refine ⟨?_,g⟩
  unfold press;split
  · exact h
  · cases k with
    | cw | half | ccw => exact rotate_active h _
    | left | right => exact shift_active h _
    | soft => exact h
    | drop =>
      dsimp only;split
      · exact h
      · exact slam_active h 41
    | hold =>
      simp only [swap];split
      · exact h
      · split
        · exact h
        · rename_i p spawnOk
          have free : blocked w.board p = false := by
            cases r : w.replacement with
            | none => simp [r] at spawnOk
            | some kind =>
              rw [r] at spawnOk
              change spawn w.board kind w.lastClear = some p at spawnOk
              unfold spawn at spawnOk
              have test := found spawnOk
              simpa using test
          let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
          have start : Active w b := ⟨free,of_inside (interior_spawn p)⟩
          split
          · exact slam_active start 41
          · exact start

private theorem descend_active (s : State) (h : Active w s.body)
    (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Active w (descend w dt force n d s).body := by
  induction n generalizing d s with
  | zero => exact h
  | succ n ih =>
    rw [descend];split
    · exact h
    · rename_i pos
      dsimp only
      cases floor : grounded w.board s.body.pose with
      | true =>
        rw [supported w s.body h.good floor]
        dsimp only;split
        · exact slam_active (b:={s.body with locking:=s.body.locking+dt}) h 41
        · exact h
      | false =>
        let step := if d < 1 then d else 1
        have small : 0 < step ∧ step ≤ 1 := by
          dsimp only [step];split
          · rename_i lt;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt lt⟩
          · decide
        obtain ⟨c,e,hc,_⟩ := clear_step h floor step small.1 small.2
        rw [e];dsimp only;apply ih
        split <;> exact hc

-- Arbitrary prefixes may change gravity at a frame boundary. Between
-- states at the very same timestamp, it cannot change.
theorem path (w : World) (s : State) (l : List Action) (h : Active w s.body) :
    let q := l.foldl (motion w).step s
    Active w q.body ∧ (q.now = s.now → q.gravity = s.gravity) := by
  induction l generalizing s with
  | nil => exact ⟨h,fun _ => rfl⟩
  | cons a tail ih =>
    let q := (motion w).step s a
    have step : Active w q.body ∧ (q.now = s.now → q.gravity = s.gravity) := by
      cases a with
      | press k => exact ⟨(button h k).1,fun _ => (button h k).2⟩
      | release k =>
        cases k <;> try exact ⟨h,fun _ => rfl⟩
        dsimp only [q,motion,Motion.step];split <;> exact ⟨h,fun _ => rfl⟩
      | wait d =>
        change Active w (gravity w s d).body ∧ ((gravity w s d).now = s.now →
          (gravity w s d).gravity = s.gravity)
        cases active : s.done
        · cases cut : legalCut s d
          · simpa [gravity,cut] using h
          · have time := gravity_clock w s d active cut
            have later := endTick_later s d
            refine ⟨?_,fun eq => False.elim (by rw [eq] at time;omega)⟩
            simp only [gravity,active,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
            split
            · dsimp only;apply descend_active;exact h
            · apply descend_active;exact h
        · simpa [gravity,active] using h
    obtain ⟨live,clock⟩ := ih q step.1
    refine ⟨live,fun eq => ?_⟩
    have first : q.now = s.now := by
      have up := clock_lower w q tail
      change (tail.foldl (motion w).step q).now = s.now at eq
      rw [eq] at up
      exact Fin.ext (Nat.le_antisymm up (step_clock ..))
    exact (clock (eq.trans first.symm)).trans (step.2 first)

-- The very same cell remains in the field on every downward edge.
private theorem cell {p : Pose} {u v : Int} (h : blocked w.board p = false)
    (mem : (u,v) ∈ p.piece.shape) :
    0 ≤ signed p.y + (orient p.piece p.rot u v).2 ∧
      signed p.y + (orient p.piece p.rot u v).2 < 39 := by
  have valid : ¬ blocked w.board p = true := by simp [h]
  rw [blocked,List.any_eq_true] at valid
  let y := signed p.y + (orient p.piece p.rot u v).2
  have outside : ¬ (y ≥ 39 ∨ y < 0) := by
    intro bad
    apply valid
    refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
    simp only [occupied,Bool.or_eq_true,decide_eq_true_eq]
    exact bad.imp_right fun lt => .inl (.inr lt)
  dsimp only [y] at outside;omega

theorem room (p : Pose) (h : blocked w.board p = false) : Timed.clearance w 41 p < 41 := by
  have bound (n : Nat) (p : Pose) (free : blocked w.board p = false) (x y : Int)
      (mem : (x,y) ∈ p.piece.shape) :
      (Timed.clearance w n p:Int) ≤ signed p.y + (orient p.piece p.rot x y).2 := by
    induction n generalizing p with
    | zero => exact (cell free mem).1
    | succ n ih =>
      rw [Timed.clearance];split
      · exact (cell free mem).1
      · rename_i air
        have open' : blocked w.board (p.move 0 (-1)) = false := (Bool.not_eq_true ..).mp air
        have less := ih (p.move 0 (-1)) open' mem
        have next := (row_below p (clear_y _ _ free).1).1
        change p.piece.origin - signed (p.move 0 (-1)).y = p.piece.origin - signed p.y+1 at next
        change _ ≤ _ + (orient p.piece p.rot x y).2 at less
        omega
  have someCell (k : Kind) : ∃ x y, (x,y) ∈ k.shape := by
    cases k <;> exact ⟨_,_,List.mem_cons_self ..⟩
  obtain ⟨x,y,mem⟩ := someCell p.piece
  have size := bound 41 p h x y mem
  have valid := (cell h mem).2
  omega

end FirstLock.TurnTravel
