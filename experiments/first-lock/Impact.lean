import TurnRows

/- A fast gravity segment always spends its full duration on the lock
   timer if it survives. The first probe may start on an integer edge;
   subsequent probes follow a single cell of the same oriented piece. -/
namespace FirstLock.Impact
open Scalar Dominance TurnMask TurnTravel

variable {w : World} {s : State} {d : Fin 10}

private theorem clock (aligned : s.now.val%5 = 0) : frac 99 1000 ≤ duration s d := by
  have grid : ∀ i j : Fin 10, frac 99 1000 ≤
      frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50 := by decide
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [endTick,i];omega
  rw [duration];dsimp only;rw [diff,stamp];exact grid i d

-- Leave a positive, exactly representable remainder after 39 full
-- subtractions, even if the first projection starts off the grid.
private def Enough (h : Int) (x : Scalar) := h*scale + quantum ≤ x.units

private theorem speed (aligned : s.now.val%5 = 0) (sdf : Sdf w.handling.sdf)
    (high : 400 ≤ s.gravity) (force : Bool) :
    let x := fallDistance w s (duration s d) force
    if force then 1 ≤ x else Enough 39 x := by
  let dt := duration s d
  let f := w.handling.sdf
  let k := s.body.turns.val-30
  have extra : 0 ≤ (frac 1 2*dt*int k).units := by
    apply mul_nonneg (mul_nonneg (by decide) (elapsed s d))
    rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega)]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (by decide)
  have add (x y : Scalar) (pos : 0 ≤ x.units) (le : x.units ≤ y.units) :
      (x+0).units ≤ (y+frac 1 2*dt*int k).units := by
    apply round_le _ _ (by decide)
    · rw [unit_zero];omega
    · rw [unit_zero];omega
  cases force
  case true =>
    exact Int.le_trans (by decide : (1:Scalar).units ≤ ((20:Scalar)+0).units)
      (add 20 20 (by decide) (Int.le_refl _))
  have product (g : Scalar) (h : 400 ≤ g) : (frac 79 2).units ≤ (g*dt).units := by
    apply Int.le_trans (by decide : (frac 79 2).units ≤ ((400:Scalar)*frac 99 1000).units)
    apply round_le (by decide) _ (by decide)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (clock aligned) (by decide))
      (Int.mul_le_mul_of_nonneg_right h (elapsed s d))
  have scaled : (frac 79 2).units ≤ (s.gravity*dt*f).units := by
    have one : (1:Scalar).units ≤ f.units := by
      obtain ⟨n,l,u,e⟩ := sdf
      dsimp only [f];rw [e,unit_one,integral _ (by omega) (by omega)]
      simp only [scale,Nat.reducePow];omega
    apply Int.le_trans (by decide : (frac 79 2).units ≤ (frac 79 2*1).units)
    apply round_le (by decide) _ (by decide)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left one (by decide))
      (Int.mul_le_mul_of_nonneg_right (product _ high) (Int.le_trans (by decide) one))
  let base := s.gravity*dt
  let rate := if !s.soft then base else if f == 41 then 400*dt
    else if base*f < frac 5 100*f then frac 5 100*f else base*f
  have lower : (frac 79 2).units ≤ rate.units := by
    dsimp only [rate];split
    · exact product _ high
    · split
      · exact product _ (by decide)
      · split
        · rename_i h;exact Int.le_trans scaled (Int.le_of_lt h)
        · exact scaled
  exact Int.le_trans (by decide : 39*(scale:Int)+quantum ≤ (frac 79 2+0).units)
    (add _ _ (by decide) lower)

private theorem decrement {h : Int} {x : Scalar} (low : 0 ≤ h) (high : h ≤ 38)
    (dist : Enough (h+1) x) : Enough h (x-1) := by
  have cast := Int.toNat_of_nonneg low
  have floor := round_lower (x.units-(1:Scalar).units) 1 (h.toNat*1048576+1)
    (by decide) (by omega)
  change h*scale+quantum ≤ (round (x.units-(1:Scalar).units) 1).units
  rw [unit_one] at floor ⊢
  simp [Enough,scale,quantum] at dist floor ⊢;omega

private theorem cell {p : Pose} {u v : Int} (free : blocked w.board p = false)
    (mem : (u,v) ∈ p.piece.shape) :
    let h := signed p.y + (orient p.piece p.rot u v).2
    0 ≤ h ∧ h < 39 := by
  have ok : ¬blocked w.board p := by simp [free]
  rw [blocked,List.any_eq_true] at ok
  dsimp only;apply Classical.byContradiction;intro bad
  apply ok
  refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
  simp only [occupied,Bool.or_eq_true,decide_eq_true_eq];omega

private def Charged (t : Scalar) (q : State) :=
  q.body.locking = t ∧ q.body.locking ≤ 30 ∧ q.body.resets.val < 15

private theorem stopped (w : World) (s : State) (dt : Scalar) (force : Bool)
    (n : Nat) (x : Scalar) (pos : ¬x ≤ 0)
    (block : fallStep w s.body (if x < 1 then x else 1) = none) :
    let q := descend w dt force (n+1) x s
    q.done = false → force = false ∧ Charged (s.body.locking+dt) q := by
  rw [descend,if_neg pos];dsimp only;rw [block];dsimp only;split
  · simp [State.done,lock]
  · rename_i stay
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true] at stay
    exact fun _ => ⟨stay.1.2,rfl,Int.not_lt.mp stay.1.1,Nat.lt_of_not_ge stay.2⟩

private theorem timer {b c : Body} (fall : fallStep w b 1 = some c) :
    (Timed.erased b c).locking = b.locking := by
  unfold fallStep at fall
  cases e : fallMotion w b.pose b.y 1 with
  | none => rw [e] at fall;cases fall
  | some pair =>
    rw [e] at fall
    have same : b.recordFall pair.1 pair.2 = c := Option.some.inj fall
    rw [← same];unfold Timed.erased Body.recordFall;repeat' first | rfl | split

private theorem descend_cell (w : World) (dt : Scalar) (n : Nat) (s : State) (x : Scalar)
    (valid : Active w s.body) (u v : Int) (mem : (u,v) ∈ s.body.pose.piece.shape)
    (fuel : signed s.body.pose.y + (orient s.body.pose.piece s.body.pose.rot u v).2 < (n:Int))
    (dist : Enough (signed s.body.pose.y + (orient s.body.pose.piece s.body.pose.rot u v).2) x) :
    let q := descend w dt false n x s
    q.done = false → Charged (s.body.locking+dt) q := by
  induction n generalizing s x with
  | zero => have := (cell valid.1 mem).1;omega
  | succ n ih =>
    let h := signed s.body.pose.y + (orient s.body.pose.piece s.body.pose.rot u v).2
    have size : 0 ≤ h ∧ h < 39 := cell valid.1 mem
    change Enough h x at dist
    have pos : ¬x ≤ 0 := by
      change ¬x.units ≤ (0:Scalar).units;rw [unit_zero]
      simp only [Enough,scale,quantum,Nat.reducePow] at dist;omega
    cases floor : grounded w.board s.body.pose with
    | true =>
      exact fun live => (stopped _ _ dt false n x pos (supported _ _ valid.good floor _) live).2
    | false =>
      obtain ⟨b,fall,active,_,⟨ne,_⟩|⟨eq,_⟩⟩ := clear_step valid floor 1 (by decide) (by decide)
      · exact False.elim (ne rfl)
      let next := {s with body:=Timed.erased s.body b}
      have ready : Active w next.body := by dsimp only [next,Timed.erased];split <;> exact active
      have loc : next.body.pose = s.body.pose.move 0 (-1) := by
        dsimp only [next,Timed.erased];split <;> exact eq
      have same : (u,v) ∈ next.body.pose.piece.shape := by rw [loc];exact mem
      let j := signed next.body.pose.y + (orient next.body.pose.piece next.body.pose.rot u v).2
      have down : h = j+1 := by
        have below := (row_below s.body.pose (clear_y _ _ valid.1).1).1
        change s.body.pose.piece.origin - signed (s.body.pose.move 0 (-1)).y =
          s.body.pose.piece.origin - signed s.body.pose.y + 1 at below
        dsimp only [j,h];rw [loc]
        change _ = signed (s.body.pose.move 0 (-1)).y +
          (orient s.body.pose.piece s.body.pose.rot u v).2+1
        omega
      have bounds : 0 ≤ j ∧ j < 39 := cell ready.1 same
      have full : ¬x < 1 := by
        change ¬x.units < (1:Scalar).units;rw [unit_one]
        simp only [Enough,scale,quantum,Nat.reducePow] at dist ⊢;omega
      change h < _ at fuel
      rw [down] at dist
      have step := ih next (x-1) ready same (show j < (n:Int) by omega)
        (decrement bounds.1 (by omega) dist)
      have keep : next.body.locking = s.body.locking := timer fall
      rw [keep] at step
      rw [descend,if_neg pos];dsimp only;rw [if_neg full,fall];exact step

-- At the lower endpoint the probe can still name the original row, but
-- advanceY nudges the quantized integer into the row below. Everywhere
-- else the probe itself checks that row, including at the upper endpoint.
theorem supported_edge {b : Body}
    (band : (b.pose.row-1)*scale ≤ b.y.units ∧ b.y.units ≤ b.pose.row*scale)
    (floor : grounded w.board b.pose) : fallStep w b 1 = none := by
  let r := b.pose.row
  let x := b.y+1
  have range : -199 ≤ r ∧ r < 200 := row_range _
  have bounds : r*scale ≤ x.units ∧ x.units ≤ (r+1)*scale := by
    have e := round_interval (b.y.units+(1:Scalar).units) 1
      (r*1048576) ((r+1)*1048576) (by decide)
    change r*scale ≤ (round (b.y.units+(1:Scalar).units) 1).units ∧
      (round (b.y.units+(1:Scalar).units) 1).units ≤ (r+1)*scale
    rw [unit_one] at e ⊢
    change (r-1)*scale ≤ b.y.units ∧ b.y.units ≤ r*scale at band
    simp only [scale,quantum,Nat.reducePow] at band e ⊢;omega
  have below (z : Scalar) (eq : z.ceil = r+1) : blocked w.board (b.pose.project z) := by
    have p : b.pose.piece.origin - (r+1) = signed b.pose.y+(-1) := by
      dsimp only [r,Pose.row];omega
    simpa only [grounded,Pose.project,eq,p,Pose.move,Pose.make,Int.add_zero,restore_coord] using floor
  by_cases lower : x.units = r*scale
  · have same : x.floor = r := by
      change x.units/(scale:Int) = r
      simp only [scale,Nat.reducePow] at lower ⊢;omega
    let m := (x*1000000+frac 1 2).floor
    have quant : r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧
        100*m*scale ≤ 100000000*x.units+51*scale := quantized x r range same
    have exactRow : m = r*1000000 := by
      simp only [scale,Nat.reducePow] at lower quant;omega
    have next : Inside (advanceY b.y 1) (m/1000000+1) := unscale m (by omega) (by omega)
    have check := below (advanceY b.y 1) (next.cell.2.1.trans (by omega))
    simp only [fallStep,fallMotion,check,Bool.true_or,if_true];rfl
  · let probe := if x.isInt then x-frac 2 1000000 else x
    have eq : probe.ceil = r+1 := by
      dsimp only [probe];split
      · rename_i whole
        change (x.units%(scale:Int) == (0:Int)) = true at whole
        have nudge : (quantum:Int) ≤ (frac 2 1000000).units ∧
            (frac 2 1000000).units ≤ (scale:Int)-quantum := by decide
        have e := round_interval (x.units-(frac 2 1000000).units) 1
          (r*1048576+1) ((r+1)*1048576-1) (by decide)
        change -((-(round (x.units-(frac 2 1000000).units) 1).units)/(scale:Int)) = r+1
        simp only [beq_iff_eq,scale,quantum,Nat.reducePow] at whole lower bounds nudge e ⊢;omega
      · change -((-x.units)/(scale:Int)) = r+1
        simp only [scale,Nat.reducePow] at lower bounds ⊢;omega
    have check := below probe eq
    dsimp only [probe,x] at check
    simp only [fallStep,fallMotion,check,Bool.or_true,if_true];rfl

private theorem segment (w : World) (s : State) (dt : Scalar) (force : Bool) (x : Scalar)
    (block : force → fallStep w s.body 1 = none)
    (enter : ∀ b, fallStep w s.body 1 = some b → Active w b)
    (size : if force then 1 ≤ x else Enough 39 x) :
    let q := descend w dt force 41 x s
    q.done = false → Charged (s.body.locking+dt) q := by
  have full : ¬x < 1 := by
    change ¬x.units < (1:Scalar).units
    split at size
    · exact Int.not_lt.mpr size
    · rw [unit_one];simp only [Enough,scale,quantum,Nat.reducePow] at size ⊢;omega
  have pos : ¬x ≤ 0 := fun h => full (Int.lt_of_le_of_lt h (by decide))
  cases fall : fallStep w s.body 1 with
  | none =>
    exact fun live => (stopped w s dt force 40 x pos (by rw [if_neg full,fall]) live).2
  | some b =>
    have off : force = false := by
      cases force
      · rfl
      · rw [block rfl] at fall;cases fall
    rw [off,if_neg (by decide)] at size
    let next := {s with body:=Timed.erased s.body b}
    have active : Active w next.body := by
      dsimp only [next,Timed.erased];split <;> exact enter b fall
    have someCell (k : Kind) : ∃ u v, (u,v) ∈ k.shape := by
      cases k <;> exact ⟨_,_,List.mem_cons_self ..⟩
    obtain ⟨u,v,mem⟩ := someCell next.body.pose.piece
    have bounds := cell active.1 mem
    have left := decrement (h:=38) (by decide) (by decide) size
    have step := descend_cell w dt 40 next (x-1) active u v mem (by omega)
      (by simp only [Enough,scale,Nat.reducePow,next] at bounds left ⊢;omega)
    have keep : next.body.locking = s.body.locking := timer fall
    rw [keep] at step
    rw [off,descend,if_neg pos];dsimp only;rw [if_neg full,fall];exact step

theorem raw
    (band : (s.body.pose.row-1)*scale ≤ s.body.y.units ∧ s.body.y.units ≤ s.body.pose.row*scale)
    (enter : ∀ b, fallStep w s.body 1 = some b → Active w b)
    (on : s.done = false) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (sdf : Sdf w.handling.sdf) (high : 400 ≤ s.gravity) (live : (gravity w s d).done = false) :
    let q := gravity w s d
    q.body.locking = s.body.locking + duration s d ∧ q.body.locking ≤ 30 ∧ q.body.resets.val < 15 := by
  let advanced := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  have step := segment w advanced (duration s d) (forced w s) _
    (fun h => supported_edge band ((Bool.and_eq_true ..).mp h).2) enter
    (speed (d:=d) aligned sdf high (forced w s))
  simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false] at live ⊢
  split at live <;> rename_i h
  · rw [if_pos h];exact step live
  · rw [if_neg h];exact step live

theorem fast (valid : Active w s.body)
    (on : s.done = false) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (sdf : Sdf w.handling.sdf) (high : 400 ≤ s.gravity) (live : (gravity w s d).done = false) :
    let q := gravity w s d
    q.body.locking = s.body.locking + duration s d ∧ q.body.locking ≤ 30 ∧ q.body.resets.val < 15 := by
  have cell := (Window.cell valid.good).2.1
  change -((-s.body.y.units)/(scale:Int)) = s.body.pose.row at cell
  refine raw (by simp only [scale,Nat.reducePow] at cell ⊢;omega) ?_ on aligned cut sdf high live
  intro b fall
  cases floor : grounded w.board s.body.pose with
  | true => rw [supported _ _ valid.good floor] at fall;cases fall
  | false =>
    obtain ⟨c,step,h,_⟩ := clear_step valid floor 1 (by decide) (by decide)
    rw [step] at fall;cases fall;exact h

end FirstLock.Impact
