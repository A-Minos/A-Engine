import OrbitFeeder

/- Dynamic support schedule. Absolute launch rows distinguish ties on
   different sides of the same half-microcell; a long wait pays just
   one final fraction. Only unsaturated departures use the .05 grid. -/
namespace FirstLock.OrbitSchedule
open Scalar Dominance TurnTravel Aperture OrbitEntry Agenda
open BoundaryFlight.Stride (cell Grid sharp cell_range turn_grid slam_course)

variable {w : World} {s q root : State} {b c : Body} {x z : Scalar}
  {d : Fin 10} {m n : Nat} {i h : Int}

-- The positive-clearance branch of BoundaryFlight.fast, after removing
-- clipping. This is the batching used by free_fall_y, not a repeated
-- sum of rounded one-beat distances.
private def batch (y : Scalar) : Nat → Scalar
  | 0 => y
  | 1 => advanceY y 1
  | k+2 => advanceY (advanceY y 1) (int (k+1:Int))

private def trip (y x : Scalar) :=
  let n := x.floor.toNat
  let rem := x-int n
  if 0 < rem.units then advanceY (batch y n) rem else batch y n

private theorem free (w : World) (s : State) (dt x : Scalar) (k : Nat) (one : 1 ≤ x)
    (fit : ¬int k < x) :
    (BoundaryFlight.fast w s dt x k).body.y = trip s.body.y x := by
  have pos : ¬x ≤ 0 := fun le => Int.not_lt.mpr one (Int.lt_of_le_of_lt le (by decide))
  have empty : ¬0 < x-x := by
    change ¬ (0:Scalar).units < (round (x.units-x.units) 1).units
    rw [Int.sub_self];decide
  rw [BoundaryFlight.fast,if_neg pos]
  let f := fun (u : Scalar) =>
    {s with body:=Timed.erased s.body (s.body.recordFall (s.body.pose.project (trip s.body.y u)) (trip s.body.y u))}
  change (let u := if int k < x then int k else x
          if decide (0 < x-u) then _ else f u).body.y = _
  simp only [fit,if_false,empty,decide_False,Bool.false_eq_true,f,Timed.erased,Body.recordFall]
  split <;> split <;> rfl

private def decode (k : Int) := int k / 1000000
private def settle (k : Int) :=
  let y := decode k
  if y.isInt then y+frac 1 1000000 else y

private theorem interior {r j : Int} (row : -100 ≤ r ∧ r ≤ 100) (inCell : 1 ≤ j ∧ j < 1000000) :
    settle (r*1000000+j) = decode (r*1000000+j) ∧ Inside (decode (r*1000000+j)) (r+1) := by
  let k := r*1000000+j
  have fit := accurate ((int k).units*scale) (1000000:Scalar).units.natAbs (by decide)
    (by rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega),million]
        simp only [scale,k,Nat.reducePow];omega)
  change _ ≤ (decode k).units*_ ∧ (decode k).units*_ ≤ _ at fit
  rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega),million,
    show ((1000000:Int)*scale).natAbs = 1000000*scale by decide] at fit
  have good : Inside (decode k) (r+1) := by
    constructor <;> simp only [k,scale,quantum,Micro.fine,Nat.reducePow] at fit ⊢ <;> omega
  change settle k = decode k ∧ _
  exact ⟨by simp [settle,good.cell.2.2],good⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem whole_row (v : Reach.Valid w b) (hit : fallStep w b 1 = some c)
    (down : rows b c = 1) (size : 1 ≤ n ∧ n ≤ 40) :
    batch b.y n = decode ((b.pose.row-1+n)*1000000+cell b) := by
  have range : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41 := by
    have := clear_y _ _ v.free;simp only [Pose.row,Kind.origin];split <;> omega
  obtain ⟨_,raw,inside,_,kind⟩ := Reach.normalized v.band (by decide) (by decide) hit
  have row : c.pose.row = b.pose.row+1 := by unfold rows at down;simp only [Pose.row,kind];omega
  have phase := cell_range b
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      let d := Phase.digits (b.y+1)
      have place := inside.cell.2.1
      rw [raw,(BoundaryFlight.projection v 1 (by decide) (by decide)).1,row] at place
      change d/1000000+1 = b.pose.row+1 at place
      rw [show b.pose.row-1+((↑(0+1:Nat)):Int) = b.pose.row by omega]
      change settle d = decode (b.pose.row*1000000+max 1 (d%1000000))
      by_cases equal : d = b.pose.row*1000000
      · have nudged : ∀ i : Fin 44, let j := ((i.val:Int)-2)*1000000
                         settle j = decode (j+1) := by decide
        have cast := Int.toNat_of_nonneg (show 0 ≤ b.pose.row+2 by omega)
        have ok := nudged ⟨(b.pose.row+2).toNat,by omega⟩
        dsimp only at ok
        rw [show ((b.pose.row+2).toNat:Int)-2 = b.pose.row by omega] at ok
        rw [show max 1 (d%1000000) = 1 by omega,equal];exact ok
      · have good := (interior (r:=b.pose.row) (j:=d%1000000) (by omega) (by omega)).1
        rw [show b.pose.row*1000000+d%1000000 = d by omega] at good
        exact good.trans (congrArg decode (by omega))
    | succ n =>
      have p := (BoundaryFlight.Stride.whole v hit).1
      have step : Micro.Step (int (n+1:Int)) (((n:Int)+1)*1000000) (((n:Int)+1)*1000000) 41000000 := by
        unfold Micro.Step
        rw [integral _ (by omega) (by omega)]
        simp [Micro.margin,scale];omega
      obtain ⟨k,l,u,eq⟩ := p.exact.quantize (by omega) (by omega) step
      rw [row,raw] at eq
      rw [batch]
      change settle (((advanceY b.y 1+int (n+1:Int))*1000000+frac 1 2).floor) = _
      rw [eq,show (b.pose.row+1-1)*1000000+cell b+k =
        (b.pose.row-1+↑(n+2:Nat))*1000000+cell b by omega]
      exact (interior (by omega) phase).1

private def nudge (k : Int) := k/1000000*1000000 + max 1 (k%1000000)

-- Integer representation of the rounded absolute height after the
-- last fractional probe. It includes the integer nudge but no wrap.
def projected (r h : Int) (x : Scalar) :=
  let n := x.floor.toNat
  let k := (r-1+n)*1000000+h
  let rem := x-int n
  if 0 < rem.units then nudge (Phase.digits (decode k+rem)) else k

private theorem remaining (x : Scalar) (size : 0 ≤ x.floor ∧ x.floor ≤ 40) :
    (x-int x.floor.toNat).units ≤ (1:Scalar).units := by
  have exact : (x.floor.toNat:Int) = x.units/(scale:Int) := Int.toNat_of_nonneg size.1
  have cast := Int.toNat_of_nonneg size.1
  change (round (x.units-(int x.floor.toNat).units) 1).units ≤ _
  rw [integral _ (by omega) (by omega)]
  apply Int.le_trans _ (by decide : (round scale 1).units ≤ (1:Scalar).units)
  apply ordered _ (by decide)
  simp only [scale,Nat.reducePow] at exact ⊢;omega

private theorem decoded {r : Int} (range : -100 ≤ r ∧ r ≤ 100)
    (phase : 1 ≤ h ∧ h < 1000000) :
    Micro.Near (decode (r*1000000+h)) (r*1000000+h) := by
  have g := Micro.Near.unscale (r+1) h (by omega) (by omega) (by omega) phase.2
  rw [show max 1 h = h by omega,show r+1-1 = r by omega] at g
  change Micro.Near (settle (r*1000000+h)) _ at g
  rwa [(interior range phase).1] at g

private theorem projected_bounds (r : Int) (row : -2 ≤ r ∧ r ≤ 41)
    (phase : 1 ≤ h ∧ h < 1000000) (size : 1 ≤ x.floor ∧ x.floor ≤ 40) :
    let k := (r-1+x.floor.toNat)*1000000+h
    k ≤ projected r h x ∧ projected r h x ≤ k+1000000 := by
  let k := (r-1+x.floor.toNat)*1000000+h
  let rem := x-int x.floor.toNat
  change k ≤ (if 0 < rem.units then nudge (Phase.digits (decode k+rem)) else k) ∧
    (if 0 < rem.units then nudge (Phase.digits (decode k+rem)) else k) ≤ k+1000000
  split
  · rename_i pos
    have cast := Int.toNat_of_nonneg (show 0 ≤ x.floor by omega)
    have p : Micro.Near (decode k) k := decoded (by omega) phase
    have zero : Micro.Step 0 0 0 41000000 := by unfold Micro.Step;decide
    have one : Micro.Step 1 1000000 1000000 41000000 := by unfold Micro.Step;decide
    have cap : -250000000 ≤ k ∧ k ≤ 250000000 := by dsimp only [k];omega
    obtain ⟨a,l,u,lo⟩ := p.quantize cap.1 cap.2 zero
    obtain ⟨b,low,up,hi⟩ := p.quantize cap.1 cap.2 one
    have left : Phase.digits (decode k+0) ≤ Phase.digits (decode k+rem) :=
      quantize_le (ordered (Int.add_le_add_left (by rw [unit_zero];omega) _) (by decide))
    have right : Phase.digits (decode k+rem) ≤ Phase.digits (decode k+1) :=
      quantize_le (ordered (Int.add_le_add_left (remaining x (by omega)) _) (by decide))
    unfold Phase.digits at left right
    rw [lo] at left;rw [hi] at right
    have off : k%1000000 = h := by dsimp only [k];omega
    unfold nudge Phase.digits;omega
  · omega

private theorem monotone (r : Int) (row : -2 ≤ r ∧ r ≤ 41)
    (phase : 1 ≤ i ∧ i ≤ h ∧ h < 1000000) (size : 1 ≤ x.floor.toNat ∧ x.floor.toNat ≤ 40)
    (same : x.floor = z.floor) (faster : x ≤ z) : projected r i x ≤ projected r h z := by
  let k := (r-1+x.floor.toNat)*1000000+i
  let j := (r-1+x.floor.toNat)*1000000+h
  let a := x-int x.floor.toNat
  let b := z-int x.floor.toNat
  have le : (decode k).units ≤ (decode j).units := by
    change (round ((int k).units*scale) (1000000:Scalar).units.natAbs).units ≤
      (round ((int j).units*scale) (1000000:Scalar).units.natAbs).units
    rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega),
      integral _ (by dsimp only [j];omega) (by dsimp only [j];omega)]
    apply ordered _ (by decide);simp only [scale,k,j,Nat.reducePow];omega
  have up : a.units ≤ b.units := ordered (Int.sub_le_sub_right faster _) (by decide)
  unfold projected;rw [←same]
  change (if 0 < a.units then nudge (Phase.digits (decode k+a)) else k) ≤
    (if 0 < b.units then nudge (Phase.digits (decode j+b)) else j)
  split
  · rename_i pos
    rw [if_pos (show 0 < b.units by omega)]
    have close : Phase.digits (decode k+a) ≤ Phase.digits (decode j+b) :=
      quantize_le (ordered (Int.add_le_add le up) (by decide))
    unfold nudge;omega
  split
  · rename_i pos
    have base : Phase.digits (decode j+0) = j := by
      have raw : Micro.Near (decode j) j := decoded (by omega) (by omega)
      have zero : Micro.Step 0 0 0 41000000 := by unfold Micro.Step;decide
      obtain ⟨v,l,u,eq⟩ := raw.quantize (by dsimp only [j];omega) (by dsimp only [j];omega) zero
      unfold Phase.digits;rw [eq];omega
    have move : Phase.digits (decode j+0) ≤ Phase.digits (decode j+b) :=
      quantize_le (ordered (Int.add_le_add_left (by rw [unit_zero];omega) _) (by decide))
    rw [base] at move;unfold nudge;dsimp only [j,k] at move ⊢;omega
  · dsimp only [j,k];omega

private theorem encoded {u : Int} (grid : Grid b) (p : Micro.Near b.y u) :
    (b.pose.row-1)*1000000+cell b = u := by
  have a := grid.exact.tight
  have z := p.tight
  simp only [Micro.pad,Bool.false_eq_true,if_false,Micro.fine,scale,Nat.reducePow] at a z;omega

private theorem measured (grid : Grid c) (range : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41)
    (size : 1 ≤ x.floor.toNat ∧ x.floor.toNat ≤ 40) (pos : 0 ≤ x.floor)
    (result : c.y = trip b.y x)
    (whole : batch b.y x.floor.toNat = decode ((b.pose.row-1+x.floor.toNat)*1000000+cell b)) :
    (c.pose.row-1)*1000000+cell c = projected b.pose.row (cell b) x := by
  let r := b.pose.row-1+x.floor.toNat
  let k := r*1000000+cell b
  have phase := cell_range b
  have good : Inside (decode k) (r+1) :=
    (interior (r:=r) (by dsimp only [r];omega) phase).2
  unfold trip at result;dsimp only at result
  rw [whole] at result
  apply encoded grid
  rw [result]
  unfold projected;dsimp only;split
  · rename_i nonzero
    let v := Phase.digits (decode k+(x-int x.floor.toNat))
    have le := remaining x (by have := Int.toNat_of_nonneg pos;omega)
    rw [unit_one] at le
    have left : Phase.digits (int (-100)) ≤ v := by
      apply quantize_le
      apply Int.le_trans (by decide : (int (-100)).units ≤ (round (-(100*(scale:Int))) 1).units)
      apply ordered _ (by decide)
      have a := good.lo
      simp only [r,scale,Nat.reducePow] at a ⊢;omega
    have right : v ≤ Phase.digits 100 := by
      apply quantize_le
      apply Int.le_trans _ (by decide : (round (100*(scale:Int)) 1).units ≤ (100:Scalar).units)
      apply ordered _ (by decide)
      have a := good.hi
      simp only [r,scale,Nat.reducePow] at a le ⊢;omega
    rw [show Phase.digits (int (-100)) = -100000000 by decide] at left
    rw [show Phase.digits 100 = 100000000 by decide] at right
    have near := Micro.Near.unscale (v/1000000+1) (v%1000000) (by omega) (by omega) (by omega) (by omega)
    rw [show v/1000000+1-1 = v/1000000 by omega,
      show v/1000000*1000000+v%1000000 = v by omega] at near
    exact near
  · exact decoded (by omega) phase

private theorem free_trip (v : Reach.Valid w s.body) (hit : fallStep w s.body 1 = some c)
    (down : rows s.body c = 1) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale) :
    (gravity w s d).body.y = trip s.body.y (distance w s d) := by
  have steps : BoundaryFlight.steps w s.body c = Timed.clearance w 41 s.body.pose := by
    unfold rows at down
    simp only [BoundaryFlight.steps,down,Int.sub_add_cancel,Int.toNat_ofNat]
  have lim := room _ v.free
  have enough : ¬int (Timed.clearance w 41 s.body.pose) < distance w s d := by
    change ¬(int _).units < _;rw [integral _ (by omega) (by omega)];exact Int.not_lt.mpr fit
  rw [BoundaryFlight.first_wait v hit on' legal,steps]
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  split <;> exact free w t _ _ _ one enough

-- The first normalization is exact even for a raw half-cell tie.
theorem aligned_height (v : Reach.Valid w s.body) (single : Aligned w s.body)
    (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (grid : Grid (gravity w s d).body) (kind : (gravity w s d).body.pose.piece = s.body.pose.piece) :
    let q := gravity w s d
    (s.body.pose.row-1+rows s.body q.body)*1000000+cell q.body =
      projected s.body.pose.row (cell s.body) (distance w s d) := by
  let x := distance w s d
  have lo : (scale:Int) ≤ x.units := by rw [←unit_one];exact one
  have lim := room _ v.free
  have space : 0 < Timed.clearance w 41 s.body.pose := by
    change x.units ≤ _ at fit
    simp only [scale,Nat.reducePow] at fit lo;omega
  have air : grounded w.board s.body.pose = false := by
    cases hit : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos hit] at space;omega
  obtain ⟨c,hit,moved⟩ := single air
  have endAt := free_trip v hit moved on' legal one fit
  have bounds : 1 ≤ x.floor ∧ x.floor ≤ 40 := by
    change x.units ≤ _ at fit
    change 1 ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) ≤ 40
    simp only [scale,Nat.reducePow] at lo fit ⊢;omega
  have size : 1 ≤ x.floor.toNat ∧ x.floor.toNat ≤ 40 := by
    have := Int.toNat_of_nonneg (show 0 ≤ x.floor by omega);omega
  have range : -2 ≤ s.body.pose.row ∧ s.body.pose.row ≤ 41 := by
    have := clear_y _ _ v.free;simp only [Pose.row,Kind.origin];split <;> omega
  have cost := measured grid range size (by omega) endAt (whole_row v hit moved size)
  have diff : s.body.pose.row-1+rows s.body (gravity w s d).body = (gravity w s d).body.pose.row-1 := by
    simp only [rows,Pose.row,kind];omega
  dsimp only;rw [diff];exact cost

theorem exact_height (a : Active w s.body) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (grid : Grid (gravity w s d).body) (kind : (gravity w s d).body.pose.piece = s.body.pose.piece) :
    let q := gravity w s d
    (s.body.pose.row-1+rows s.body q.body)*1000000+cell q.body =
      projected s.body.pose.row (cell s.body) (distance w s d) :=
  aligned_height (Reach.restored a.1 (Window.cell a.good).2.1) (aligned a) on' legal one fit grid kind

-- The coast opening probe is computed on the real absolute row. At
-- cell one allow the integer nudge as well as rounding to cell one.
def lower_sample (r h : Int) (x : Scalar) :=
  let base := int (r-1)
  let normal := trip (base+decode (max 1 h)) x-base
  let nudged := trip base x-base
  if h ≤ 1 ∧ nudged < normal then nudged else normal

private theorem trip_same {a b : Scalar} (one : 1 ≤ x)
    (equal : Phase.digits (a+1) = Phase.digits (b+1)) : trip a x = trip b x := by
  have first : advanceY a 1 = advanceY b 1 := congrArg settle equal
  have pos : 1 ≤ x.floor := by
    change (1:Scalar).units ≤ x.units at one;rw [unit_one] at one
    change 1 ≤ x.units/(scale:Int);simp only [scale,Nat.reducePow] at one ⊢;omega
  have long : x.floor.toNat ≠ 0 := by have := Int.toNat_of_nonneg (show 0 ≤ x.floor by omega);omega
  have same : batch a x.floor.toNat = batch b x.floor.toNat := by
    cases length : x.floor.toNat with
    | zero => contradiction
    | succ n => cases n <;> simp only [batch,first]
  unfold trip;dsimp only;rw [same]

private theorem normalized_digits {r h : Int} (range : -2 ≤ r ∧ r ≤ 41)
    (phase : 1 ≤ h ∧ h < 1000000) :
    Phase.digits (int (r-1)+decode h+1) = r*1000000+h ∧
    Phase.digits (int (r-1)+1) = r*1000000 := by
  have inside := decoded (r:=0) (by decide) phase
  simp only [Int.zero_mul,Int.zero_add] at inside
  have shift := inside.translate (by omega) (by omega) (r-1) (by omega) (by omega)
  have comm : int (r-1)+decode h = decode h+int (r-1) := by
    change round (_+_) 1 = round (_+_) 1;rw [Int.add_comm]
  have integer : Micro.Near (int (r-1)) ((r-1)*1000000) := by
    unfold Micro.Near;rw [integral _ (by omega) (by omega)]
    simp [Micro.pad,Micro.fine,scale];omega
  have step : Micro.Step 1 1000000 1000000 41000000 := by unfold Micro.Step;decide
  obtain ⟨_,_,_,normal⟩ := shift.quantize (by omega) (by omega) step
  obtain ⟨_,_,_,whole⟩ := integer.quantize (by omega) (by omega) step
  rw [comm];unfold Phase.digits;omega

-- The first whole probe normalizes an off-grid restore before the
-- fractional addition. No regularity margin is required for this tie.
theorem lower_sample_le (v : Reach.Valid w s.body) (single : Aligned w s.body)
    (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale) :
    lower_sample s.body.pose.row (cell s.body) (distance w s d) ≤
      (gravity w s d).body.y-int (s.body.pose.row-1) := by
  have lo : (scale:Int) ≤ (distance w s d).units := by rw [←unit_one];exact one
  have air : grounded w.board s.body.pose = false := by
    cases ground : grounded w.board s.body.pose
    · rfl
    · rw [Timed.clearance,if_pos ground,Int.ofNat_zero,Int.zero_mul] at fit
      exact False.elim (Int.not_le.mpr (by decide : 0 < (scale:Int)) (Int.le_trans lo fit))
  obtain ⟨c,hit,down⟩ := single air
  have endAt := free_trip v hit down on' legal one fit
  unfold rows at down
  obtain ⟨_,raw,interior,_,kind⟩ := Reach.normalized v.band (by decide) (by decide) hit
  have real := interior.cell.2.1
  rw [raw,(BoundaryFlight.projection v 1 (by decide) (by decide)).1] at real
  have row : c.pose.row = s.body.pose.row+1 := by simp only [Pose.row,kind];omega
  let k := Phase.digits (s.body.y+1)
  change k/1000000+1 = c.pose.row at real
  have eq : cell s.body = max 1 (k%1000000) := rfl
  have range : -2 ≤ s.body.pose.row ∧ s.body.pose.row ≤ 41 := by
    have := clear_y _ _ v.free;simp only [Pose.row,Kind.origin];split <;> omega
  obtain ⟨normal,nudge⟩ := normalized_digits range (cell_range s.body)
  rw [endAt,lower_sample];dsimp only
  rw [show max 1 (cell s.body) = cell s.body by omega]
  by_cases rawZero : k = s.body.pose.row*1000000
  · rw [trip_same one (show Phase.digits (s.body.y+1) =
      Phase.digits (int (s.body.pose.row-1)+1) from rawZero.trans nudge.symm)]
    split
    · exact Int.le_refl _
    · rename_i miss
      exact Int.not_lt.mp (fun lt => miss ⟨by omega,lt⟩)
  · have actual : k = s.body.pose.row*1000000+cell s.body := by omega
    rw [trip_same one (show Phase.digits (s.body.y+1) =
      Phase.digits (int (s.body.pose.row-1)+decode (cell s.body)+1) from actual.trans normal.symm)]
    split
    · rename_i wins;exact Int.le_of_lt wins.2
    · exact Int.le_refl _

-- Use the same launch row, but increase either the cell or the speed,
-- even across a whole-row boundary. This gives upper and lower samples.
theorem ordered_height (a : Active w b) (one : 1 ≤ x) (phase : 1 ≤ i ∧ i ≤ h ∧ h < 1000000)
    (small : z.floor ≤ 40) (faster : x ≤ z) :
    projected b.pose.row i x ≤ projected b.pose.row h z := by
  have range : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41 := by
    have := clear_y _ _ a.1;simp only [Pose.row,Kind.origin];split <;> omega
  have bounds : 1 ≤ x.floor ∧ x.floor ≤ z.floor := by
    change (1:Scalar).units ≤ x.units at one;rw [unit_one] at one
    change x.units ≤ z.units at faster
    change 1 ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) ≤ z.units/(scale:Int)
    simp only [scale,Nat.reducePow] at one ⊢;omega
  have cx := Int.toNat_of_nonneg (show 0 ≤ x.floor by omega)
  have cz := Int.toNat_of_nonneg (show 0 ≤ z.floor by omega)
  by_cases same : x.floor = z.floor
  · exact monotone _ range phase (by omega) same faster
  have left := (projected_bounds _ range (h:=i) (by omega) (x:=x) (by omega)).2
  have right := (projected_bounds _ range (h:=h) (by omega) (x:=z) (by omega)).1
  omega

theorem project (a : Active w s.body) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (upper : cell s.body ≤ h) (small : h < 1000000)
    (smallSpeed : z.floor ≤ 40) (faster : distance w s d ≤ z)
    (grid : Grid (gravity w s d).body) (kind : (gravity w s d).body.pose.piece = s.body.pose.piece) :
    let q := gravity w s d
    (s.body.pose.row-1+rows s.body q.body)*1000000+cell q.body ≤ projected s.body.pose.row h z := by
  dsimp only;rw [exact_height a on' legal one fit grid kind]
  exact ordered_height a one ⟨(cell_range _).1,upper,small⟩ smallSpeed faster

-- A flight can spend one *less* microcell than the nominal number
-- of rows and still cross them: every first whole probe normalizes
-- even the smallest raw phase to at least cell one.
theorem compensate (fly : OrbitEntry.Flight w b c x) (count : Int)
    (close : (count*100000000000-149994)*scale ≤ 100000000000*x.units) :
    count ≤ rows b c := by
  obtain ⟨_,_,k,l,_,rem⟩ := fly
  have span := cell_range b
  dsimp only at rem
  simp only [sharp,scale,Nat.reducePow] at close l;omega

private theorem distance_bound (fly : OrbitEntry.Flight w b c x) (clear : Nat)
    (fits : rows b c ≤ (clear:Int)) (floor : rows b c = (clear:Int) → grounded w.board c.pose) :
    x.units ≤ (clear:Int)*scale := by
  by_cases eq : rows b c = (clear:Int)
  · rw [←eq];exact fly.2.1 (floor eq)
  obtain ⟨_,_,k,l,_,rem⟩ := fly
  have span := cell_range b
  dsimp only at rem
  simp only [sharp,scale,Nat.reducePow] at l ⊢;omega

-- Remainders accumulate only on the unsaturated part of a tape.
-- This accepts the maximum ceil-divided gain for any superset of
-- its possible wait lengths, recomputed after a gravity increment.
def Gain (x : Scalar) (amount : Int) :=
  ∃ j : Int, j*50000 ≤ sharp x.units ∧ -sharp (-x.units) ≤ j*50000+amount

theorem gain (fly : OrbitEntry.Flight w b c x) (amount : Int) (step : Gain x amount) :
    offset (cell c) ≤ min 49999 (offset (cell b)+amount) := by
  obtain ⟨_,_,k,l,u,rem⟩ := fly
  obtain ⟨j,lo,hi⟩ := step
  dsimp only at rem;unfold offset;omega

def young (root : State) :=
  if root.body.turns.val = 63 then 0
  else (signed root.body.pose.y-signed root.body.low).toNat + 2*(62-root.body.turns.val)

def Lift (root s : State) :=
  s.body.turns.val < 63 →
  signed s.body.pose.y+here s+2*(root.body.turns.val:Int) ≤
    signed root.body.pose.y+here root+2*(s.body.turns.val:Int)

theorem unsaturated (lift : Lift root s) (slow : s.body.turns.val < 63)
    (inherited : root.body.turns.val ≤ s.body.turns.val)
    (above : signed root.body.low ≤ signed q.body.pose.y)
    (fall : (n:Int) ≤ rows s.body q.body) :
    here s+n ≤ here root+young root := by
  have h := lift slow
  unfold rows at fall
  unfold young;rw [if_neg (by omega)]
  by_cases pos : 0 ≤ signed root.body.pose.y-signed root.body.low
  · have := Int.toNat_of_nonneg pos;omega
  · omega

private theorem shift_down (a : Active w s.body) (dx : Int) :
    signed (shift w s dx).body.pose.y ≤ signed s.body.pose.y := by
  unfold shift;dsimp only;split
  · exact Int.le_refl _
  rename_i free
  let b := {s.body.moved with spin:=Spin.plain,pose:=s.body.pose.move dx 0}
  have v : Reach.Valid w b := Reach.restored (Bool.eq_false_iff.mpr free)
    (by simp only [b,Body.moved,row_side];exact (Window.cell a.good).2.1)
  have eq : b.pose.y = s.body.pose.y := by simp [b,Pose.move,Pose.make,restore_coord]
  have down := (slam_course v 41).2.down.1
  rw [eq] at down
  change signed (if w.instant s then slam w 41 b else b).resetDelay.pose.y ≤ _
  rw [(after_delay _).1];split
  · exact down
  · rw [eq];exact Int.le_refl _

private theorem lift_tap {k : Bool} (a : Active w s.body) (lift : Lift root s)
    (move : Move w s q 0 k) (stamp : here q = here s)
    (turns : s.body.turns.val ≤ q.body.turns.val) : Lift root q := by
  intro cool
  have before := lift (by omega)
  have bound : signed q.body.pose.y+2*(s.body.turns.val:Int) ≤
      signed s.body.pose.y+2*(q.body.turns.val:Int) := by
    cases move with
    | flags _ body _ _ => rw [body];omega
    | side dx _ => have h := shift_down a dx;omega
    | twist r p i _ ok =>
      have up := (Reach.tests a.1 ok).2.2.2
      dsimp only at up
      have turn : (s.body.turn w p i).turns.val = min 63 (s.body.turns.val+1) ∧
          (s.body.turn w p i).pose = p := by
        simp only [Body.turn,Body.resetDelay,cap];split <;> exact ⟨rfl,rfl⟩
      dsimp only at cool ⊢
      rw [turn.2,turn.1];rw [turn.1] at cool
      split at up <;> omega
  omega

private def rise (g : Scalar) : Nat → Scalar
  | 0 => g
  | n+1 => rise g n+increment

-- Time is in absolute beats. The wait ending on a boundary still
-- launches at the old rate. A later departure sees the increment.
def rateAt (root : State) (t : Nat) := rise root.gravity (t/10-max (here root/10) 7200)

theorem advance_rate (on' : s.done = false) (legal : legalCut s d)
    (past : here root ≤ here s) (rate : s.gravity = rateAt root (here s)) :
    let q := gravity w s d
    q.gravity = rateAt root (here q) := by
  have cap := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  dsimp only;unfold rateAt here at *
  rw [gravity_clock _ _ _ on' legal,gravity,if_neg (by simp [on',legal])]
  dsimp only;split
  · rename_i update
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,endTick] at update cap ⊢
    rw [show (s.now.val/5+d.val+1)*5/5/10-max (root.now.val/5/10) 7200 =
      (s.now.val/5/10-max (root.now.val/5/10) 7200)+1 by omega,rise,rate]
  · rename_i update
    rw [(Timed.fixed_clock ..).1]
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,endTick] at update cap ⊢
    rw [show (s.now.val/5+d.val+1)*5/5/10-max (root.now.val/5/10) 7200 =
      s.now.val/5/10-max (root.now.val/5/10) 7200 by omega]
    exact rate

-- Row sets are over absolute launch rows (origin minus signed y).
-- The graph supplies these local inclusions and its minimum-turn
-- labels, not a claim about the time or phase of a reached state.
structure Graph (w : World) (root : State) (m : Nat) (wanted : Spatial.Signature → Prop) where
  vertex : Target → Prop
  inside : Target → Prop
  charge : Target → Nat
  launches : Nat → Int → Prop
  exits : Int → Prop
  source : vertex root.target ∧ ¬inside root.target ∧ charge root.target ≤ root.body.turns.val
  high : ∀ z, vertex z → signed root.body.low ≤ signed z.pose.y ∧ Timed.clearance w 41 z.pose ≤ 38
  goal : ∀ z : Target, wanted z.key → inside z
  launch : ∀ z n, vertex z → ¬inside z → 1 ≤ n → n ≤ 10 →
    n*m < Timed.clearance w 41 z.pose → launches n z.pose.row
  edge : ∀ (s : State) (a : Action), Active w s.body → s.done = false → s.held →
    s.body.low = root.body.low → s.body.resets.val = 15 → vertex s.target → ¬inside s.target →
    max (charge s.target) root.body.turns.val ≤ s.body.turns.val →
    let q := (motion w).step s a
    (q.done = false → vertex q.target ∧ charge q.target ≤ q.body.turns.val) ∧
    (∀ d, a = .wait d → q.done = false →
      rows s.body q.body ≤ (Timed.clearance w 41 s.body.pose:Int) ∧
      (rows s.body q.body = (Timed.clearance w 41 s.body.pose:Int) → grounded w.board q.body.pose)) ∧
    (inside q.target →
      (∃ d, a = .wait d) ∧ grounded w.board q.body.pose ∧
      rows s.body q.body ≤ 2*(m:Int) ∧ ¬wanted q.target.key ∧
      int m < minimum root.gravity (max (charge s.target) root.body.turns.val) ∧
      (rows s.body q.body = (m:Int)+1 → exits s.body.pose.row))

variable {wanted : Spatial.Signature → Prop} {graph : Graph w root m wanted}

-- The clock argument is an absolute beat, not an index into the
-- current frame. `gain` may be shared over a frame, or tightened per
-- start beat. In the near-whole branch no residue table is needed.
structure Table where
  last : Nat
  peak : Nat → Int
  radial : Nat → Int
  gain : Nat → Int
  slow : Bool

def top (w : World) (s : State) (d : Fin 10) :=
  distance w {s with soft:=false,body:={s.body with turns:=63}} d

def time (root s : State) (t : Table) :=
  s.now.val%5 = 0 ∧ here root ≤ here s ∧ here s ≤ t.last ∧ s.gravity = rateAt root (here s)

def ready (root s : State) (t : Table) (d : Fin 10) :=
  time root s t ∧ legalCut s d ∧ here s+(d.val+1) ≤ t.last

def advance (r h : Int) (x : Scalar) (n : Nat) :=
  projected r h x-(r-1+(n:Int))*1000000

-- Two ways to certify the nominal row count. At a borderline value
-- of the padded probe, a lower velocity sampled at cell one can
-- settle the question on this particular absolute row.
def Complete (r : Int) (x : Scalar) (n : Nat) :=
  ((n:Int)*100000000000-149994)*scale ≤ 100000000000*x.units ∨
  ∃ y, 1 ≤ y ∧ y ≤ x ∧ 0 ≤ advance r 1 y n

-- The .00004 microcell difference between the runtime 1.4999 test
-- and Complete is available for the sampled velocity calculation.
theorem complete_probe (r : Int) (p : Scalar) (beats : Nat)
    (guard : 10000000000*((n:Int)*scale-(beats:Int)*p.units) ≤ 14999*(scale:Int))
    (sample : 100000000000*((beats:Int)*p.units-x.units) ≤ 4*(scale:Int)) :
    Complete r x n := by
  left;simp only [scale,Nat.reducePow] at guard sample ⊢;omega

def Choice (root : State) (h : Int) :=
  h = OrbitEntry.lower root.body ∨ h = upper root.body ∨ (root.body.total.val ≤ 30 ∧ h = 100000)

-- The optional initial scan checks each normalized raw endpoint and
-- the kick restart at each unsaturated charge. The final cell, not
-- the maximum unwrapped height, is compared with the first bound.
def Opening (w : World) (root s : State) (d : Fin 10) (t : Table) :=
  here s = here root ∧ d.val = 0 ∧ ∀ h, Choice root h →
    projected s.body.pose.row h (distance w s d)%1000000 ≤ t.peak (here s+(d.val+1))

-- Only local numerical conditions. The slow allowance and the
-- alternative near-whole test need only be supplied for waits which
-- do not probe past the entire ray.
structure Prices (w : World) (root s : State) (d : Fin 10) (m charge : Nat) (t : Table) : Prop where
  one : 1 ≤ distance w s d
  fit : Aperture.Sample w s d
  progress : ((d.val+1:Int)*100000000000-149994)*scale ≤ 100000000000*(distance w s d).units
  soft : s.soft → 39*(scale:Int) ≤ (distance w s d).units
  ceiling : s.soft = false → distance w s d ≤ top w s d ∧ (top w s d).floor ≤ 40
  single : s.soft = false → d.val = 0 →
    -sharp (-(distance w s d).units) ≤ ((m:Int)+1)*1000000
  entrance : int m < minimum root.gravity charge →
    (if d.val = 0 then (m:Int) else 2*(m:Int))*scale < (distance w s d).units
  allowance : s.soft = false → (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale →
    (s.body.turns.val < 63 → here s+(d.val+1) ≤ here root+young root) →
    if t.slow ∧ s.body.turns.val < 63 then
      Gain (distance w s d) ((d.val+1:Int)*t.gain (here s))
    else Complete s.body.pose.row (distance w s d) ((d.val+1)*m)

def first (root : State) :=
  if root.body.total.val ≤ 30 then max (upper root.body) 100000 else upper root.body

def seed (root : State) :=
  if OrbitEntry.lower root.body/50000 = upper root.body/50000 then offset (upper root.body) else 49999

-- Pointwise certificate for the max recurrence over the legal cuts.
-- No hypothesis refers to a reachable value of the phase or to a
-- first entrance time. An overestimate at any cell is permitted.
structure Rates (graph : Graph w root m wanted) (t : Table) : Prop where
  gravity : ∀ s, time root s t → 0 ≤ s.gravity.units
  peak : ∀ u, here root ≤ u → u ≤ t.last → first root ≤ t.peak u ∧ t.peak u < 1000000
  reserve : ∀ u, here root ≤ u → u ≤ t.last → u ≤ here root+young root → seed root ≤ t.radial u
  prices : ∀ s d, ready root s t d → graph.vertex s.target → ¬graph.inside s.target →
    max (graph.charge s.target) root.body.turns.val ≤ s.body.turns.val →
    Prices w root s d m (max (graph.charge s.target) root.body.turns.val) t
  coast : ∀ s d, ready root s t d → t.peak (here s) ≤ t.peak (here s+(d.val+1))
  slow : ∀ s d, ready root s t d → t.slow → here s+(d.val+1) ≤ here root+young root →
    graph.vertex s.target → ¬graph.inside s.target →
    max (graph.charge s.target) root.body.turns.val ≤ s.body.turns.val → s.body.turns.val < 63 →
    s.soft = false → (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale →
    min 49999 (t.radial (here s)+(d.val+1:Int)*t.gain (here s)) ≤ t.radial (here s+(d.val+1)) ∧
    (950000+t.radial (here s+(d.val+1)) ≤ t.peak (here s+(d.val+1)) ∨ Opening w root s d t)

-- The ordinary certificate still checks every launch, unchanged.
structure Schedule (graph : Graph w root m wanted) (t : Table) extends Rates graph t : Prop where
  fast : ∀ s d r, ready root s t d → graph.launches (d.val+1) r →
    min 999999 (advance r (t.peak (here s)) (top w s d) ((d.val+1)*m)) ≤ t.peak (here s+(d.val+1))

-- A local certificate for the queue used to mark fed_late. Include
-- the opening pose, every positive descent from a low label, and
-- every sufficiently deep one even from a saturated label. Propagate
-- through the tap closure. A row bit must be clear if *any* candidate
-- with enough clearance on that row belongs to the closure.
structure Feeder (graph : Graph w root m wanted) where
  width : Nat
  seen : Target → Prop
  late : Int → Prop
  tie : OrbitFeeder.Tie root.gravity m width
  source : seen root.target
  seed : ∀ z n, graph.vertex z → 0 < n → n ≤ Timed.clearance w 41 z.pose →
    (max (graph.charge z) root.body.turns.val < 63 ∨ width*m ≤ n) → seen (row z n)
  tap : ∀ s q k, Active w s.body → s.gravity ≤ root.gravity → graph.vertex s.target →
    seen s.target → Move w s q 0 k → seen q.target
  clear : ∀ z, graph.vertex z → seen z → width*m < Timed.clearance w 41 z.pose → ¬late z.pose.row

def Omitted (graph : Graph w root m wanted) (t : Table) (s : State) (d : Fin 10) (r : Int) :=
  ∃ f : Feeder graph, d.val+1 = f.width ∧ f.late r ∧ s.gravity = root.gravity ∧
    (here s = here root ∨ t.peak (here s-1) < t.peak (here s))

-- The alternative to checking a row numerically needs the actual
-- closure, unchanged rate and a strictly rising preceding bound.
structure Filtered (graph : Graph w root m wanted) (t : Table) extends Rates graph t : Prop where
  fast : ∀ s d r, ready root s t d → graph.launches (d.val+1) r →
    min 999999 (advance r (t.peak (here s)) (top w s d) ((d.val+1)*m)) ≤ t.peak (here s+(d.val+1)) ∨
    Omitted graph t s d r

private theorem Schedule.filtered {t : Table} (plan : Schedule graph t) : Filtered graph t :=
  ⟨plan.toRates,fun s d r a b => Or.inl (plan.fast s d r a b)⟩

variable {t : Table}

-- The same shifted raw input can round to different neighboring
-- cells on different rows. A kick reset never uses that old phase.
def RawOrGrid (root : State) (b : Body) :=
  Raw root.body.y root.body.pose.row b.y b.pose.row ∨ Grid b

private theorem raw_bound (reg : Regular root.body) (free : blocked w.board root.body.pose = false)
    (raw : Raw root.body.y root.body.pose.row b.y b.pose.row) :
    cell b ≤ first root ∧ offset (cell b) ≤ seed root ∧ Choice root (cell b) := by
  have br : cell b = trial root.body (frac 4999 10000) ∨ cell b = trial root.body (frac 5001 10000) :=
    bracket reg free _ _ raw
  have span := cell_range b
  have alt : cell b = OrbitEntry.lower root.body ∨ cell b = upper root.body := by
    unfold OrbitEntry.lower upper;omega
  have le : OrbitEntry.lower root.body ≤ upper root.body := by
    let y := (root.body.y-int (root.body.pose.row-1))*1000000
    have ord : (y+frac 4999 10000).units ≤ (y+frac 5001 10000).units :=
      ordered (Int.add_le_add_left (by decide) y.units) (by decide)
    change min 999999 (max 1 ((y+frac 4999 10000).units/(scale:Int))) ≤
      min 999999 (max 1 ((y+frac 5001 10000).units/(scale:Int)))
    simp only [scale,Nat.reducePow];omega
  refine ⟨?_,?_,alt.imp_right Or.inl⟩
  · unfold first;split <;> omega
  · unfold seed offset;split <;> omega

structure Initial (w : World) (root : State) : Prop where
  ready : Carry.Ready w root
  regular : Regular root.body
  held : root.held
  cap : root.body.resets.val = 15
  live : root.done = false
  aligned : root.now.val%5 = 0

-- Complement of the feeder closure. An unseen vertex remembers the
-- previous *absolute* beat, even across a frame boundary. In particular
-- it cannot be reached entirely by taps at the opening stamp.
private def Lag (graph : Graph w root m wanted) (t : Table) (s : State) :=
  ∀ f : Feeder graph, ¬f.seen s.target → s.gravity ≤ root.gravity →
    here root < here s ∧ s.body.turns.val = 63 ∧ cell s.body ≤ t.peak (here s-1)

private structure At (graph : Graph w root m wanted) (t : Table) (s : State) : Prop where
  active : Active w s.body
  live : s.done = false
  held : s.held
  time : OrbitSchedule.time root s t
  vertex : graph.vertex s.target
  outside : ¬graph.inside s.target
  low : s.body.low = root.body.low
  cap : s.body.resets.val = 15
  charge : max (graph.charge s.target) root.body.turns.val ≤ s.body.turns.val
  total : root.body.total.val ≤ s.body.total.val
  lift : Lift root s
  grid : RawOrGrid root s.body
  high : cell s.body ≤ t.peak (here s)
  phase : t.slow → s.body.turns.val < 63 → offset (cell s.body) ≤ t.radial (here s)
  opening : here s = here root → Choice root (cell s.body)
  lag : Lag graph t s

private theorem start_here (start : Initial w root) (plan : Filtered graph t) (limit : here root ≤ t.last) :
    At graph t root := by
  have bound := raw_bound (b:=root.body) start.regular start.ready.valid.free .start
  refine ⟨regular_active start.ready.valid.free start.regular,start.live,start.held,
    ⟨start.aligned,Nat.le_refl _,limit,?_⟩,graph.source.1,graph.source.2.1,rfl,start.cap,?_,
    Nat.le_refl _,fun _ => Int.le_refl _,Or.inl .start,?_,?_,fun _ => bound.2.2,
    fun f unseen _ => False.elim (unseen f.source)⟩
  · unfold rateAt;rw [show here root/10-max (here root/10) 7200 = 0 by omega];rfl
  · have := graph.source.2.2;omega
  · exact Int.le_trans bound.1 (plan.peak _ (Nat.le_refl _) limit).1
  · exact fun _ _ => Int.le_trans bound.2.1 (plan.reserve _ (Nat.le_refl _) limit (by omega))

-- Carry the two budgets separately: as soon as the launch count
-- saturates, all later positive steps use the absolute-row recurrence.
private def Credit (root s : State) (t : Table) :=
  Lift root s ∧ RawOrGrid root s.body ∧ cell s.body ≤ t.peak (here s) ∧
    (t.slow → s.body.turns.val < 63 → offset (cell s.body) ≤ t.radial (here s)) ∧
    (here s = here root → Choice root (cell s.body))

private theorem tap_credit {k : Bool} (start : Initial w root) (plan : Filtered graph t)
    (src : At graph t s) (stamp : here q = here s) (turns : s.body.turns.val ≤ q.body.turns.val)
    (move : Move w s q 0 k) (step : Aperture.Motion w 2000000 s q 0 k)
    (same : q.gravity = s.gravity) : Credit root q t ∧ Lag graph t q := by
  have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
  have hi := (plan.peak _ src.time.2.1 src.time.2.2.1).1
  have room : s.body.turns.val < 63 → seed root ≤ t.radial (here s) := by
    intro cool
    have h := src.charge
    have low : signed root.body.low ≤ signed s.body.pose.y := (graph.high _ src.vertex).1
    apply plan.reserve _ src.time.2.1 src.time.2.2.1
    exact unsaturated (q:=s) (n:=0) src.lift cool (by omega) low (by unfold rows;omega)
  have lag (phase : cell q.body ≤ first root ∨ cell q.body = cell s.body) : Lag graph t q := by
    intro f unseen early
    have rate : s.gravity ≤ root.gravity := by rwa [←same]
    have outside : ¬f.seen s.target := fun h => unseen (f.tap s q k src.active rate src.vertex h move)
    obtain ⟨past,full,le⟩ := src.lag f outside rate
    have lim := src.time.2.2.1
    have high := (plan.peak (here s-1) (by omega) (by omega)).1
    rw [stamp];exact ⟨past,by omega,by omega⟩
  have lift := lift_tap src.active src.lift move stamp turns
  have kept (eq : cell q.body = cell s.body) (grid : RawOrGrid root q.body) :
      Credit root q t ∧ Lag graph t q := by
    refine ⟨⟨lift,grid,?_⟩,lag (.inr eq)⟩
    rw [eq,stamp];exact ⟨src.high,fun mode _ => src.phase mode (by omega),src.opening⟩
  cases step with
  | slide flat _ _ =>
    apply kept flat.1
    rcases flat.2 with ⟨row,y⟩|grid
    · exact src.grid.imp (fun raw => by rwa [row,y]) (fun g => g.copy row y)
    · exact Or.inr grid
  | fall => omega
  | twist r p i ok body _ _ =>
    by_cases reset : i > 1 ∧ s.body.total.val ≤ 30
    · obtain ⟨g,eq⟩ := turn_grid v ok (.inr reset)
      have fresh := src.total
      have floor : 100000 ≤ first root := by unfold first;rw [if_pos (by omega)];omega
      have step : cell q.body = 100000 := by rw [body,eq,if_pos reset]
      refine ⟨⟨lift,Or.inr (by rw [body];exact g),?_⟩,lag (.inl (by omega))⟩
      rw [step,stamp]
      refine ⟨by omega,fun _ _ => ?_,fun _ => Or.inr (Or.inr ⟨by omega,rfl⟩)⟩
      have rad := room (by omega)
      have one : 1 ≤ seed root := by unfold seed offset;split <;> omega
      rw [show offset 100000 = 1 by decide];omega
    rcases src.grid with raw|g
    · have after : Raw root.body.y root.body.pose.row q.body.y q.body.pose.row := by
        rw [body];exact shifted v ok reset raw
      have bound := raw_bound start.regular start.ready.valid.free after
      refine ⟨⟨lift,Or.inl after,?_⟩,lag (.inl bound.1)⟩
      rw [stamp]
      exact ⟨Int.le_trans bound.1 hi,fun _ _ => Int.le_trans bound.2.1 (room (by omega)),fun _ => bound.2.2⟩
    obtain ⟨after,eq⟩ := turn_grid v ok (.inl g)
    apply kept (by rw [body,eq,if_neg reset])
    exact Or.inr (by rw [body];exact after)

private structure FlightFacts (w : World) (s : State) (d : Fin 10) : Prop where
  fly : OrbitEntry.Flight w s.body (gravity w s d).body (distance w s d)
  natural : s.soft = false
  fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale
  minimum : (d.val+1:Int) ≤ rows s.body (gravity w s d).body
  kind : (gravity w s d).body.pose.piece = s.body.pose.piece
  upper : distance w s d ≤ top w s d
  small : (top w s d).floor ≤ 40

private theorem flight (src : At graph t s)
    (price : Prices w root s d m (max (graph.charge s.target) root.body.turns.val) t)
    (live : (gravity w s d).done = false)
    (fly : OrbitEntry.Flight w s.body (gravity w s d).body (distance w s d)) :
    FlightFacts w s d := by
  have edges := graph.edge s (.wait d) src.active src.live src.held src.low src.cap src.vertex src.outside src.charge
  have room := edges.2.1 d rfl live
  have fit := distance_bound fly _ room.1 room.2
  have natural : s.soft = false := by
    cases h : s.soft
    · rfl
    · have far := price.soft h
      have big : Timed.clearance w 41 s.body.pose ≤ 38 := (graph.high _ src.vertex).2
      simp only [scale,Nat.reducePow] at fit far;omega
  have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
  have run := Reach.step (s:=s) v (.wait d)
  have same : s.held = ((motion w).step s (.wait d)).held := src.held.trans (run.held src.held).symm
  have kind := run.kind
  rw [if_pos same] at kind
  exact ⟨fly,natural,fit,compensate fly _ price.progress,kind,
    (price.ceiling natural).1,(price.ceiling natural).2⟩

theorem complete_rows (a : Active w s.body) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (fit : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (fly : OrbitEntry.Flight w s.body (gravity w s d).body (distance w s d))
    (kind : (gravity w s d).body.pose.piece = s.body.pose.piece)
    (credit : Complete s.body.pose.row (distance w s d) n) :
    (n:Int) ≤ rows s.body (gravity w s d).body := by
  rcases credit with close|⟨x,step,slower,lower⟩
  · exact compensate fly _ close
  have small : (distance w s d).floor ≤ 40 := by
    have := room _ a.1
    change (distance w s d).units/(scale:Int) ≤ 40
    simp only [scale,Nat.reducePow] at fit ⊢;omega
  have lo := ordered_height a step (i:=1) ⟨Int.le_refl _,cell_range s.body⟩ small slower
  have exact := exact_height a on' legal one fit fly.1 kind
  have range := cell_range (gravity w s d).body
  unfold advance at lower;omega

-- Compare a long uncut wait to the preceding beat of its destination.
-- Cutting the *price* one beat short is legal; the physical wait is
-- still evaluated exactly once from its actual departure.
private theorem previous (plan : Filtered graph t) (clock : ready root s t d) :
    t.peak (here s) ≤ t.peak (here s+(d.val+1)-1) := by
  by_cases one : d.val = 0
  · simp [one]
  let e : Fin 10 := ⟨d.val-1,by omega⟩
  have span : e.val+1 = d.val := by dsimp only [e];omega
  have legal : legalCut s e := by
    have first := clock.2.1
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq] at first ⊢;omega
  have cost := plan.coast s e ⟨clock.1,legal,by have := clock.2.2;omega⟩
  rwa [show here s+(d.val+1)-1 = here s+(e.val+1) by omega]

private theorem fall_lag (src : At graph t s) (plan : Filtered graph t) (clock : ready root s t d)
    (price : Prices w root s d m (max (graph.charge s.target) root.body.turns.val) t)
    (facts : FlightFacts w s d) (live : (gravity w s d).done = false)
    (turns : s.body.turns.val ≤ (gravity w s d).body.turns.val)
    (up : min s.gravity.units (400*(scale:Int)) ≤ min (gravity w s d).gravity.units (400*(scale:Int))) :
    Lag graph t (gravity w s d) := by
  intro f unseen early
  let q := gravity w s d
  obtain ⟨n,space,pose,drop⟩ := fall_ray src.active src.live clock.2.1 live
  change rows s.body q.body = (n:Int) at drop
  have down : (d.val+1:Int) ≤ rows s.body q.body := facts.minimum
  have excluded (test : max (graph.charge s.target) root.body.turns.val < 63 ∨ f.width*m ≤ n) :
      False := unseen (by rw [pose];exact f.seed s.target n src.vertex (by omega) space test)
  have label := src.charge
  have full : s.body.turns.val = 63 := by
    have : ¬max (graph.charge s.target) root.body.turns.val < 63 := fun h => excluded (.inl h)
    omega
  have permit := price.allowance facts.natural facts.fits (fun h => False.elim (by omega))
  rw [if_neg (by omega)] at permit
  have paid := complete_rows src.active src.live clock.2.1 price.one facts.fits facts.fly facts.kind permit
  change (↑((d.val+1)*m:Nat):Int) ≤ rows s.body q.body at paid
  have short : d.val+1 < f.width := by
    apply Nat.lt_of_not_ge;intro long
    exact excluded (.inr (Nat.le_trans (Nat.mul_le_mul_right m long) (by omega)))
  have low : s.gravity ≤ root.gravity := by
    have cap : root.gravity.units < 400*(scale:Int) :=
      Int.lt_of_lt_of_le f.tie.range.2 (by decide)
    change (gravity w s d).gravity.units ≤ root.gravity.units at early
    change s.gravity.units ≤ root.gravity.units;omega
  have gain := f.tie.gain src.time.1 clock.2.1 facts.natural (plan.gravity _ src.time) low
    (Nat.le_of_lt short) facts.fly (by rw [←Int.ofNat_succ,←Int.ofNat_mul];exact paid)
  rw [if_pos short,Int.add_zero] at gain
  have stamp : here (gravity w s d) = here s+(d.val+1) := by
    simp only [here,gravity_clock _ _ _ src.live clock.2.1,endTick];omega
  rw [stamp]
  exact ⟨by have := src.time.2.1;omega,by omega,Int.le_trans gain (Int.le_trans src.high (previous plan clock))⟩

private theorem At.behind (src : At graph t s)
    (room : (d.val+1)*m < Timed.clearance w 41 s.body.pose)
    (late : Omitted graph t s d s.body.pose.row) :
    s.body.turns.val = 63 ∧ cell s.body < t.peak (here s) := by
  obtain ⟨f,width,row,base,rose⟩ := late
  have unseen : ¬f.seen s.target := fun h => f.clear s.target src.vertex h (by rw [←width];exact room) row
  obtain ⟨past,full,le⟩ := src.lag f unseen (by rw [base];exact Int.le_refl _)
  exact ⟨full,by omega⟩

private theorem no_raise (src : At graph t s) (plan : Filtered graph t) (clock : ready root s t d)
    (room : (d.val+1)*m < Timed.clearance w 41 s.body.pose)
    (late : Omitted graph t s d s.body.pose.row)
    (natural : s.soft = false)
    (fly : OrbitEntry.Flight w s.body (gravity w s d).body (distance w s d))
    (paid : (↑((d.val+1)*m:Nat):Int) ≤ rows s.body (gravity w s d).body) :
    cell (gravity w s d).body ≤ t.peak (here s) := by
  have below := (src.behind room late).2
  obtain ⟨f,width,_,base,_⟩ := late
  have gain := f.tie.gain src.time.1 clock.2.1 natural (plan.gravity _ src.time)
    (by rw [base];exact Int.le_refl _) (Nat.le_of_eq width) fly
    (by rw [←Int.ofNat_succ,←Int.ofNat_mul];exact paid)
  split at gain <;> omega

private theorem peak (src : At graph t s) (plan : Filtered graph t) (clock : ready root s t d)
    (facts : FlightFacts w s d) (one : 1 ≤ distance w s d)
    (minimum : (↑((d.val+1)*m:Nat):Int) ≤ rows s.body (gravity w s d).body) :
    cell (gravity w s d).body ≤ t.peak (here s+(d.val+1)) := by
  let n := (d.val+1)*m
  by_cases enough : n < Timed.clearance w 41 s.body.pose
  · have listed := graph.launch s.target (d.val+1) src.vertex src.outside (by omega) (by omega) enough
    rcases plan.fast s d s.body.pose.row clock listed with table|late
    · have bound := project src.active src.live clock.2.1 one facts.fits src.high
        (plan.peak _ src.time.2.1 src.time.2.2.1).2 facts.small facts.upper facts.fly.1 facts.kind
      have range := cell_range (gravity w s d).body
      unfold advance at table;omega
    · exact Int.le_trans (no_raise src plan clock enough late facts.natural facts.fly minimum)
        (plan.coast s d clock)
  -- If the graph omitted this ray then a live flight of at least
  -- n rows can only spend exactly n whole probes. No gain is possible.
  have stopped : (distance w s d).units ≤ (n:Int)*scale :=
    Int.le_trans facts.fits (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))
  have old := src.high
  have coast := plan.coast s d clock
  have phase := cell_range s.body
  obtain ⟨k,_,hi,rem⟩ := facts.fly.2.2
  dsimp only [n] at stopped
  dsimp only at rem
  have max : k ≤ (↑((d.val+1)*m:Nat):Int)*1000000 := by
    simp only [sharp,scale,Nat.reducePow] at stopped hi;omega
  omega

private theorem fall_credit (src : At graph t s) (plan : Filtered graph t) (clock : ready root s t d)
    (price : Prices w root s d m (max (graph.charge s.target) root.body.turns.val) t)
    (facts : FlightFacts w s d)
    (above : signed root.body.low ≤ signed (gravity w s d).body.pose.y)
    (turns : s.body.turns.val ≤ (gravity w s d).body.turns.val) : Credit root (gravity w s d) t := by
  have stamp : here (gravity w s d) = here s+(d.val+1) := by
    simp only [here,gravity_clock _ _ _ src.live clock.2.1,endTick];omega
  have paid := facts.minimum
  have charge := src.charge
  have lift : Lift root (gravity w s d) := by
    intro cool
    have before := src.lift (by omega)
    unfold rows at paid;omega
  refine ⟨lift,Or.inr facts.fly.1,?_⟩
  rw [stamp]
  have line (slow : s.body.turns.val < 63) : here s+(d.val+1) ≤ here root+young root :=
    unsaturated src.lift slow (by omega) above paid
  have permit := price.allowance facts.natural facts.fits line
  have later : here s+(d.val+1) = here root → Choice root (cell (gravity w s d).body) := by
    have := src.time.2.1;intro eq;omega
  split at permit
  · rename_i slow
    obtain ⟨cost,stored⟩ := plan.slow s d clock slow.1 (line slow.2) src.vertex src.outside charge
      slow.2 facts.natural facts.fits
    have value := gain facts.fly _ permit
    have previous := src.phase slow.1 slow.2
    have rad : offset (cell (gravity w s d).body) ≤ t.radial (here s+(d.val+1)) := by omega
    have size := cell_range (gravity w s d).body
    refine ⟨?_,fun _ _ => rad,later⟩
    rcases stored with global|scan
    · unfold offset at rad;omega
    · have opening := scan.2.2 _ (src.opening scan.1)
      have exact := exact_height src.active src.live clock.2.1 price.one facts.fits facts.fly.1 facts.kind
      rw [←exact] at opening;omega
  · rename_i mature
    have minimum := complete_rows src.active src.live clock.2.1 price.one facts.fits
      facts.fly facts.kind permit
    exact ⟨peak src plan clock facts price.one minimum,
      fun mode _ => False.elim (mature ⟨mode,by omega⟩),later⟩

-- Entry was a legal one-beat wait at a row actually visited by the
-- exit scan. The scan's full-speed value has to cross the threshold,
-- even if the actual entrance used fewer than 63 turns.
structure Entry (graph : Graph w root m wanted) (t : Table) (s : State) : Prop where
  vertex : graph.vertex s.target
  outside : ¬graph.inside s.target
  checked : ready root s t 0
  row : graph.exits s.body.pose.row
  inside : graph.inside (gravity w s 0).target
  live : (gravity w s 0).done = false
  ground : grounded w.board (gravity w s 0).body.pose
  width : rows s.body (gravity w s 0).body = (m:Int)+1
  stamp : here (gravity w s 0) = here s+1
  crosses : 1000000 ≤ advance s.body.pose.row (t.peak (here s)) (top w s 0) m

private theorem entrance (plan : Filtered graph t) (src : At graph t s) (clock : ready root s t d)
    (price : Prices w root s d m (max (graph.charge s.target) root.body.turns.val) t)
    (facts : FlightFacts w s d) (live : (gravity w s d).done = false)
    (hit : graph.inside (gravity w s d).target) :
    d = 0 ∧ Entry graph t s := by
  have edge := graph.edge s (.wait d) src.active src.live src.held src.low src.cap src.vertex src.outside src.charge
  obtain ⟨_,ground,narrow,_,speed,port⟩ := edge.2.2 hit
  have over := price.entrance speed
  have stop := facts.fly.2.1 ground
  change rows s.body (gravity w s d).body ≤ _ at narrow
  have short : d.val = 0 ∧ (m:Int) < rows s.body (gravity w s d).body := by
    simp only [scale,Nat.reducePow] at stop over;split at over <;> omega
  have zero : d = 0 := Fin.ext short.1
  have width : rows s.body (gravity w s d).body = (m:Int)+1 := by
    have ceiling := price.single facts.natural short.1
    obtain ⟨k,_,u,rem⟩ := facts.fly.2.2
    dsimp only at rem
    have phase := cell_range s.body
    omega
  have projected := project src.active src.live clock.2.1 price.one facts.fits src.high
    (plan.peak _ src.time.2.1 src.time.2.2.1).2 facts.small facts.upper facts.fly.1 facts.kind
  subst d
  refine ⟨rfl,src.vertex,src.outside,clock,port width,hit,live,ground,width,?_,?_⟩
  · simp only [here,gravity_clock _ _ _ src.live clock.2.1,endTick,show (0:Fin 10).val = 0 from rfl];omega
  · have := cell_range (gravity w s 0).body
    unfold advance;omega

private theorem step (start : Initial w root) (plan : Filtered graph t) (src : At graph t s)
    (a : Action) (live : ((motion w).step s a).done = false)
    (limit : here ((motion w).step s a) ≤ t.last) :
    At graph t ((motion w).step s a) ∨ a = .wait 0 ∧ Entry graph t s := by
  let q := (motion w).step s a
  by_cases idle : q = s
  · left;change At graph t q;rw [idle];exact src
  have clock (d : Fin 10) (eq : a = .wait d) : ready root s t d := by
    subst a
    have legal : legalCut s d := by
      cases ok : legalCut s d
      · exact False.elim (idle (by simp [q,motion,Motion.step,gravity,ok]))
      · rfl
    refine ⟨src.time,legal,?_⟩
    change here (gravity w s d) ≤ t.last at limit
    simp only [here,gravity_clock _ _ _ src.live legal,endTick] at limit ⊢;omega
  obtain ⟨k,move⟩ := classify a src.held src.live live (fun d eq =>
    ⟨(clock d eq).2.1,src.time.1,(plan.prices s d (clock d eq) src.vertex src.outside src.charge).fit⟩)
  have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
  have pos := plan.gravity _ src.time
  have base : Base s 2000000 := by simp only [Base,scale,Nat.reducePow];omega
  have report := report start.ready.sdf v pos move base
  have run := Reach.step (s:=s) v a
  have held : q.held := run.held src.held
  have active := TurnTravel.path w s [a] src.active
  have edge := graph.edge s a src.active src.live src.held src.low src.cap src.vertex src.outside src.charge
  obtain ⟨vertex,turns⟩ := edge.1 live
  have above : signed root.body.low ≤ signed q.body.pose.y := (graph.high _ vertex).1
  have kept : q.body.low = s.body.low ∧ s.body.turns.val ≤ q.body.turns.val :=
    report.change.resolve_right fun change => by
      have less : signed q.body.low < signed s.body.low := change.1
      rw [show q.body.low = q.body.pose.y from change.2.1,src.low] at less;omega
  have cap : q.body.resets.val = 15 := by
    have fuel := run.cost
    change min 40 (q.body.low.val-126)*16+(15-q.body.resets.val)+(if q.held then 0 else 41*16) ≤
      min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16) at fuel
    rw [held,src.held,kept.1,src.cap] at fuel;omega
  have next (outside : ¬graph.inside q.target) (atTime : time root q t)
      (value : Credit root q t ∧ Lag graph t q) : At graph t q := by
    obtain ⟨value,lag⟩ := value
    have inherited := src.charge
    change graph.charge q.target ≤ q.body.turns.val at turns
    refine ⟨active.1,live,held,atTime,vertex,outside,kept.1.trans src.low,cap,by omega,
      Nat.le_trans src.total report.total,value.1,value.2.1,value.2.2.1,value.2.2.2.1,value.2.2.2.2,lag⟩
  by_cases wait : ∃ d, a = .wait d
  · obtain ⟨d,rfl⟩ := wait
    have check := clock d rfl
    have price := plan.prices s d check src.vertex src.outside src.charge
    have facts := flight src price live (capped_wait src.active src.live check.2.1 price.one live cap)
    by_cases hit : graph.inside q.target
    · obtain ⟨rfl,arrival⟩ := entrance plan src check price facts live hit
      exact .inr ⟨rfl,arrival⟩
    have timing : time root (gravity w s d) t := by
      have earlier := src.time.2.1
      refine ⟨?_,?_,limit,advance_rate src.live check.2.1 earlier src.time.2.2.2⟩
      · rw [gravity_clock _ _ _ src.live check.2.1];unfold endTick;omega
      · simp only [here,gravity_clock _ _ _ src.live check.2.1,endTick] at earlier ⊢;omega
    exact .inl (next hit timing ⟨fall_credit src plan check price facts above kept.2,
      fall_lag src plan check price facts live kept.2 report.base⟩)
  have same : q.now = s.now := by
    cases a with
    | wait d => exact False.elim (wait ⟨d,rfl⟩)
    | press k => exact press_clock ..
    | release k => cases k <;> simp [q,motion,Motion.step,src.live]
  have outside : ¬graph.inside q.target := fun h => wait (edge.2.2 h).1
  have timing : time root q t := by
    have eq : q.gravity = s.gravity := active.2 same
    simp only [time,here,same,eq];exact src.time
  left;apply next outside timing
  have now : here q = here s := by rw [here,same];rfl
  cases a with
  | wait d => exact False.elim (wait ⟨d,rfl⟩)
  | press _ | release _ => exact tap_credit start plan src now kept.2 move report.motion (active.2 same)

def Before (graph : Graph w root m wanted) (s : State) : List Action → Prop
  | [] => ¬graph.inside s.target
  | a::tail => ¬graph.inside s.target ∧ Before graph ((motion w).step s a) tail

private theorem prefix_state (start : Initial w root) (plan : Filtered graph t) (src : At graph t s)
    (l : List Action) (pre : Before graph s l) (live : (play w s l).done = false)
    (limit : here (play w s l) ≤ t.last) : At graph t (play w s l) := by
  induction l generalizing s with
  | nil => exact src
  | cons a l ih =>
    let q := (motion w).step s a
    change (play w q l).done = false at live
    have on' : q.done = false := by
      cases h : q.done
      · rfl
      · have same : play w q l = q := stopped w q l h
        rw [same,h] at live;cases live
    have tail : Before graph q l := pre.2
    have outside : ¬graph.inside q.target := by
      cases l with
      | nil => exact tail
      | cons => exact tail.1
    rcases step start plan src a on' (Nat.le_trans (Agenda.lower w q l) limit) with next|⟨rfl,entry⟩
    · exact ih next tail live limit
    · exact False.elim (outside entry.inside)

-- At the start of a frame `here s - 1` means the last price of the
-- preceding frame before its final beat. The rose flag cannot be
-- replaced with a ban on every arrival through a short wait.
theorem Filtered.no_raise (plan : Filtered graph t) (start : Initial w root)
    (l : List Action) (pre : Before graph root l) (dest : play w root l = s)
    (live : s.done = false) (legal : legalCut s d) (limit : here s+(d.val+1) ≤ t.last)
    (on' : (gravity w s d).done = false) (room : (d.val+1)*m < Timed.clearance w 41 s.body.pose)
    (late : Omitted graph t s d s.body.pose.row) :
    s.body.turns.val = 63 ∧ cell s.body < t.peak (here s) ∧
      cell (gravity w s d).body ≤ t.peak (here s) := by
  have endTime : here (play w root l) ≤ t.last := by rw [dest];omega
  have src := prefix_state start plan (start_here start plan (Nat.le_trans (Agenda.lower ..) endTime))
    l pre (by rwa [dest]) endTime
  rw [dest] at src
  obtain ⟨full,behind⟩ := src.behind room late
  refine ⟨full,behind,?_⟩
  have clock : ready root s t d := ⟨src.time,legal,limit⟩
  have price := plan.prices s d clock src.vertex src.outside src.charge
  rcases live_probe src.active live legal price.one on' with ⟨_,fly⟩|⟨_,same,_⟩
  · have facts := flight src price on' fly
    have permit := price.allowance facts.natural facts.fits (fun h => False.elim (by omega))
    rw [if_neg (by omega)] at permit
    exact OrbitSchedule.no_raise src plan clock room late facts.natural fly
      (complete_rows src.active live legal price.one facts.fits fly facts.kind permit)
  · rw [same];exact Int.le_of_lt behind

def Reached (graph : Graph w root m wanted) (s : State) :=
  graph.inside s.target ∧ (s.done = false ∨ wanted s.target.key)

private theorem trace (start : Initial w root) (plan : Filtered graph t) (src : At graph t s)
    (l : List Action) (limit : here (play w s l) ≤ t.last) (goal : Reached graph (play w s l)) :
    ∃ pre tail, l = pre ++ .wait 0 :: tail ∧ Before graph s pre ∧ Entry graph t (play w s pre) := by
  induction l generalizing s with
  | nil => exact False.elim (src.outside goal.1)
  | cons a l ih =>
    let q := (motion w).step s a
    change here (play w q l) ≤ t.last at limit
    change Reached graph (play w q l) at goal
    have live : q.done = false := by
      cases h : q.done
      · rfl
      · have same : play w q l = q := stopped w q l h
        rw [same] at goal
        have paid := goal.2.resolve_left (by rw [h];decide)
        have edge := graph.edge s a src.active src.live src.held src.low src.cap src.vertex src.outside src.charge
        exact False.elim ((edge.2.2 goal.1).2.2.2.1 paid)
    rcases step start plan src a live (Nat.le_trans (Agenda.lower w q l) limit) with next|⟨rfl,entry⟩
    · obtain ⟨pre,tail,eq,before,hit⟩ := ih next limit goal
      exact ⟨a::pre,tail,by rw [eq];rfl,⟨src.outside,before⟩,hit⟩
    · exact ⟨[],l,rfl,src.outside,entry⟩

theorem Filtered.first_entry (plan : Filtered graph t) (start : Initial w root)
    (l : List Action) (limit : here (play w root l) ≤ t.last) (goal : Reached graph (play w root l)) :
    ∃ pre tail, l = pre ++ .wait 0 :: tail ∧ Before graph root pre ∧ Entry graph t (play w root pre) :=
  trace start plan (start_here start plan (Nat.le_trans (Agenda.lower ..) limit)) l limit goal

theorem first_entry (start : Initial w root) (plan : Schedule graph t)
    (l : List Action) (limit : here (play w root l) ≤ t.last) (goal : Reached graph (play w root l)) :
    ∃ pre tail, l = pre ++ .wait 0 :: tail ∧ Before graph root pre ∧ Entry graph t (play w root pre) :=
  plan.filtered.first_entry start l limit goal

-- Inspect only the one-beat exit probes, not a putative winning
-- trajectory. A hit on the last priced beat need not be ruled out.
def Closed (graph : Graph w root m wanted) (t : Table) (cutoff : Nat) :=
  ∀ s : State, ready root s t 0 → here s+1 < cutoff → graph.exits s.body.pose.row →
    advance s.body.pose.row (t.peak (here s)) (top w s 0) m < 1000000

theorem Filtered.entry_time {cutoff : Nat} (plan : Filtered graph t) (start : Initial w root)
    (checked : cutoff ≤ t.last+1) (miss : Closed graph t cutoff)
    (l : List Action) (goal : Reached graph (play w root l)) : cutoff ≤ here (play w root l) := by
  apply Nat.le_of_not_gt;intro early
  obtain ⟨pre,tail,eq,_,hit⟩ := plan.first_entry start l (by omega) goal
  let s := play w root pre
  have stamp : here (gravity w s 0) = here s+1 := hit.stamp
  have result : play w root l = play w (gravity w s 0) tail := by rw [eq,play,List.foldl_append];rfl
  rw [result] at early
  have later := Agenda.lower w (gravity w s 0) tail
  exact Int.not_lt.mpr hit.crosses (miss s hit.checked (by omega) hit.row)

theorem entry_time {cutoff : Nat} (start : Initial w root) (plan : Schedule graph t)
    (checked : cutoff ≤ t.last+1) (miss : Closed graph t cutoff)
    (l : List Action) (goal : Reached graph (play w root l)) : cutoff ≤ here (play w root l) :=
  plan.filtered.entry_time start checked miss l goal

theorem Filtered.lower_bound {cutoff : Nat} (plan : Filtered graph t) (start : Initial w root)
    (checked : cutoff ≤ t.last+1) (miss : Closed graph t cutoff)
    (l : List Action) (paid : wanted (play w root l).target.key) : cutoff ≤ here (play w root l) :=
  plan.entry_time start checked miss l ⟨graph.goal _ paid,.inr paid⟩

theorem lower_bound {cutoff : Nat} (start : Initial w root) (plan : Schedule graph t)
    (checked : cutoff ≤ t.last+1) (miss : Closed graph t cutoff)
    (l : List Action) (paid : wanted (play w root l).target.key) : cutoff ≤ here (play w root l) :=
  entry_time start plan checked miss l ⟨graph.goal _ paid,.inr paid⟩

end FirstLock.OrbitSchedule
