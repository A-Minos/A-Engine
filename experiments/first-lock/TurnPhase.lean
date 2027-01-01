import TurnRows

/- Low phase is tested once on entry to a no-Hold, no-slam layer.
   Integer translations preserve an enclosing binary endpoint exactly.
   The very same endpoint is stable under full six-digit fall steps;
   there is no per-tap or per-row accumulation of phase error. -/
namespace FirstLock.TurnTravel
open Scalar Dominance TurnMask Micro

-- Literals and operation order from Gates::allows and Graph::propagate.
def lowPhase (b : Body) := decide (b.y - int b.y.floor ≤ frac 100001 1000000)
def allowance := frac 100003 1000000

-- 6872100000 / 2^36 is about 0.100002217: the next quantization
-- remains at or below 100002 millionths, including rounding errors.
private def band (y : Scalar) (r : Int) :=
  r*scale ≤ y.units ∧ y.units ≤ r*scale + 6872100000*(fine:Int)

def Narrow (b : Body) := band b.y (b.pose.row-1)

variable {w : World} {b c : Body} {x : Scalar} {r : Int}

theorem narrow_start (active : Active w b) (low : lowPhase b) : Narrow b := by
  have row := (Window.cell active.good).1
  have bounds := row_range b.pose
  have gate := of_decide_eq_true low
  rw [row] at gate
  change (round (b.y.units - (int (b.pose.row-1)).units) 1).units ≤ (frac 100001 1000000).units at gate
  rw [integral _ (by omega) (by omega)] at gate
  have lower : (b.pose.row-1)*scale ≤ b.y.units := by
    change b.y.units/(scale:Int) = b.pose.row-1 at row
    simp only [scale,Nat.reducePow] at row ⊢;omega
  refine ⟨lower,?_⟩
  apply Int.not_lt.mp;intro above
  have high := round_le (by decide : 0 ≤ 6872100000*(fine:Int))
    (show 6872100000*(fine:Int) ≤ b.y.units - (b.pose.row-1)*scale by omega) (by decide : 0 < 1)
  have : (frac 100001 1000000).units < (round (6872100000*(fine:Int)) 1).units := by decide
  omega

private theorem translate (h : band x r) (j : Int) (l : -300 ≤ j) (u : j ≤ 300)
    (lo : -500 ≤ r+j) (hi : r+j ≤ 500) : band (x+int j) (r+j) := by
  change band (round (x.units+(int j).units) 1) _
  rw [integral _ (by omega) (by omega)]
  have z := round_lattice 1038 (by decide) (x.units+j*scale) 1
    ((r+j)*68719476736) ((r+j)*68719476736+6872100000) (by decide)
  simp only [band,scale,fine,Nat.reducePow] at h z ⊢;omega

private theorem normalized (y : Scalar) (r : Int) (bounds : -199 ≤ r ∧ r < 200)
    (h : band (y+1) r) : band (advanceY y 1) r := by
  let x := y+1
  change band x r at h
  have cell : x.floor = r := by
    change x.units/(scale:Int) = r
    simp only [band,fine,scale,Nat.reducePow] at h ⊢;omega
  let m := (x*1000000 + frac 1 2).floor
  have digits : r*1000000 ≤ m ∧ m ≤ r*1000000+100002 := by
    have limits : r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧
        100*m*scale ≤ 100000000*x.units+51*scale := quantized x r bounds cell
    simp only [band,scale,fine,Nat.reducePow] at h limits ⊢;omega
  let z := int m / 1000000
  have divided : band z r := by
    change band (round ((int m).units*scale) (1000000:Scalar).units.natAbs) r
    rw [integral _ (by omega) (by omega),million,
      show (1000000: Int)*scale = (↑(1000000*scale:Nat):Int) by decide]
    have fit := round_lattice 1038 (by decide) (m*(scale:Int)*scale) (1000000*scale)
      (r*68719476736) (r*68719476736+6872100000) (by decide)
    change band (round (m*(scale:Int)*scale) (1000000*scale)) r
    simp only [band,fine,scale,Nat.reducePow] at fit ⊢;omega
  change band (if z.isInt then z+frac 1 1000000 else z) r
  split
  · rename_i whole
    change (z.units%(scale:Int) == (0:Int)) = true at whole
    have exactRow : z.units = r*scale := by
      simp only [band,beq_iff_eq,fine,scale,Nat.reducePow] at whole divided ⊢;omega
    have nudge : band (frac 1 1000000) 0 := by unfold band;decide
    have shifted := translate nudge r (by omega) (by omega) (by omega) (by omega)
    rw [Int.zero_add] at shifted
    have same : z+frac 1 1000000 = frac 1 1000000+int r := by
      change round (z.units+_) 1 = round (_+(int r).units) 1
      rw [exactRow,integral _ (by omega) (by omega),Int.add_comm]
    rwa [same]
  · exact divided

private theorem raw (step : Scalar) (fall : fallStep w b step = some c) :
    c.y = advanceY b.y step ∧ c.pose = b.pose.project (advanceY b.y step) := by
  simp only [fallStep,fallMotion] at fall
  generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = probe at fall
  generalize advanceY b.y step = y at fall ⊢
  split at fall
  · cases fall
  · have same : b.recordFall (b.pose.project y) y = c := Option.some.inj fall
    rw [← same];unfold Body.recordFall;split <;> exact ⟨rfl,rfl⟩

theorem narrow_full (active : Active w b) (h : Narrow b) (fall : fallStep w b 1 = some c)
    (pos : c.pose = b.pose.move 0 (-1)) : Narrow (Timed.erased b c) := by
  have r := row_range b.pose
  have plus := translate h 1 (by decide) (by decide) (by omega) (by omega)
  rw [Int.sub_add_cancel,show int 1=(1:Scalar) from rfl] at plus
  have next := normalized b.y b.pose.row r plus
  have below := (row_below b.pose (clear_y _ _ active.1).1).1
  have result : Narrow c := by
    rw [Narrow,(raw _ fall).1,pos,below,Int.add_sub_cancel];exact next
  unfold Timed.erased;split <;> exact result

-- If the last fractional step enters another row, its distance plus
-- 0.100003 covers that crossing. This includes the integer nudge.
theorem narrow_cross (active : Active w b) (h : Narrow b) (step : Scalar) (pos : ¬step ≤ 0)
    (fall : fallStep w b step = some c) (cross : c.pose.y ≠ b.pose.y) :
    (scale:Int) ≤ step.units + allowance.units := by
  apply Int.not_lt.mp;intro short
  change ¬step.units ≤ (0:Scalar).units at pos
  rw [unit_zero] at pos
  let r := b.pose.row-1
  have bounds : -199 ≤ r ∧ r < 200 := by
    have span := clear_y _ _ active.1
    dsimp only [r,Pose.row,Kind.origin];split <;> omega
  have room : 6872145000*(fine:Int) ≤ allowance.units := by decide
  let y := b.y+step
  have band' : r*scale ≤ y.units ∧ y.units ≤ (r+1)*scale-45000*(fine:Int) := by
    have fit := round_lattice 1038 (by decide) (b.y.units+step.units) 1
      (r*68719476736) ((r+1)*68719476736-45000) (by decide)
    change band b.y r at h
    change _ ≤ (round (b.y.units+step.units) 1).units ∧ (round (b.y.units+step.units) 1).units ≤ _
    simp only [band,scale,fine,Nat.reducePow] at h fit short room ⊢;omega
  have cell : y.floor = r := by
    change y.units/(scale:Int) = r
    simp only [scale,fine,Nat.reducePow] at band' ⊢;omega
  let m := (y*1000000+frac 1 2).floor
  have limits : r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧
      100*m*scale ≤ 100000000*y.units+51*scale := quantized y r bounds cell
  have high : m < (r+1)*1000000 := by
    simp only [scale,fine,Nat.reducePow] at limits band' ⊢;omega
  have next : Inside (advanceY b.y step) (m/1000000+1) := unscale m (by omega) (by omega)
  have same : m/1000000+1 = b.pose.row := by
    exact (show m/1000000+1 = r+1 by omega).trans (Int.sub_add_cancel _ _)
  rw [same] at next
  apply cross
  rw [(raw _ fall).2]
  simp only [Pose.project,next.cell.2.1,Pose.row,Int.sub_sub_self,restore_coord]

def instantAt (w : World) (root : State) (peak : Scalar) :=
  w.instant {root with gravity:=peak,soft:=true}

theorem peak_instant {root s : State} (peak : Scalar) (sdf : Sdf w.handling.sdf)
    (pos : 0 ≤ root.gravity.units) (max : root.gravity.units ≤ peak.units)
    (eq : s.gravity = root.gravity) (fast : w.instant s) : instantAt w root peak := by
  have nonneg : 0 ≤ w.handling.sdf.units := by
    obtain ⟨n,lo,hi,e⟩ := sdf
    rw [e,integral _ (by omega) (by omega)]
    exact Int.mul_nonneg (by omega) (by decide)
  simp only [instantAt,World.instant,eq,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at fast ⊢
  rcases fast with natural|⟨⟨_,may⟩,rate⟩
  · exact .inl (Int.le_trans natural max)
  · refine .inr ⟨⟨trivial,may⟩,rate.imp_right (fun high => Int.le_trans high ?_)⟩
    exact round_le (Int.mul_nonneg pos nonneg)
      (Int.mul_le_mul_of_nonneg_right max nonneg) (by decide)

private theorem narrow_turn (h : Active w b) (low : Narrow b) (r : Rotation)
    (p : Pose) (n : Nat) (ok : turn w.board b.pose r = some (p,n)) : Narrow (b.turn w p n) := by
  let y := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  have old : band y (b.pose.row-1) := by
    dsimp only [y];split
    · have bounds := row_range b.pose
      have reset : band (frac 1 10) 0 := by unfold band;decide
      have moved := translate reset (b.pose.row-1) (by omega) (by omega) (by omega) (by omega)
      rw [Int.zero_add] at moved
      have same : int b.y.floor + frac 1 10 = frac 1 10 + int (b.pose.row-1) := by
        rw [(Window.cell h.good).1]
        change round (_+_) 1 = round (_+_) 1
        rw [Int.add_comm]
      rwa [same]
    · exact low
  let j := signed b.pose.y - signed p.y
  have row : b.pose.row-1+j = p.row-1 := by
    simp only [Pose.row,j,kind_turn _ _ _ _ _ ok];omega
  have range : -300 ≤ j ∧ j ≤ 300 := by
    have cast (c : Coord) : signed c = (c.val:Int)-128 := rfl
    simp only [cast,j];omega
  have bounds := row_range p
  have next := translate old j range.1 range.2 (by omega) (by omega)
  rw [row] at next
  simp only [Narrow,Body.turn,(after_delay _).1,(after_delay _).2.2,(Window.cell h.good).2.2,
    Bool.and_false,Bool.false_eq_true,if_false]
  exact next

private theorem button {s : State} (valid : Active w s.body) (low : Narrow s.body)
    (held : s.held) (noSlam : w.instant s = false)
    (k : Key) (on : (press w s k).done = false) :
    Narrow (press w s k).body ∧ (press w s k).held := by
  have rotated (r : Rotation) : Narrow (rotate w s r).body ∧ (rotate w s r).held := by
    simp only [rotate,valid.good.kick];split
    · exact ⟨low,held⟩
    · rename_i p n ok;exact ⟨narrow_turn valid low r p n ok,held⟩
  have shifted (dx : Int) : Narrow (shift w s dx).body ∧ (shift w s dx).held := by
    simp only [shift,noSlam,Bool.false_eq_true,if_false];split
    · exact ⟨low,held⟩
    · simp only [Narrow,(after_delay _).1,(after_delay _).2.2,Body.moved,row_side]
      exact ⟨low,held⟩
  unfold press at on ⊢;split
  · exact ⟨low,held⟩
  · rename_i open'
    rw [if_neg open'] at on
    cases k with
    | left | right => exact shifted _
    | cw | ccw | half => exact rotated _
    | soft => exact ⟨low,held⟩
    | hold => simpa only [swap,held,if_true] using (show Narrow s.body ∧ s.held from ⟨low,held⟩)
    | drop =>
      dsimp only at on ⊢;split
      · exact ⟨low,held⟩
      · rename_i yes;rw [if_neg yes] at on;simp [State.done,lock] at on

def LowGate (w : World) (s : State) (peak : Scalar) :=
  s.held = true ∧ lowPhase s.body ∧ instantAt w s peak = false

-- The test on entry need not stay true: the slightly wider binary band
-- does. This also applies to DAS/ARR shifts normalized before the wait.
theorem narrow_at {s q : State} (valid : Active w s.body) (reach : AtCut w s q)
    (live : q.done = false) (peak : Scalar) (sdf : Sdf w.handling.sdf)
    (nn : 0 ≤ s.gravity.units) (limit : s.gravity.units ≤ peak.units)
    (gate : LowGate w s peak) : Narrow q.body := by
  obtain ⟨held,guard,noSlam⟩ := gate
  have low := narrow_start valid guard
  obtain ⟨clock,l,rfl⟩ := reach
  clear guard
  induction l generalizing s with
  | nil => exact low
  | cons a tail ih =>
    let t := (motion w).step s a
    obtain ⟨time,on,edge⟩ := TurnMask.head w s a tail clock live
    obtain ⟨active,gravity⟩ := path w s [a] valid
    have same : t.gravity = s.gravity := gravity time
    have safe : w.instant s = false := by
      cases e : w.instant s
      · rfl
      · have fast := peak_instant (s:=s) peak sdf nn limit rfl e
        rw [noSlam] at fast;cases fast
    have next : Narrow t.body ∧ t.held := by
      rcases edge with ⟨body,used⟩|⟨k,rfl,_⟩
      · change t.body = s.body at body
        change t.held = s.held at used
        rw [body,used];exact ⟨low,held⟩
      · exact button valid low held safe k on
    apply ih (s:=t) active (by rwa [same]) (by rwa [same]) <;>
      first | exact next.2 | exact noSlam | exact next.1 | exact clock.trans time.symm | exact live

end FirstLock.TurnTravel
