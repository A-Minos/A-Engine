import RawPose
import Impact
import Overrun
import Approach

/- A restored height gets one exceptional probe. Count whole probes,
   not rows, but keep the same support as the geometric projection. -/
namespace FirstLock.BoundaryFlight
open Scalar Dominance TurnTravel Timed

variable {w : World} {b c : Body}

private def digits (y d : Scalar) := ((y+d)*1000000 + frac 1 2).floor

private theorem monotone (y d : Scalar) (small : d ≤ 1) : digits y d ≤ digits y 1 :=
  quantize_le (x:=y+d) (y:=y+1) (ordered (Int.add_le_add_left small _) (by decide))

-- At the adjacent grid point the first whole step rounds to an
-- integer on every row. Its nudge gives the two-row projection.
def jumpMargin := frac 70368744 (2^47)
private def jumpEdge (r : Int) : Int := r*scale - jumpMargin.units - (2^1020 : Nat)
def Jump (y : Scalar) (r : Int) := jumpEdge r ≤ y.units

theorem jump_start (h : 1-jumpMargin ≤ b.y-int (b.pose.row-1)) : Jump b.y b.pose.row := by
  let n := b.y.units - (int (b.pose.row-1)).units
  change (1-jumpMargin).units ≤ (round n 1).units at h
  have strict : (round (jumpEdge 1-1) 1).units < (1-jumpMargin).units := by decide
  have cap : jumpEdge 1 ≤ n := by
    apply Int.not_lt.mp
    intro lt
    exact Int.not_lt.mpr h (Int.lt_of_le_of_lt (ordered (by omega) (by decide)) strict)
  have range := row_range b.pose
  dsimp only [n] at cap
  rw [integral _ (by omega) (by omega)] at cap
  simp only [Jump,jumpEdge,scale,Nat.reducePow] at cap ⊢;omega

private def settle (m : Int) : Scalar :=
  let z := int m / 1000000
  if z.isInt then z + frac 1 1000000 else z

set_option maxRecDepth 4096 in
private theorem jump_bound (r : Int) (hr : -2 ≤ r ∧ r ≤ 42) :
    let z := round (jumpEdge r) 1
    jumpEdge r ≤ z.units ∧ r*1000000 ≤ (z*1000000 + frac 1 2).floor ∧
    (int r*1000000 + frac 1 2).floor = r*1000000 ∧
    settle (r*1000000) = int r + frac 1 1000000 := by
  have check : ∀ i : Fin 45,
      let x := (i.val:Int)-2
      let z := round (jumpEdge x) 1
      jumpEdge x ≤ z.units ∧ x*1000000 ≤ (z*1000000 + frac 1 2).floor ∧
      (int x*1000000 + frac 1 2).floor = x*1000000 ∧
      settle (x*1000000) = int x + frac 1 1000000 := by decide
  have := Int.toNat_of_nonneg (show 0 ≤ r+2 by omega)
  have ok := check ⟨(r+2).toNat,by omega⟩
  simpa only [show ((r+2).toNat:Int)-2 = r by omega] using ok

theorem Jump.translate {y : Scalar} {r : Int} (h : Jump y r) (i : Int)
    (step : -300 ≤ i ∧ i ≤ 300) (valid : -2 ≤ r+i ∧ r+i ≤ 41) :
    Jump (y + int i) (r+i) := by
  have le : jumpEdge (r+i) ≤ y.units + (int i).units := by
    rw [integral i (by omega) (by omega)]
    simp only [Jump,jumpEdge,Int.add_mul] at h ⊢;omega
  exact Int.le_trans (jump_bound (r+i) (by omega)).1 (ordered le (by decide))

private theorem range (v : Reach.Valid w b) : -2 ≤ b.pose.row ∧ b.pose.row ≤ 41 := by
  have y := clear_y _ _ v.free
  simp only [Pose.row,Kind.origin];split <;> omega

-- Project the rounded millionth before the integer nudge. The nudge
-- makes the destination floor(m/10^6)+1 even at both endpoints.
theorem projection (v : Reach.Valid w b) (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    let z := (advanceY b.y d).ceil
    z = digits b.y d / 1000000 + 1 ∧ b.pose.row ≤ z ∧ z ≤ b.pose.row+2 ∧
      (d = 1 → b.pose.row < z) := by
  let r := b.pose.row
  let x := b.y+d
  have bound : -2 ≤ r ∧ r ≤ 41 := range v
  have start : (r-1)*scale ≤ b.y.units ∧ b.y.units ≤ r*scale := v.band
  change (0:Scalar).units < d.units at pos
  change d.units ≤ (1:Scalar).units at small
  rw [unit_zero] at pos;rw [unit_one] at small
  have band : (r-1)*scale ≤ x.units ∧ x.units ≤ (r+1)*scale ∧ (d = 1 → r*scale ≤ x.units) := by
    have e := round_interval (b.y.units+d.units) 1 ((r-1)*1048576) ((r+1)*1048576) (by decide)
    have f := round_interval (b.y.units+d.units) 1 (r*1048576) ((r+1)*1048576) (by decide)
    have whole (h : d = 1) : d.units = (scale:Int) := by rw [h,unit_one]
    change _ ≤ (round (b.y.units+d.units) 1).units ∧ (round (b.y.units+d.units) 1).units ≤ _ ∧
      (d = 1 → _ ≤ (round (b.y.units+d.units) 1).units)
    simp only [scale,quantum,Nat.reducePow] at start e f small whole ⊢
    exact ⟨by omega,by omega,fun h => by have := whole h;omega⟩
  have raw : r-1 ≤ x.floor ∧ x.floor ≤ r+1 ∧ (d = 1 → r ≤ x.floor) := by
    change r-1 ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) ≤ r+1 ∧ (d = 1 → r ≤ x.units/(scale:Int))
    simp only [scale,Nat.reducePow] at band ⊢
    exact ⟨by omega,by omega,fun h => by have := band.2.2 h;omega⟩
  let m := digits b.y d
  have q : x.floor*1000000 ≤ m ∧ m ≤ (x.floor+1)*1000000 ∧
      100*m*scale ≤ 100000000*x.units+51*scale := TurnMask.quantized x x.floor (by omega) rfl
  have top : m ≤ (r+1)*1000000 := by
    simp only [scale,Nat.reducePow] at band q;omega
  have inside : Inside (advanceY b.y d) (m/1000000+1) := unscale m (by omega) (by omega)
  exact ⟨inside.cell.2.1,by rw [inside.cell.2.1];omega,by rw [inside.cell.2.1];omega,
    fun h => by have := raw.2.2 h;rw [inside.cell.2.1];omega⟩

-- At a half-microcell tie the absolute row matters. After the first
-- whole probe, evaluate the remainder at the least allowed microcell
-- in that row. The integer nudge and division agree at cell one.
set_option maxRecDepth 4096 in
theorem residual_floor (v : Reach.Valid w b) (p : Int) (lo : 1 ≤ p)
    (phase : p ≤ max 1 (((b.y+1)*1000000 + frac 1 2).floor - b.pose.row*1000000))
    (d : Scalar) :
    let start := int (b.pose.row*1000000+p) / 1000000
    ((start+d)*1000000 + frac 1 2).floor ≤
      ((advanceY b.y 1+d)*1000000 + frac 1 2).floor := by
  let r := b.pose.row
  let m := digits b.y 1
  have span : -2 ≤ r ∧ r ≤ 41 := range v
  have size : r*1000000 ≤ m ∧ m < (r+2)*1000000 := by
    obtain ⟨eq,_,top,full⟩ := projection v 1 (by decide) (by decide)
    have lower := full rfl
    dsimp only [m,r];omega
  change p ≤ max 1 (m-r*1000000) at phase
  let start := int (r*1000000+p) / 1000000
  have first : start.units ≤ (settle m).units := by
    by_cases h : m = r*1000000
    · have same : ∀ i : Fin 44, let n := ((i.val:Int)-2)*1000000
                       int (n+1) / 1000000 = settle n := by decide
      have := Int.toNat_of_nonneg (show 0 ≤ r+2 by omega)
      have h' := same ⟨(r+2).toNat, by omega⟩
      have row : ((r+2).toNat:Int)-2 = r := by omega
      dsimp only at h'
      rw [row] at h'
      dsimp only [start]
      rw [h,show p=1 by omega,h']
      exact Int.le_refl _
    have div : start.units ≤ (int m / 1000000).units := by
      change (round ((int (r*1000000+p)).units*scale) (1000000:Scalar).units.natAbs).units ≤
        (round ((int m).units*scale) (1000000:Scalar).units.natAbs).units
      rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
      apply ordered _ (by decide)
      simp only [scale,Nat.reducePow];omega
    unfold settle
    dsimp only
    split
    · have small : start.units.natAbs < 2^1106 := by
        have z := round_interval ((r*1000000+p)*(scale:Int)*scale) (1000000*scale)
          (-100*1048576) (100*1048576) (by decide)
          (by simp only [quantum,scale,Nat.reducePow];omega)
          (by simp only [quantum,scale,Nat.reducePow];omega)
        change (round ((int (r*1000000+p)).units*scale) (1000000:Scalar).units.natAbs).units.natAbs < _
        rw [integral _ (by omega) (by omega),million,
          show ((1000000:Int)*scale).natAbs = 1000000*scale by decide]
        simp only [scale,quantum,Nat.reducePow] at z ⊢;omega
      rw [← zero_translation start small]
      exact ordered (Int.add_le_add div (by decide)) (by decide)
    · exact div
  exact quantize_le (ordered (Int.add_le_add_right first _) (by decide))

theorem jump_full (v : Reach.Valid w b) (h : Jump b.y b.pose.row) :
    (advanceY b.y 1).ceil = b.pose.row+2 ∧
    advanceY b.y 1 = int (b.pose.row+1) + frac 1 1000000 := by
  have r := range v
  obtain ⟨_,lo,hi,nudge⟩ := jump_bound (b.pose.row+1) (by omega)
  have lower : (round (jumpEdge (b.pose.row+1)) 1).units ≤ (b.y+1).units := by
    apply ordered _ (by decide)
    simp only [Jump,jumpEdge,unit_one,Int.add_mul,Int.one_mul] at h ⊢;omega
  have higher : (b.y+1).units ≤ (int (b.pose.row+1)).units := by
    have bound := v.band.2
    change (round (b.y.units+(1:Scalar).units) 1).units ≤ (round ((b.pose.row+1)*scale) 1).units
    apply ordered _ (by decide)
    simp only [unit_one,Int.add_mul,Int.one_mul];omega
  have exactDigits : digits b.y 1 = (b.pose.row+1)*1000000 :=
    Int.le_antisymm (by rw [← hi]; exact quantize_le higher)
      (Int.le_trans lo (quantize_le lower))
  have pos : (0:Scalar) < 1 := by decide
  constructor
  · rw [(projection v 1 pos (by decide)).1,exactDigits];omega
  · change settle (digits b.y 1) = _
    rw [exactDigits,nudge]

-- One spare iteration of clearance is enough to observe its final block.
private theorem spare (w : World) (p : Pose) (n : Nat) (stop : clearance w n p < n) :
    clearance w (n+1) p = clearance w n p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [clearance] at stop
    rw [clearance,clearance.eq_2 w p n]
    split at stop <;> rename_i test
    · rw [if_pos test,if_pos test]
    · rw [if_neg test,if_neg test,ih _ (by omega)]

private theorem below {p : Pose} (free : blocked w.board p = false)
    (air : grounded w.board p = false) :
    clearance w 41 p = clearance w 41 (p.move 0 (-1))+1 := by
  have h := spare w p 41 (room p free)
  rw [clearance,if_neg (by simp [air])] at h
  exact h.symm

theorem one {p : Pose} {y : Scalar} (h : y.ceil = p.row+1) :
    p.project y = p.move 0 (-1) := by
  have e : p.piece.origin - (p.row+1) = signed p.y+(-1) := by unfold Pose.row;omega
  simp only [Pose.project,h,e,Pose.move,Pose.make,Int.add_zero,restore_coord]

private theorem down {p : Pose} (free : blocked w.board p = false) :
    signed (p.move 0 (-1)).y = signed p.y-1 := by
  have h := (row_below p (clear_y _ _ free).1).1
  simp only [Pose.row,Pose.move,Pose.make] at h ⊢;omega

private def check (b : Body) :=
  if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1

private theorem shape {d : Scalar} (hit : fallStep w b d = some c) :
    c.pose = b.pose.project (advanceY b.y d) ∧
    blocked w.board (b.pose.project (check b)) = false ∧
    c = b.recordFall (b.pose.project (advanceY b.y d)) (advanceY b.y d) := by
  let y := advanceY b.y d
  by_cases test : (blocked w.board (b.pose.project y) || blocked w.board (b.pose.project (check b)))
  · have e : fallMotion w b.pose b.y d = none := if_pos test
    rw [fallStep,e] at hit;cases hit
  · have e : fallMotion w b.pose b.y d = some (b.pose.project y,y) := if_neg test
    rw [fallStep,e] at hit
    have eq : b.recordFall (b.pose.project y) y = c := Option.some.inj hit
    rw [←eq];simp at test
    exact ⟨by unfold Body.recordFall;split <;> rfl,test.2,rfl⟩

private theorem airborne (v : Reach.Valid w b) (hit : fallStep w b 1 = some c) :
    grounded w.board b.pose = false := by
  apply Bool.eq_false_iff.mpr;intro floor
  rw [Impact.supported_edge v.band floor] at hit;cases hit

-- Even a two-row step checks the intermediate row. At the lower
-- endpoint the rounded destination itself supplies this check.
theorem full (v : Reach.Valid w b) (hit : fallStep w b 1 = some c) :
    Active w c ∧ grounded w.board b.pose = false ∧
    (signed b.pose.y - signed c.pose.y = 1 ∨ signed b.pose.y - signed c.pose.y = 2) ∧
    (clearance w 41 b.pose:Int) = signed b.pose.y - signed c.pose.y + clearance w 41 c.pose := by
  have active := (Reach.enter v (by decide) (by decide) hit).1
  have air := airborne v hit
  have first := below v.free air
  have here := (shape hit).1
  have height := projection v 1 (by decide) (by decide)
  have deeper := height.2.2.2 rfl
  refine ⟨active,air,?_⟩
  by_cases step : (advanceY b.y 1).ceil = b.pose.row+1
  · rw [here,one step,down v.free];omega
  · let p := b.pose.move 0 (-1)
    have middle : blocked w.board p = false := air
    have row : p.row = b.pose.row+1 := (row_below _ (clear_y _ _ v.free).1).1
    have next : c.pose = p.move 0 (-1) := by
      rw [← one (y:=advanceY b.y 1) (by omega),here]
      simp only [p,Pose.project,Pose.move,Pose.make,Int.add_zero,restore_coord]
    have second := below middle (show grounded w.board p = false by
      unfold grounded;rw [←next];exact active.1)
    change clearance w 41 b.pose = clearance w 41 p+1 at first
    rw [next,down middle]
    have drop : signed p.y = signed b.pose.y-1 := down v.free
    omega

-- A shorter probe cannot pass the whole probe's destination. The only
-- other possibilities are the original row and its free neighbour.
theorem fractional (v : Reach.Valid w b) (hit : fallStep w b 1 = some c)
    (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    ∃ a, fallStep w b d = some a ∧ Active w a ∧
      signed c.pose.y ≤ signed a.pose.y ∧ signed a.pose.y ≤ signed b.pose.y ∧
      (clearance w 41 b.pose:Int) = signed b.pose.y - signed a.pose.y + clearance w 41 a.pose := by
  obtain ⟨active,air,span,len⟩ := full v hit
  let y := advanceY b.y d
  let p := b.pose.project y
  have reaches : p = b.pose ∨ p = b.pose.move 0 (-1) ∨ p = c.pose := by
    obtain ⟨e,lo,_,_⟩ := projection v d pos small
    obtain ⟨f,_,hi,_⟩ := projection v 1 (by decide) (by decide)
    have le := monotone b.y d small
    have rows : y.ceil = b.pose.row ∨ y.ceil = b.pose.row+1 ∨ y.ceil = (advanceY b.y 1).ceil := by
      dsimp only [y];omega
    rcases rows with a|a|a
    · left;simp only [p,Pose.project,a,Pose.row,Int.sub_sub_self,restore_coord]
    · exact .inr (.inl (one a))
    · right;right;rw [(shape hit).1];simp only [p,Pose.project,a]
  have free : blocked w.board p = false := by
    rcases reaches with eq|eq|eq <;> rw [eq]
    · exact v.free
    · exact air
    · exact active.1
  let a := b.recordFall p y
  have goes : fallStep w b d = some a := by
    have test : ¬(blocked w.board p || blocked w.board (b.pose.project (check b))) := by
      simp [free,(shape hit).2.1]
    have e : fallMotion w b.pose b.y d = some (p,y) := if_neg test
    rw [fallStep,e];rfl
  have place : a.pose = p := by dsimp only [a,Body.recordFall];split <;> rfl
  refine ⟨a,goes,(Reach.enter v pos small goes).1,?_⟩
  rw [place]
  rcases reaches with eq|eq|eq <;> rw [eq]
  · omega
  · rw [down v.free];have := below v.free air;omega
  · omega

-- A whole step erases Spin. A subsequent step which stays in that row
-- retains the erasure. A record low has the same persistence property.
private def land (b : Body) (y : Scalar) : Body :=
  let p := b.pose.project y
  let spin := if p.y == b.pose.y then b.spin else Spin.plain
  if signed p.y < signed b.low then {b with pose:=p,y,spin,low:=p.y,turns:=0,resets:=0}
  else {b with pose:=p,y,spin}

private theorem fields (b : Body) (y : Scalar) :
    (land b y).pose = b.pose.project y ∧ (land b y).y = y := by
  unfold land;dsimp only;split <;> exact ⟨rfl,rfl⟩

private theorem record (b : Body) (y : Scalar) (row : y.ceil = (b.pose.project y).row) :
    erased b (b.recordFall (b.pose.project y) y) = land b y := by
  let p := b.pose.project y
  change -((-y.units)/(scale:Int)) = p.piece.origin - signed p.y at row
  have bound := row_range {p with y:=b.low}
  simp only [Pose.row] at bound
  have low : y > int (p.piece.origin - signed b.low) ↔ signed p.y < signed b.low := by
    change (int _).units < y.units ↔ _
    rw [integral _ (by omega) (by omega)]
    simp only [scale,Nat.reducePow] at row ⊢;omega
  dsimp only [land,erased,Body.recordFall]
  dsimp only [p] at low
  simp only [low];split <;> dsimp only <;> split <;> rfl

private theorem single {d : Scalar} (active : Active w c) (hit : fallStep w b d = some c) :
    erased b c = land b (advanceY b.y d) := by
  obtain ⟨place,_,eq⟩ := shape hit
  generalize advanceY b.y d = y at place eq ⊢
  have raw : c.y = y := by rw [eq];unfold Body.recordFall;split <;> rfl
  have row := (Window.cell active.good).2.1
  rw [raw,place] at row
  rw [eq,record b y row]

private theorem join (b : Body) (y z : Scalar)
    (first : signed (b.pose.project y).y < signed b.pose.y)
    (later : signed (b.pose.project z).y ≤ signed (b.pose.project y).y) :
    land (land b y) z = land b z := by
  have e : (b.pose.project y).y ≠ b.pose.y := by intro eq;rw [eq] at first;omega
  have f : (b.pose.project z).y ≠ b.pose.y := by intro eq;rw [eq] at later;omega
  have same : (b.pose.project y).project z = b.pose.project z := rfl
  simp only [land,(fields ..).1,same,(beq_eq_false_iff_ne ..).mpr e,(beq_eq_false_iff_ne ..).mpr f,
    Bool.false_eq_true,if_false]
  by_cases low : signed (b.pose.project y).y < signed b.low
  · rw [if_pos low,if_pos (Int.lt_of_le_of_lt later low)]
    simp only [same,ite_self]
    split
    · rfl
    · rename_i ge
      have eq : (b.pose.project z).y = (b.pose.project y).y := by
        rw [←restore_coord (b.pose.project z).y,←restore_coord (b.pose.project y).y]
        congr 1;omega
      rw [eq]
  · rw [if_neg low];simp only [same,ite_self]

-- A positive budget describes one successful full probe and the regular
-- column after it. Zero is used only for a regular, supported successor.
private def Ready (w : World) (b : Body) : Nat → Prop
  | 0 => Active w b ∧ grounded w.board b.pose
  | k+1 => Reach.Valid w b ∧ ∃ c, fallStep w b 1 = some c ∧ clearance w 41 c.pose = k

private theorem regular (h : Active w b) : Ready w b (clearance w 41 b.pose) := by
  cases floor : grounded w.board b.pose with
  | true => rw [clearance,if_pos floor];exact ⟨h,floor⟩
  | false =>
    obtain ⟨c,step,_,_,⟨bad,_⟩|⟨place,_⟩⟩ := clear_step h floor 1 (by decide) (by decide)
    · exact False.elim (bad rfl)
    rw [below h.1 floor]
    exact ⟨Reach.restored h.1 (Window.cell h.good).2.1,c,step,by rw [place]⟩

-- Decompose the capped distance into whole probes and a final fraction.
-- The uncapped excess can be arbitrarily large, including overflow.
private structure Plan (x : Scalar) (k n : Nat) (r : Scalar) (over : Bool) : Prop where
  count : n ≤ k
  part : 0 ≤ r.units ∧ r.units < (scale:Int)
  last : n = k → r.units = 0
  cost : if over then n = k ∧ (n:Int)*scale < x.units else x.units = (n:Int)*scale+r.units

private theorem advance {x r : Scalar} {k n : Nat} {over : Bool}
    (plan : Plan x (k+1) (n+1) r over) (size : k < 41) :
    ¬ x < 1 ∧ Plan (x-1) k n r over := by
  obtain ⟨count,part,last,cost⟩ := plan
  have whole : ¬ x < 1 := by
    change ¬ x.units < (1:Scalar).units;rw [unit_one]
    simp only [scale,Nat.reducePow] at part cost ⊢;split at cost <;> omega
  refine ⟨whole,by omega,part,fun eq => last (by omega),?_⟩
  split at cost <;> rename_i cond
  · rw [if_pos cond];exact ⟨by omega,(Overrun.excess_step x whole n (by omega)).mpr cost.2⟩
  · rw [if_neg cond,Overrun.subtract]
    all_goals
      change ¬ x.units < (1:Scalar).units at whole;rw [unit_one] at whole
      simp only [scale,Nat.reducePow] at whole part cost ⊢;omega

open Micro

private def finish (w : World) (dt : Scalar) (over : Bool) (s : State) :=
  if over then
    let after := {s with body:={s.body with locking:=s.body.locking+dt}}
    if after.body.locking > 30 || s.body.resets.val ≥ 15 then lock w after else after
  else s

private def tailY (y r : Scalar) := if 0 < r.units then advanceY y r else y

private def fly (s : State) (n : Nat) (r : Scalar) :=
  if n = 0 ∧ r.units = 0 then s
  else {s with body:=land s.body (tailY (stepRows n s.body.y) r)}

private theorem rows (n : Nat) (y : Scalar) :
    stepRows (n+1) y = stepRows n (advanceY y 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stepRows,ih,stepRows]

private theorem combine (s : State) (n : Nat) (r : Scalar)
    (first : signed (s.body.pose.project (advanceY s.body.y 1)).y < signed s.body.pose.y) :
    let t := {s with body:=land s.body (advanceY s.body.y 1)}
    signed (fly t n r).body.pose.y ≤ signed t.body.pose.y →
    fly t n r = fly s (n+1) r ∧ signed (fly s (n+1) r).body.pose.y ≤ signed s.body.pose.y := by
  intro t le
  let y := advanceY s.body.y 1
  have pose : t.body.pose = s.body.pose.project y := (fields ..).1
  have raw : t.body.y = y := (fields ..).2
  have eq : fly t n r = fly s (n+1) r := by
    simp only [fly,Nat.succ_ne_zero,false_and,if_false,rows,raw]
    split
    · rename_i h
      rw [h.1,stepRows,tailY,if_neg (by omega)]
    · rename_i h
      rw [fly,if_neg h] at le
      dsimp only at le
      rw [(fields ..).1,pose,raw] at le
      have j := join s.body y (tailY (stepRows n y) r) first le
      rw [(fields ..).2]
      exact congrArg (fun a => {s with body:=a}) j
  rw [pose] at le
  exact ⟨eq,by rw [←eq];exact Int.le_trans le (Int.le_of_lt first)⟩

private theorem run (w : World) (dt : Scalar) (s : State) (fuel k n : Nat) (x r : Scalar) (over : Bool)
    (space : k < fuel) (size : fuel ≤ 41) (ready : Ready w s.body k) (plan : Plan x k n r over) :
    descend w dt false fuel x s = finish w dt over (fly s n r) ∧
    signed (fly s n r).body.pose.y ≤ signed s.body.pose.y ∧
    (n = 0 ∧ r.units = 0 ∨ Active w (fly s n r).body) := by
  induction n generalizing s fuel k x with
  | zero =>
    cases fuel with
    | zero => omega
    | succ m =>
      obtain ⟨_,part,last,cost⟩ := plan
      cases over with
      | true =>
        simp only [if_true,Int.ofNat_zero,Int.zero_mul] at cost
        obtain ⟨rfl,pos⟩ := cost
        obtain ⟨active,floor⟩ := ready
        have non : ¬x ≤ 0 := by change ¬x.units ≤ (0:Scalar).units;rw [unit_zero];omega
        rw [fly,if_pos ⟨rfl,last rfl⟩,descend,if_neg non]
        dsimp only;rw [supported w s.body active.good floor]
        exact ⟨by simp only [finish,if_true,Bool.or_false],Int.le_refl _,.inr active⟩
      | false =>
        simp only [Bool.false_eq_true,if_false,Int.ofNat_zero,Int.zero_mul,Int.zero_add] at cost
        by_cases stop : r.units = 0
        · have zero : x ≤ 0 := by change x.units ≤ (0:Scalar).units;rw [unit_zero];omega
          rw [fly,if_pos ⟨rfl,stop⟩,descend,if_pos zero];exact ⟨rfl,Int.le_refl _,.inl ⟨rfl,stop⟩⟩
        have pos : 0 < x := by change (0:Scalar).units < x.units;rw [unit_zero];omega
        have small : x < 1 := by change x.units < (1:Scalar).units;rw [unit_one];omega
        cases k with
        | zero => exact False.elim (stop (last rfl))
        | succ k =>
          obtain ⟨v,c,hit,_⟩ := ready
          obtain ⟨a,go,h,_,le,_⟩ := fractional v hit x pos (Int.le_of_lt small)
          have height : advanceY s.body.y r = advanceY s.body.y x := by
            have sum : s.body.y+r = s.body.y+x := by
              change round (_ + r.units) 1 = round (_ + x.units) 1;rw [cost]
            rw [advanceY,advanceY,sum]
          have done : x-x ≤ 0 := by
            change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
            rw [Int.sub_self];decide
          rw [fly,if_neg (by simp [stop]),stepRows,tailY,if_pos (by omega),height,←single h go]
          rw [descend,if_neg (show ¬ x ≤ 0 from Int.not_le.mpr pos)]
          dsimp only;rw [if_pos small,go]
          have same : (erased s.body a).pose = a.pose := by unfold erased;split <;> rfl
          refine ⟨?_,by rw [same];exact le,.inr (by unfold erased;split <;> exact h)⟩
          cases m
          · rfl
          · dsimp only;rw [descend,if_pos done];rfl
  | succ n ih =>
    have fits := plan.count
    cases k with
    | zero => omega
    | succ k =>
      cases fuel with
      | zero => omega
      | succ m =>
        obtain ⟨v,c,hit,len⟩ := ready
        obtain ⟨active,_,span,_⟩ := full v hit
        have whole := advance plan (by omega)
        have positive : ¬x ≤ 0 := fun h => whole.1 (Int.lt_of_le_of_lt h (by decide))
        let t := {s with body:=land s.body (advanceY s.body.y 1)}
        have live : Active w t.body := by
          dsimp only [t];rw [←single active hit];unfold erased;split <;> exact active
        have next : Ready w t.body k := by
          have left : clearance w 41 t.body.pose = k := by
            dsimp only [t];rw [(fields ..).1,←(shape hit).1,len]
          rw [←left];exact regular live
        obtain ⟨fall,le,post⟩ := ih t m k (x-1) (by omega) (by omega) next whole.2
        obtain ⟨eq,lower⟩ := combine s n r (by rw [←(shape hit).1];omega) le
        refine ⟨?_,lower,.inr ?_⟩
        · rw [descend,if_neg positive];dsimp only;rw [if_neg whole.1,hit,←eq]
          change descend w dt false m (x-1) {s with body:=erased s.body c} = _
          rw [single active hit];exact fall
        · rw [←eq]
          rcases post with no|active
          · rw [fly,if_pos no];exact live
          · exact active

-- Subtracting the integral part at once agrees with spending it one
-- row at a time. The residual is exact down to a single binary64 ulp.
private theorem difference (u : Scalar) (n : Nat) (size : n < 41)
    (lo : (n:Int)*scale ≤ u.units) (hi : u.units < 64*(scale:Int)) :
    (u-int n).units = u.units-(n:Int)*scale := by
  induction n generalizing u with
  | zero =>
    have eq := zero_translation u (by simp only [scale,Nat.reducePow] at lo hi ⊢;omega)
    change (round (u.units+(int 0).units) 1).units = _ at eq
    change (round (u.units-(int 0).units) 1).units = _
    simp only [show (int 0).units = 0 by decide,Int.add_zero,Int.sub_zero,
      Int.ofNat_zero,Int.zero_mul] at eq ⊢
    exact eq
  | succ n ih =>
    have sub := Overrun.subtract u (by simp only [scale,Nat.reducePow] at lo ⊢;omega) hi
    have left := ih (u-1) (by omega)
      (by rw [sub];simp only [scale,Nat.reducePow] at lo ⊢;omega)
      (by rw [sub];simp only [scale,Nat.reducePow] at hi ⊢;omega)
    change (round (u.units-(int _).units) 1).units = _
    change (round ((u-1).units-(int _).units) 1).units = _ at left
    rw [integral _ (by omega) (by omega),sub,Int.sub_sub] at left
    rw [integral _ (by omega) (by omega),Int.ofNat_succ,Int.add_mul,Int.one_mul,Int.add_comm _ (scale:Int)]
    exact left

private def clip (x : Scalar) (k : Nat) := if int k < x then int k else x

private theorem clipped (x : Scalar) (k : Nat) (pos : ¬ x ≤ 0) (size : k < 41) :
    let u := clip x k
    let n := u.floor.toNat
    let r := u-int n
    Plan x k n r (decide (0 < x-u)) ∧ (n = 0 → r.units ≠ 0 ∨ k = 0) := by
  intro u n r
  change ¬x.units ≤ (0:Scalar).units at pos
  rw [unit_zero] at pos
  have cast := integral (k:Int) (by omega) (by omega)
  have choice : u = int k ∧ (k:Int)*scale < x.units ∨
      u = x ∧ x.units ≤ (k:Int)*scale := by
    dsimp only [u,clip];split <;> rename_i cond
    · exact .inl ⟨rfl,by rw [←cast];exact cond⟩
    · exact .inr ⟨rfl,by rw [←cast];exact Int.not_lt.mp cond⟩
  have cap : 0 ≤ u.units ∧ u.units ≤ (k:Int)*scale ∧ (u.units = 0 → k = 0) := by
    rcases choice with ⟨eq,_⟩|⟨eq,le⟩
    · rw [eq,cast];simp only [scale,Nat.reducePow];omega
    · rw [eq];omega
  have interval : n ≤ k ∧ (n:Int)*scale ≤ u.units ∧ u.units < ((n:Int)+1)*scale := by
    have whole : (n:Int) = u.units/(scale:Int) := Int.toNat_of_nonneg
      (Int.ediv_nonneg cap.1 (by decide : 0 ≤ (scale:Int)))
    simp only [scale,Nat.reducePow] at cap whole ⊢;omega
  have diff : r.units = u.units-(n:Int)*scale :=
    difference u n (by omega) interval.2.1 (by simp only [scale,Nat.reducePow] at cap ⊢;omega)
  have same : n = k → r.units = 0 := by intro eq;rw [eq] at diff interval;omega
  refine ⟨⟨interval.1,?_,same,?_⟩,?_⟩
  · simp only [scale,Nat.reducePow] at diff interval ⊢;omega
  · rcases choice with ⟨eq,lt⟩|⟨eq,_⟩
    · have excess : 0 < x-u := by
        change (0:Scalar).units < (x-u).units
        rw [unit_zero,eq]
        by_cases huge : x.units < 64*(scale:Int)
        · rw [difference x k size (Int.le_of_lt lt) huge];omega
        · have lower := round_lower (x.units-(int k).units) 1 1 (by decide) (by decide)
          change 0 < (round (x.units-(int k).units) 1).units
          rw [cast] at lower ⊢
          simp only [scale,quantum,Nat.reducePow] at huge lower ⊢;omega
      have exactK : n = k := by
        rw [eq,cast] at interval;simp only [scale,Nat.reducePow] at interval;omega
      rw [if_pos (decide_eq_true excess),exactK];exact ⟨rfl,lt⟩
    · have no : ¬ 0 < x-u := by
        rw [eq];change ¬ (0:Scalar).units < (round (x.units-x.units) 1).units
        rw [Int.sub_self];decide
      rw [if_neg (by simp [no])];rw [eq] at diff;omega
  · intro eq;rw [eq] at diff;simp only [Int.ofNat_zero,Int.zero_mul] at diff;omega

private def batch (y : Scalar) : Nat → Scalar
  | 0 => y
  | 1 => advanceY y 1
  | n+2 => advanceY (advanceY y 1) (int (n+1:Int))

private theorem batched (v : Reach.Valid w b) (n : Nat) (small : n < 41) :
    stepRows n b.y = batch b.y n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      have height := range v
      have band := v.band
      rw [rows,batch]
      apply batch_rows <;> simp only [Reach.Band,scale,Nat.reducePow] at band ⊢ <;> omega

-- Model the positive-clearance shortcut in process_gravity, followed by
-- the caller's lock. The caller does not inspect the scratch grounded bit.
def fast (w : World) (s : State) (dt x : Scalar) (k : Nat) :=
  if x ≤ 0 then s else
  let u := clip x k
  let n := u.floor.toNat
  let y := tailY (batch s.body.y n) (u-int n)
  let b := s.body.recordFall (s.body.pose.project y) y
  finish w dt (decide (0 < x-u)) {s with body:=erased s.body b}

theorem accelerate {s : State} (v : Reach.Valid w s.body) (hit : fallStep w s.body 1 = some c)
    (dt x : Scalar) :
    descend w dt false 41 x s = fast w s dt x (clearance w 41 c.pose+1) := by
  let k := clearance w 41 c.pose+1
  have size : k < 41 := by
    have first := full v hit
    have start := room _ v.free
    dsimp only [k];omega
  have ready : Ready w s.body k := ⟨v,c,hit,rfl⟩
  by_cases stop : x ≤ 0
  · rw [descend,if_pos stop,fast,if_pos stop]
  obtain ⟨plan,nonzero⟩ := clipped x k stop size
  obtain ⟨result,_,post⟩ := run w dt s 41 k _ _ _ _ size (by decide) ready plan
  have moved : ¬ ((clip x k).floor.toNat = 0 ∧
      (clip x k-int (clip x k).floor.toNat).units = 0) := by
    rintro ⟨eq,zero⟩;exact (nonzero eq).elim (fun h => h zero) (by dsimp only [k];omega)
  have good := (post.resolve_left moved).good
  rw [fly,if_neg moved,batched v _ (Nat.lt_of_le_of_lt plan.count size)] at result good
  have row := (Window.cell good).2.1
  dsimp only at row
  rw [(fields ..).2,(fields ..).1] at row
  rw [fast,if_neg stop];dsimp only;rw [record _ _ row];exact result

-- The prefix stores room - first + 1. This positive budget also
-- excludes the force-lock override at departure, regardless of resets.
def steps (w : World) (b c : Body) :=
  let first := signed b.pose.y - signed c.pose.y
  ((clearance w 41 b.pose:Int) - first + 1).toNat

theorem budget (v : Reach.Valid w b) (hit : fallStep w b 1 = some c) :
    steps w b c = clearance w 41 c.pose + 1 ∧
    0 < steps w b c ∧ steps w b c ≤ clearance w 41 b.pose := by
  obtain ⟨_,_,cross,len⟩ := full v hit
  have eq : (clearance w 41 b.pose:Int) - (signed b.pose.y - signed c.pose.y) + 1 =
      ((clearance w 41 c.pose + 1:Nat):Int) := by omega
  have same : steps w b c = clearance w 41 c.pose + 1 := by
    unfold steps;dsimp only;rw [eq];rfl
  rw [same];rcases cross with one|two <;> omega

theorem first_wait {s : State} {d : Fin 10} (v : Reach.Valid w s.body)
    (hit : fallStep w s.body 1 = some c) (on : s.done = false) (cut : legalCut s d) :
    let stop := endTick s d
    let dt := duration s d
    let t := {s with now:=Fin.ofNat' stop (by decide),safe:=cap 7 (s.safe.val-1)}
    let q := fast w t dt (fallDistance w s dt false) (steps w s.body c)
    gravity w s d =
      if stop % 50 == 0 && stop / 50 > 7200 then {q with gravity:=s.gravity+increment} else q := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  have step := accelerate (s:=t) v hit (duration s d) (fallDistance w s (duration s d) false)
  simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,
    airborne v hit,Bool.and_false,(budget v hit).1]
  dsimp only [t] at step
  rw [step]

/- square_bounds / square_debt. The phase account starts at the
   *result* of a hypothetical whole probe. This also covers a stalled
   imported height, and a first probe which crosses two rows. -/
namespace Stride

variable {s q : State} {i : Int}

def cell (b : Body) := max 1 (digits b.y 1 % 1000000)

private theorem identify (p : Micro.Phase b i false) : cell b = i := by
  obtain ⟨lo,hi⟩ := row_range b.pose
  have l := p.lo
  have u := p.hi
  have whole : Step 1 1000000 1000000 41000000 := by unfold Step;decide
  obtain ⟨k,a,z,eq⟩ := p.exact.quantize (by omega) (by omega) whole
  unfold cell digits
  rw [eq];omega

private theorem grid (v : Reach.Valid w b) :
    let y := advanceY b.y 1
    1 ≤ cell b ∧ cell b < 1000000 ∧ Near y ((y.ceil-1)*1000000+cell b) := by
  let m := digits b.y 1
  let r := m/1000000+1
  obtain ⟨eq,lo,hi,_⟩ := projection v 1 (by decide) (by decide)
  have range' := range v
  have row : (advanceY b.y 1).ceil = r := eq
  have nudge := Near.unscale r (m%1000000) (by omega) (by omega) (by omega) (by omega)
  rw [show (r-1)*1000000+m%1000000 = m by dsimp only [r];omega] at nudge
  dsimp only
  rw [row]
  exact ⟨by unfold cell;omega,by unfold cell;omega,nudge⟩

-- A record is tested at the destination of each successful probe, not
-- once at the beginning of a wait. Downward motion makes this composable.
def Descent (b c : Body) :=
  signed c.pose.y ≤ signed b.pose.y ∧
  (signed b.low ≤ signed c.pose.y → c.low = b.low ∧ b.turns.val ≤ c.turns.val)

private theorem Descent.refl (b : Body) : Descent b b :=
  ⟨Int.le_refl _,fun _ => ⟨rfl,Nat.le_refl _⟩⟩

private theorem Descent.then {a : Body} (h : Descent a b) (j : Descent b c) : Descent a c := by
  refine ⟨Int.le_trans j.1 h.1,fun old => ?_⟩
  obtain ⟨eq,first⟩ := h.2 (Int.le_trans old j.1)
  obtain ⟨after,last⟩ := j.2 (by rwa [eq])
  exact ⟨after.trans eq,Nat.le_trans first last⟩

private theorem progress {d : Scalar} (a : Active w c) (hit : fallStep w b d = some c)
    (down : signed c.pose.y ≤ signed b.pose.y) : Descent b c := by
  refine ⟨down,fun old => ?_⟩
  rcases (Natural.Power.record a hit).2 with ⟨fresh,_⟩|⟨_,low,same,_⟩
  · omega
  · exact ⟨low,by rw [same];exact Nat.le_refl _⟩

theorem whole (v : Reach.Valid w b) (hit : fallStep w b 1 = some c) :
    Micro.Phase c (cell b) false ∧ cell c = cell b ∧ Descent b c := by
  obtain ⟨act,_,moved,_⟩ := full v hit
  obtain ⟨_,height,inside,_⟩ := Reach.normalized v.band (by decide) (by decide) hit
  obtain ⟨l,u,near⟩ := grid v
  rw [←height,inside.cell.2.1] at near
  have p : Micro.Phase c (cell b) false := ⟨l,u,inside,near⟩
  exact ⟨p,identify p,progress act hit (by omega)⟩

-- Keep the fields that survive even a record. A stalled raw start is
-- the only way to finish a positive whole probe off the microcell grid.
def Grid (b : Body) := Micro.Phase b (cell b) false

-- Before the very first whole probe the high endpoint still owns
-- its extra row. Do not wrap 1000000 to a fictitious phase at launch.
def lead (b : Body) := max 1 (digits b.y 1-b.pose.row*1000000)

theorem Grid.lead_eq (p : Grid b) : lead b = cell b := by
  have bounds := row_range b.pose
  have l := p.lo
  have u := p.hi
  have whole : Step 1 1000000 1000000 41000000 := by unfold Step;decide
  obtain ⟨k,a,z,eq⟩ := p.exact.quantize (by omega) (by omega) whole
  unfold lead digits;rw [eq];omega

theorem first_cost (v : Reach.Valid w b) (hit : fallStep w b 1 = some c) :
    lead b ≤ cell b + (signed b.pose.y-signed c.pose.y-1)*1000000 := by
  obtain ⟨_,height,inside,_,kind⟩ := Reach.normalized v.band (by decide) (by decide) hit
  have row := inside.cell.2.1
  rw [height] at row
  have step := (projection v 1 (by decide) (by decide)).1
  have distance : c.pose.row-b.pose.row = signed b.pose.y-signed c.pose.y := by
    simp only [Pose.row,kind];omega
  have move := (full v hit).2.2.1
  unfold lead cell;omega

-- A successful probe that sets a record clears both local counters,
-- never the lifetime count. A stalled raw probe tests no record.
def Counters (b c : Body) :=
  (signed c.pose.y < signed b.low ∧ c.low = c.pose.y ∧ c.turns = 0 ∧ c.resets = 0) ∨
  ((signed b.low ≤ signed c.pose.y ∨ c.pose.y = b.pose.y) ∧
    c.low = b.low ∧ c.turns = b.turns ∧ c.resets = b.resets)

private theorem unchanged (b : Body) : Counters b b := .inr ⟨.inr rfl,rfl,rfl,rfl⟩

structure Course (b c : Body) : Prop where
  down : Descent b c
  low : signed c.low ≤ signed b.low
  total : c.total = b.total
  kind : c.pose.piece = b.pose.piece
  rot : c.pose.rot = b.pose.rot
  phase : (c.pose = b.pose ∧ c.y = b.y) ∨ Grid c
  counters : Counters b c

theorem Course.refl (b : Body) : Course b b :=
  ⟨Descent.refl _,Int.le_refl _,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,unchanged _⟩

theorem Grid.copy (h : Grid b) (row : c.pose.row = b.pose.row) (y : c.y = b.y) : Grid c := by
  obtain ⟨lo,hi,inside,near⟩ := h
  constructor <;> simp only [Interior,cell,row,y] at * <;> assumption

theorem Course.grid (h : Course b c) (p : Grid b) : Grid c :=
  h.phase.elim (fun e => p.copy (by rw [e.1]) e.2) id

private theorem Course.then {a : Body} (u : Course a b) (v : Course b c) : Course a c := by
  refine ⟨u.down.then v.down,Int.le_trans v.low u.low,v.total.trans u.total,v.kind.trans u.kind,
    v.rot.trans u.rot,?_,?_⟩
  · rcases u.phase with ⟨p,y⟩|g
    · exact v.phase.imp_left fun e => ⟨e.1.trans p,e.2.trans y⟩
    · exact .inr (v.grid g)
  rcases v.counters with ⟨fresh,reset⟩|⟨old,low,turns,resets⟩
  · exact .inl ⟨Int.lt_of_lt_of_le fresh u.low,reset⟩
  rcases u.counters with ⟨fresh,l,t,r⟩|⟨keep,l,t,r⟩
  · have le := v.down.1
    have eq : c.pose.y = b.pose.y := by
      rcases old with ge|eq
      · rw [l] at ge
        simpa only [restore_coord] using congrArg coord (Int.le_antisymm le ge)
      · exact eq
    exact Or.inl ⟨by rwa [eq],low.trans (l.trans eq.symm),turns.trans t,resets.trans r⟩
  · refine .inr ⟨?_,low.trans l,turns.trans t,resets.trans r⟩
    rcases old with ge|eq
    · left;rwa [←l]
    · rwa [eq]

private theorem course {d : Scalar} (a : Active w c) (hit : fallStep w b d = some c)
    (down : Descent b c) (p : Micro.Phase c i false) : Course b c := by
  have low := (Natural.Power.record a hit).2
  have gr : Grid c := by unfold Grid;rw [identify p];exact p
  refine ⟨down,by rcases low with ⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e] <;> omega,?_,?_,?_,.inr gr,
    low.imp_right (fun h => ⟨.inl h.1,h.2⟩)⟩
  all_goals rw [(shape hit).2.2];unfold Body.recordFall;split <;> rfl

theorem slam_course (v : Reach.Valid w b) (n : Nat) :
    cell (slam w n b) = cell b ∧ Course b (slam w n b) := by
  induction n generalizing b with
  | zero => exact ⟨rfl,Course.refl b⟩
  | succ n ih =>
    rw [slam]
    cases hit : fallStep w b 1 with
    | none => exact ⟨rfl,Course.refl b⟩
    | some c =>
      obtain ⟨p,eq,down⟩ := whole v hit
      have a := (full v hit).1
      obtain ⟨last,more⟩ := ih (Reach.restored a.1 p.inside.cell.2.1)
      exact ⟨last.trans eq,(course a hit down p).then more⟩

theorem slammed (v : Reach.Valid w b) (n : Nat) :
    cell (slam w n b) = cell b ∧ Descent b (slam w n b) :=
  (slam_course v n).imp_right Course.down

theorem rotation (v : Reach.Valid w b) (square : b.pose.piece = .o) (r : Rotation)
    {p : Pose} {n : Nat} (ok : turn w.board b.pose r b.lowerKick = some (p,n)) :
    cell (b.turn w p n) = cell b ∧ Descent b (b.turn w p n) := by
  have test : n = 1 := by
    unfold turn at ok
    have entry := (Reach.found ok).1
    simp [kicks,square,List.enum,List.enumFrom] at entry
    exact entry.2
  have same := (Reach.tests v.free ok).2.2.1 (by omega)
  have band := v.band
  have bounds := range v
  have add := zero_translation b.y (by simp only [Reach.Band,scale,Nat.reducePow] at band ⊢;omega)
  have exact : digits (b.y+int 0) 1 = digits b.y 1 := by
    have eq : (b.y+int 0)+1 = b.y+1 := by
      change round ((b.y+int 0).units+_) 1 = round (b.y.units+_) 1
      rw [add]
    unfold digits;rw [eq]
  simp only [cell,Descent,Body.turn,Body.moved,Body.resetDelay,test,Nat.lt_irrefl,
    decide_False,Bool.false_and,if_false,same,Int.sub_self]
  split <;> simp [exact,cap,same] <;> omega

-- A conservative quantization of the unprojected distance, in
-- microcells. A whole probe translates this lower endpoint exactly.
def quantize (u : Int) := (10000000000*u+4999*scale)/(10000*(scale:Int))

-- m counts regular rows, deliberately excluding a possible extra row
-- on the raw first probe. Within 1/4 microcell above an integer the
-- carry cannot exceed it, even starting at cell 999999.
def Flight (b c : Body) (x : Scalar) :=
  ∃ m : Int, m ≤ signed b.pose.y - signed c.pose.y ∧
    cell b + quantize x.units ≤ cell c + m*1000000 ∧
    ∀ t : Int, 4000000*(x.units-t*scale) ≤ (scale:Int) → m ≤ t

-- Separate the two rounding margins. The Rust minimum is padded
-- by .4999; the actual sum still has .49995 available on the narrow
-- 2^-36 lattice. An endpoint subtraction can straddle the former.
def sharp (u : Int) := (100000000000*u+49995*scale)/(100000*(scale:Int))

def Paid (b c : Body) (x : Scalar) :=
  lead b + sharp x.units ≤ cell c + (signed b.pose.y-signed c.pose.y)*1000000

private theorem sharp_digits {x : Scalar} (p : Micro.Phase b i false)
    (l : 0 < x.units) (u : x.units < (scale:Int)) :
    (b.pose.row-1)*1000000+i + sharp x.units ≤ digits b.y x := by
  have range := row_range b.pose
  have low := p.lo
  have high := p.hi
  have t := p.exact.tight
  rw [show pad false = 0 by decide] at t
  let a := (b.y.units+x.units)/(fine:Int)
  have sum := round_lattice 1038 (by decide) (b.y.units+x.units) 1 a (a+1) (by decide)
    (by simp only [pad,scale,fine,Nat.reducePow] at t u ⊢;omega)
    (by simp only [a,fine,Nat.reducePow];omega) (by simp only [a,fine,Nat.reducePow];omega)
  change a*(fine:Int) ≤ (b.y+x).units ∧ (b.y+x).units ≤ (a+1)*fine at sum
  have prod := precision ((b.y+x).units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [a,pad,scale,fine,Nat.reducePow] at t sum u ⊢;omega)
  change _ ≤ ((b.y+x)*1000000).units*_ ∧ ((b.y+x)*1000000).units*_ ≤ _ at prod
  rw [million] at prod
  have half : (frac 1 2).units = (↑(2^1073:Nat):Int) := by decide
  have last := precision (((b.y+x)*1000000).units+(frac 1 2).units) 1 (by decide)
    (by simp only [a,pad,scale,quantum,fine,Nat.reducePow] at t sum prod u half ⊢;omega)
  change _ ≤ ((b.y+x)*1000000+frac 1 2).units*_ ∧ _ at last
  change _ ≤ ((b.y+x)*1000000+frac 1 2).units/(scale:Int)
  simp only [a,pad,sharp,scale,quantum,fine,Nat.reducePow] at t sum prod u half last ⊢;omega

private theorem fractional_cost {x : Scalar} (p : Micro.Phase b i false)
    (v : Reach.Valid w b) (pos : 0 < x) (small : x < 1) (hit : fallStep w b x = some c) :
    Paid b c x := by
  let m := digits b.y x
  obtain ⟨_,height,inside,_,kind⟩ := Reach.normalized v.band pos (Int.le_of_lt small) hit
  have row := inside.cell.2.1
  rw [height,(projection v _ pos (Int.le_of_lt small)).1] at row
  have size := row_range c.pose
  have exact := Near.unscale c.pose.row (m%1000000) (by omega) (by omega) (by omega) (by omega)
  rw [show (c.pose.row-1)*1000000+m%1000000 = digits b.y x by dsimp only [m];omega] at exact
  have last : Micro.Phase c (max 1 (m%1000000)) false :=
    ⟨by omega,by omega,inside,by rw [height];exact exact⟩
  have g : Grid b := by unfold Grid;rw [identify p];exact p
  have distance : c.pose.row-b.pose.row = signed b.pose.y-signed c.pose.y := by
    simp only [Pose.row,kind];omega
  have lo := sharp_digits p (by rw [←unit_zero];exact pos) (by rw [←unit_one];exact small)
  rw [Paid,g.lead_eq,identify p,identify last];dsimp only [m];omega

-- Count the unnudged carry m. A zero remainder is promoted to cell
-- one only *after* that carry; a long wait rounds just one remainder.
def Measured (b c : Body) (x : Scalar) :=
  ∃ k m : Int, quantize x.units ≤ k ∧ k ≤ -quantize (-x.units) ∧
    m ≤ signed b.pose.y-signed c.pose.y ∧
    let j := cell b+k-m*1000000
    0 ≤ j ∧ j < 1000000 ∧ cell c = max 1 j

theorem Measured.flight {x : Scalar} (f : Measured b c x) : Flight b c x := by
  obtain ⟨k,m,lo,hi,rows,rem⟩ := f
  dsimp only at rem
  refine ⟨m,rows,by omega,?_⟩
  intro t bound
  have top : cell b < 1000000 := by unfold cell;omega
  simp only [quantize,scale,Nat.reducePow] at hi bound;omega

private theorem fraction {x : Scalar} (p : Micro.Phase b i false)
    (v : Reach.Valid w b) (pos : 0 < x) (small : x < 1) (hit : fallStep w b x = some c) :
    Course b c ∧ Measured b c x := by
  have lower : 0 < x.units := by change (0:Scalar).units < _ at pos;rwa [unit_zero] at pos
  have upper : x.units < (scale:Int) := by change _ < (1:Scalar).units at small;rwa [unit_one] at small
  have dist : Step x (quantize x.units) (-quantize (-x.units)) := by
    simp only [Step,quantize,Micro.margin,if_false,scale,Nat.reducePow]
    simp only [scale,Nat.reducePow] at upper;omega
  obtain ⟨k,l,u,pose,g,_⟩ := p.fall w (clear_y _ _ v.free).1 pos (Int.le_of_lt small) dist hit
  have step := Reach.enter v pos (Int.le_of_lt small) hit
  have lo := p.lo
  have hi := p.hi
  have a := dist.1
  have z := dist.2.1
  have moved : signed c.pose.y = if i+k < 1000000 then signed b.pose.y else signed b.pose.y-1 := by
    rw [pose];split
    · rfl
    · exact down v.free
  refine ⟨course step.1 hit (progress step.1 hit (by split at moved <;> omega)) g,
    k,signed b.pose.y-signed c.pose.y,l,u,Int.le_refl _,?_⟩
  rw [identify p,identify g]
  dsimp only [Micro.next]
  split at moved <;> rw [moved] <;> split <;> omega

private theorem Measured.succ {a : Body} {x : Scalar} (f : Measured b c (x-1))
    (step : signed b.pose.y < signed a.pose.y) (same : cell b = cell a)
    (sub : (x-1).units = x.units-scale) : Measured a c x := by
  obtain ⟨k,m,lo,hi,rows,rem⟩ := f
  rw [same] at rem
  rw [sub] at lo hi
  refine ⟨k+1000000,m+1,?_,?_,by omega,?_⟩
  · simp only [quantize,scale,Nat.reducePow] at lo ⊢;omega
  · simp only [quantize,scale,Nat.reducePow] at hi ⊢;omega
  · dsimp only at rem ⊢
    rwa [show cell a+(k+1000000)-(m+1)*1000000 = cell a+k-m*1000000 by omega]

-- A live blocked wait only adds to the lock timer. In particular
-- even a blocked *fractional* probe has not spent any phase.
private theorem blocked_wait (w : World) (dt : Scalar) (force : Bool) (n : Nat) (x : Scalar)
    (pos : ¬x ≤ 0) (miss : fallStep w s.body (if x < 1 then x else 1) = none)
    (live : (descend w dt force (n+1) x s).done = false) :
    (descend w dt force (n+1) x s).body = {s.body with locking:=s.body.locking+dt} := by
  rw [descend,if_neg pos] at live ⊢
  dsimp only at live ⊢;rw [miss] at live ⊢
  dsimp only at live ⊢;split at live
  · cases live
  · rw [if_neg ‹_›]

private def Result (w : World) (b c : Body) (x : Scalar) (fuel : Nat) :=
  Course b c ∧ ((cell c = cell b ∧ grounded w.board c.pose ∧
      (1 < signed b.pose.y-signed c.pose.y ∨ lead b ≤ cell c)) ∨
    (x.units ≤ (fuel:Int)*scale ∧ Measured b c x ∧ Paid b c x))

private theorem prepend {x : Scalar} {a : Body} {n : Nat}
    (tail : Result w b c (x-1) n) (short : n < 41) (one : ¬x < 1)
    (step : signed b.pose.y < signed a.pose.y) (same : cell b = cell a)
    (down : Course a b) (grid : Grid b)
    (paid : lead a ≤ cell a + (signed a.pose.y-signed b.pose.y-1)*1000000) :
    Result w a c x (n+1) := by
  refine ⟨down.then tail.1,?_⟩
  rcases tail.2 with ⟨eq,floor,_⟩|⟨small,f,cost⟩
  · have := tail.1.down.1
    exact .inl ⟨eq.trans same,floor,by omega⟩
  have size := Int.not_lt.mp (mt (Overrun.excess_step x one n short).mpr (Int.not_lt.mpr small))
  have sub := Overrun.subtract x (by change ¬_ < (1:Scalar).units at one;rw [unit_one] at one;omega)
    (by simp only [scale,Nat.reducePow] at size ⊢;omega)
  refine .inr ⟨size,f.succ step same sub,?_⟩
  rw [Paid,grid.lead_eq,sub] at cost
  simp only [Paid,sharp,scale,Nat.reducePow] at cost ⊢;omega

private theorem first_probe {dt x : Scalar} {n : Nat}
    (v : Reach.Valid w s.body) (hit : fallStep w s.body 1 = some c)
    (size : n < 41) (space : clearance w 41 s.body.pose ≤ n) (one : ¬x < 1)
    (live : (descend w dt false (n+1) x s).done = false)
    (more : ∀ {i : Int} (t : State) (y : Scalar), Micro.Phase t.body i false →
      blocked w.board t.body.pose = false → n ≤ 41 → clearance w 41 t.body.pose < n →
      0 ≤ y.units → (descend w dt false n y t).done = false →
      Result w t.body (descend w dt false n y t).body y n) :
    Result w s.body (descend w dt false (n+1) x s).body x (n+1) ∧
    signed (descend w dt false (n+1) x s).body.pose.y < signed s.body.pose.y := by
  obtain ⟨phase,_,down⟩ := whole v hit
  obtain ⟨act,_,span,len⟩ := full v hit
  have lower : 0 ≤ x.units-(1:Scalar).units := by change ¬x.units < (1:Scalar).units at one;omega
  have after : 0 ≤ (x-1).units := Int.le_trans (by decide : (0:Int) ≤ (round 0 1).units)
    (round_le (Int.le_refl _) lower (by decide))
  have pos : ¬x ≤ 0 := fun h => one (Int.lt_of_le_of_lt h (by decide))
  rw [descend,if_neg pos] at live ⊢;dsimp only at live ⊢;rw [if_neg one,hit] at live ⊢
  let t := {s with body:=erased s.body c}
  change (descend w dt false n (x-1) t).done = false at live
  have next : Micro.Phase t.body (cell s.body) false := by
    dsimp only [t,erased];split <;> exact ⟨phase.lo,phase.hi,phase.inside,phase.exact⟩
  have pose : t.body.pose = c.pose := by dsimp only [t,erased];split <;> rfl
  have keep : Course s.body t.body := by
    have h := course act hit down phase
    dsimp only [t,erased];split <;> exact ⟨h.down,h.low,h.total,h.kind,h.rot,
      h.phase.imp_right (fun g => g.copy rfl rfl),h.counters⟩
  have later := more t (x-1) next (by rw [pose];exact act.1) (by omega)
    (by rw [pose];omega) after live
  have g : Grid t.body := by unfold Grid;rw [identify next];exact next
  have step : signed t.body.pose.y < signed s.body.pose.y := by rw [pose];omega
  exact ⟨prepend later size one step (identify next) keep g (by rw [pose];exact first_cost v hit),
    Int.lt_of_le_of_lt later.1.down.1 step⟩

private theorem regular_wait (w : World) (s : State) (dt : Scalar) (n : Nat) (x : Scalar)
    (p : Micro.Phase s.body i false) (free : blocked w.board s.body.pose = false)
    (size : n ≤ 41) (space : clearance w 41 s.body.pose < n) (pos : 0 ≤ x.units)
    (live : (descend w dt false n x s).done = false) :
    Result w s.body (descend w dt false n x s).body x n := by
  induction n generalizing s x i with
  | zero => omega
  | succ n ih =>
    by_cases stop : x ≤ 0
    · rw [descend,if_pos stop]
      change x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop
      have span : 1 ≤ cell s.body ∧ cell s.body < 1000000 := by unfold cell;omega
      have g : Grid s.body := by unfold Grid;rw [identify p];exact p
      refine ⟨Course.refl _,.inr ⟨?_,⟨0,0,?_,?_,by omega,?_⟩,?_⟩⟩ <;>
        simp only [Paid,g.lead_eq,sharp,quantize,scale,Nat.reducePow] <;> omega
    have v := Reach.restored free p.inside.cell.2.1
    cases air : grounded w.board s.body.pose with
    | true =>
      have same := blocked_wait _ _ _ _ _ stop (grounded_stop _ _ p.inside air _) live
      have g : Grid s.body := by unfold Grid;rw [identify p];exact p
      rw [same];exact ⟨⟨Descent.refl _,Int.le_refl _,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,unchanged s.body⟩,
        .inl ⟨rfl,air,.inr (by rw [g.lead_eq];exact Int.le_refl _)⟩⟩
    | false =>
      by_cases short : x < 1
      · obtain ⟨c,hit,_⟩ := interior_clear w _ p.inside free air x
          (Int.lt_of_not_ge stop) (Int.le_of_lt short)
        obtain ⟨down,f⟩ := fraction p v (Int.lt_of_not_ge stop) short hit
        have small : x.units ≤ (↑(n+1:Nat):Int)*scale := by
          change _ < (1:Scalar).units at short;rw [unit_one] at short
          simp only [scale,Nat.reducePow] at short ⊢;omega
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        rw [descend,if_neg stop];dsimp only;rw [if_pos short,hit]
        dsimp only
        have moved : Course s.body (erased s.body c) := by
          dsimp only [erased];split <;> exact ⟨down.down,down.low,down.total,down.kind,down.rot,
            down.phase.imp_right (fun g => g.copy rfl rfl),down.counters⟩
        have measured : Measured s.body (erased s.body c) x := by unfold erased;split <;> exact f
        have cost : Paid s.body (erased s.body c) x := by
          unfold erased;split <;> exact fractional_cost (c:=c) p v (Int.lt_of_not_ge stop) short hit
        cases n with
        | zero => rw [descend];exact ⟨moved,.inr ⟨small,measured,cost⟩⟩
        | succ n => rw [descend,if_pos empty];exact ⟨moved,.inr ⟨small,measured,cost⟩⟩
      obtain ⟨c,hit,_⟩ := interior_clear w _ p.inside free air 1 (by decide) (by decide)
      exact (first_probe v hit (by omega) (by omega) short live ih).1

-- Even a defective first probe can stall above support. It makes no
-- vertical edge. Every other blocked wait has reached real support.
def Rest (w : World) (b c : Body) :=
  cell c = cell b ∧ (c.pose.y = b.pose.y ∨ grounded w.board c.pose)

private theorem logged (v : Reach.Valid w s.body) (dt x : Scalar) (one : 1 ≤ x)
    (live : (descend w dt false 41 x s).done = false) :
    let c := (descend w dt false 41 x s).body
    c = {s.body with locking:=s.body.locking+dt} ∨
      Result w s.body c x 41 ∧ signed c.pose.y < signed s.body.pose.y := by
  have big : ¬x < 1 := Int.not_lt.mpr one
  cases hit : fallStep w s.body 1 with
  | none =>
    have pos : ¬x ≤ 0 := fun h => big (Int.lt_of_le_of_lt h (by decide))
    have same := blocked_wait w dt false 40 x pos (by rwa [if_neg big]) live
    exact Or.inl same
  | some c =>
    have space := room _ v.free
    exact Or.inr (first_probe (n:=40) v hit (by decide) (by omega) big live
      (fun t y => regular_wait w t dt 40 y))

theorem measured_wait (v : Reach.Valid w s.body) (dt x : Scalar) (one : 1 ≤ x)
    (live : (descend w dt false 41 x s).done = false) :
    let c := (descend w dt false 41 x s).body
    Course s.body c ∧ (Rest w s.body c ∨ Measured s.body c x) := by
  rcases logged v dt x one live with same|⟨⟨down,rest|flight⟩,_⟩
  · dsimp only;rw [same]
    exact ⟨⟨Descent.refl _,Int.le_refl _,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,unchanged s.body⟩,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨down,.inl ⟨rest.1,.inr rest.2.1⟩⟩
  · exact ⟨down,.inr flight.2.1⟩

theorem wait (v : Reach.Valid w s.body) (dt x : Scalar) (one : 1 ≤ x)
    (live : (descend w dt false 41 x s).done = false) :
    let c := (descend w dt false 41 x s).body
    Descent s.body c ∧ (Rest w s.body c ∨ Flight s.body c x) :=
  (measured_wait v dt x one live).imp Course.down (fun h => h.imp_right Measured.flight)

theorem cell_range (b : Body) : 1 ≤ cell b ∧ cell b < 1000000 := by
  unfold cell;omega

-- The exact O shape constrains the origin to [-1,36].
private theorem square_range (v : Reach.Valid w b) (square : b.pose.piece = .o) :
    -1 ≤ signed b.pose.y ∧ signed b.pose.y ≤ 36 := by
  have ok := v.free
  simp [blocked,Pose.cells,square,Kind.shape,orient,occupied] at ok;omega

-- The Rust guard budgets to absolute height 40 from the original
-- height. At any later departure which has not climbed above it, this
-- buys at least one more whole probe than the maximum possible gap.
theorem soft_bound (v : Reach.Valid w b) (square : b.pose.piece = .o)
    (down : signed c.pose.y ≤ signed b.pose.y) {x : Scalar}
    (far : 40*(scale:Int) ≤ b.y.units+x.units) :
    (signed c.pose.y+2)*scale ≤ x.units := by
  have start := v.band.2
  simp [Pose.row,Kind.origin,square,scale] at start far ⊢;omega

theorem soft (v' : Reach.Valid w c) (square : c.pose.piece = .o)
    {x : Scalar} (far : (signed b.pose.y+2)*scale ≤ x.units) (motion : Rest w b c ∨ Flight b c x) :
    Rest w b c := by
  apply motion.resolve_right
  rintro ⟨m,rows,lower,_⟩
  have floor := square_range v' square
  have start := cell_range b
  have stop := cell_range c
  simp only [quantize,scale,Nat.reducePow] at lower far;omega

-- Natural rate, in twentieths of a row per beat. It is the rate
-- before rounding a particular pair of clock endpoints. Above 400G
-- all approaches are blocked, so cap only the value being compared.
def rate (s : State) :=
  2*min s.gravity.units (400*(scale:Int)) + ((s.body.turns.val-30:Nat):Int)*scale

theorem rising (update : q.gravity = s.gravity ∨ q.gravity = s.gravity+increment)
    (pos : 0 ≤ s.gravity.units) :
    min s.gravity.units (400*(scale:Int)) ≤ min q.gravity.units (400*(scale:Int)) := by
  rcases update with same|added
  · rw [same];exact Int.le_refl _
  rw [added]
  have grow : 0 ≤ increment.units := by decide
  by_cases small : s.gravity.units ≤ 400*(scale:Int)
  · have exact := zero_translation s.gravity (by simp only [scale,Nat.reducePow] at small ⊢;omega)
    have step : (s.gravity+int 0).units ≤ (s.gravity+increment).units := by
      apply round_le _ _ (by decide) <;> rw [show (int 0).units = 0 by decide] <;> omega
    rw [exact] at step;omega
  · have step : 400*(scale:Int) ≤ (s.gravity+increment).units :=
      Int.le_trans (by decide : (400:Int)*scale ≤ (round (400*scale) 1).units)
        (round_le (by decide) (by omega) (by decide))
    omega

theorem increasing (down : Descent s.body q.body) (old : signed s.body.low ≤ signed q.body.pose.y)
    (update : q.gravity = s.gravity ∨ q.gravity = s.gravity+increment)
    (pos : 0 ≤ s.gravity.units) : rate s ≤ rate q := by
  have boost := (down.2 old).2
  have up := rising update pos
  unfold rate
  exact Int.add_le_add (by omega) (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))

def stride (p : Scalar) := p.ceil.toNat
def target (p : Scalar) := (stride p:Int)*scale

private theorem ceiling {p : Scalar} (one : 1 ≤ p) :
    0 < stride p ∧ p.units ≤ target p ∧ target p < p.units + scale := by
  change (1:Scalar).units ≤ _ at one
  rw [unit_one] at one
  have eq : p.ceil = -(-p.units/(scale:Int)) := rfl
  have pos : 1 ≤ p.ceil := by simp only [eq,scale,Nat.reducePow] at one ⊢;omega
  have exact := Int.toNat_of_nonneg (show 0 ≤ p.ceil by omega)
  refine ⟨by unfold stride;omega,?_⟩
  rw [target,stride,exact,eq]
  simp only [scale,Nat.reducePow];omega

-- A pointwise numerical check on the *unprojected* distance only:
-- ±1/4 microcell per whole wait, including multi-beat durations.
def Accurate (s : State) (n : Nat) (x : Scalar) :=
  200000*((n:Int)*rate s-20*x.units) ≤ (scale:Int) ∧
  200000*(20*x.units-(n:Int)*rate s) ≤ (scale:Int)

-- The integer loss can be shared across all waits or tightened at
-- a frame cut. Only raw distances enter this condition, not phases,
-- support, row counts or quantization after addition to the height.
def Allowance (p : Scalar) (loss n : Nat) (x : Scalar) :=
  (n:Int)*((stride p:Int)*1000000-loss) ≤ quantize x.units

def Credit (p : Scalar) (s : State) (loss left : Nat) :=
  20*target p ≤ rate s ∨ (left:Int)*loss ≤ cell s.body

variable {p x : Scalar} {n left loss : Nat}

-- A lower envelope of per-length samples supplies that condition.
-- Floor the average *after* quantization. There is one fractional
-- probe per wait, not one per beat inside a long wait.
theorem allowance (d : Fin 10) (samples : Fin 10 → Int)
    (table : ∀ k : Fin 10, (stride p:Int)*1000000-loss ≤ samples k/((k.val:Int)+1))
    (lower : samples d ≤ quantize x.units) : Allowance p loss (d.val+1) x := by
  have h := (Int.le_ediv_iff_mul_le (show 0 < (d.val:Int)+1 by omega)).mp (table d)
  unfold Allowance;rw [Int.ofNat_succ,Int.mul_comm]
  exact Int.le_trans h lower

-- At equality with the stride the rounded distance may be just below
-- the integer. Even the smallest regular phase still crosses it.
theorem fast (f : Flight s.body c x) (exact : Accurate s n x)
    (hot : 20*target p ≤ rate s) :
    ((n*stride p:Nat):Int) ≤ signed s.body.pose.y-signed c.pose.y := by
  obtain ⟨m,rows,low,_⟩ := f
  have speed := Int.mul_le_mul_of_nonneg_left hot (Int.ofNat_nonneg n)
  rw [Int.mul_left_comm,target,←Int.mul_assoc (n:Int) (stride p:Int)] at speed
  have start := cell_range s.body
  have stop := cell_range c
  have bound := exact.1
  simp only [quantize,scale,Nat.reducePow] at speed low bound ⊢;omega

theorem shortfall (f : Flight s.body c x) (exact : Accurate s n x)
    (allow : Allowance p loss n x) (cool : rate s < 20*target p) :
    let rows := ((n*stride p:Nat):Int)
    ∃ m : Int, m ≤ signed s.body.pose.y-signed c.pose.y ∧ m ≤ rows ∧
      cell s.body + (rows-m)*1000000 ≤ cell c + (n:Int)*loss := by
  obtain ⟨m,rows,low,upper⟩ := f
  have slow := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt cool) (Int.ofNat_nonneg n)
  rw [Int.mul_left_comm,target,←Int.mul_assoc (n:Int) (stride p:Int)] at slow
  have high := exact.2
  refine ⟨m,rows,upper _ ?_,?_⟩
  · simp only [scale,Nat.reducePow] at slow high ⊢;omega
  · rw [Allowance,Int.mul_sub,← Int.mul_assoc] at allow;omega

def gap (b c : Body) := (signed b.pose.y-signed c.pose.y).toNat

-- If the wait straddles the end of the account, charge just its
-- remaining beats. The unused suffix cannot undo their displacement.
theorem paid (f : Flight s.body q.body x) (exact : Accurate s n x)
    (allow : Allowance p loss n x) (cheap : (loss:Int) ≤ (stride p:Int)*1000000)
    (credit : Credit p s loss left) :
    min left n * stride p ≤ gap s.body q.body ∧
    (rate s ≤ rate q → Credit p q loss (left-n)) := by
  by_cases hot : 20*target p ≤ rate s
  · have rows := fast f exact hot
    have le := Nat.mul_le_mul_right (stride p) (Nat.min_le_right left n)
    have down : 0 ≤ signed s.body.pose.y-signed q.body.pose.y := Int.le_trans (Int.ofNat_nonneg _) rows
    exact ⟨Nat.le_trans le ((Int.le_toNat down).mpr rows),
      fun up => .inl (Int.le_trans hot up)⟩
  have phase := credit.resolve_left hot
  obtain ⟨m,rows,cap,lower⟩ := shortfall f exact allow (Int.lt_of_not_ge hot)
  have stop := cell_range q.body
  have spare := Nat.min_le_left left n
  have fits := Nat.min_le_right left n
  let k := min left n
  have enough : (k:Int)*loss ≤ cell s.body :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by dsimp only [k];omega) (Int.ofNat_nonneg _)) phase
  have suffix := Int.mul_le_mul_of_nonneg_left cheap (show 0 ≤ (n:Int)-k by dsimp only [k];omega)
  rw [Int.sub_mul,← Int.mul_assoc,Int.sub_mul] at suffix
  constructor
  · change k * stride p ≤ _
    have bound : ((k*stride p:Nat):Int) ≤ signed s.body.pose.y-signed q.body.pose.y := by
      omega
    exact (Int.le_toNat (Int.le_trans (Int.ofNat_nonneg _) bound)).mpr bound
  · intro _
    right
    by_cases h : n ≤ left
    · rw [Int.ofNat_sub h,Int.sub_mul]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega),Int.ofNat_zero,Int.zero_mul];omega

-- Normalize only the first whole probe. Its integer nudge can give
-- cell one (including a two-row jump), never a fictitious cell zero.
theorem phase_cells (v : Reach.Valid w b) :
    let y := advanceY b.y 1
    let f := y-int y.floor
    ((f*1000000)+frac 1 2).floor = cell b := by
  let y := advanceY b.y 1
  let f := y-int y.floor
  obtain ⟨l,u,near⟩ := grid v
  have floor : y.floor = y.ceil-1 := (near.inside l u).cell.1
  obtain ⟨_,lo,hi,_⟩ := projection v 1 (by decide) (by decide)
  have bounds := range v
  have size : -100 ≤ y.floor ∧ y.floor ≤ 100 := by dsimp only [y] at floor ⊢;omega
  have minus : f = y+int (-y.floor) := by
    change round (y.units-(int y.floor).units) 1 = round (y.units+(int (-y.floor)).units) 1
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega),Int.neg_mul,Int.sub_eq_add_neg]
  change Near y ((y.ceil-1)*1000000+cell b) at near
  rw [←floor] at near
  have part : Near f (cell b) := by
    rw [minus]
    have shifted := near.translate (by omega) (by omega) (-y.floor) (by omega) (by omega)
    rwa [show (y.floor*1000000+cell b)+ -y.floor*1000000 = cell b by omega] at shifted
  have zero : Step (int 0) 0 0 41000000 := by unfold Step;decide
  obtain ⟨k,a,z,eq⟩ := part.quantize (by omega) (by omega) zero
  have small := part.tight
  have add := zero_translation f (by simp [pad,scale,fine] at small ⊢;omega)
  have mul : (f+int 0)*1000000 = f*1000000 := by
    change round ((f+int 0).units*_) _ = round (f.units*_) _
    rw [add]
  rw [mul,show cell b+k = cell b by omega] at eq
  exact eq

-- Zero loss permits any finite horizon without dividing by zero.
theorem exact_stride (p : Scalar) (s : State) (full : Nat) : Credit p s 0 full := by
  right;rw [Int.ofNat_zero,Int.mul_zero];have := cell_range s.body;omega

-- Also valid on a later frame with a different loss and a certified
-- lower endpoint for the current cell. The fresh account need not be
-- smaller than the graph's original `full`.
theorem restart (p : Scalar) (s : State) (loss lower : Nat) (lo : (lower:Int) ≤ cell s.body) :
    Credit p s loss (if loss = 0 then 40 else lower/loss) := by
  split
  · subst loss;exact exact_stride ..
  right
  have fit := Int.ofNat_le.mpr (Nat.div_mul_le_self lower loss)
  rw [Int.ofNat_mul] at fit
  exact Int.le_trans fit lo

theorem initial (p : Scalar) (s : State) (loss : Nat) :
    Credit p s loss (if loss = 0 then 40 else (cell s.body).toNat/loss) := by
  apply restart
  rw [Int.toNat_of_nonneg (by have := cell_range s.body;omega)]
  exact Int.le_refl _

-- 18G and 51 turns: a six-beat wait costs exactly 900000
-- microcells. At equality the integer nudge still crosses row 35.
theorem six_beats :
    let dt := frac 30 50 - frac 0 50
    let x := 18*dt + frac 1 2*dt*int (↑(51-30:Nat))
    let full := fun y => (max 1 (digits y 1 % 1000000)).toNat / 150000
    let stop := fun y => advanceY (batch y 17) (x-int 17)
    let low := frac 17899999 1000000
    let tie := frac 179 10
    quantize x.units = 17100000 ∧ full low = 5 ∧ full tie = 6 ∧
      (stop low).ceil = 35 ∧ (stop tie).ceil = 36 ∧
      stop tie = int 35 + frac 1 1000000 := by decide

-- Reverse a vertical edge. A raw stall is not an incoming vertical
-- edge at all. Horizontal edges (even slams) carry need unchanged.
def before (w : World) (p : Scalar) (full need : Nat) (b c : Body) :=
  if gap b c = 0 then need
  else if gap b c < stride p ∧ grounded w.board c.pose = false then full
  else need - gap b c / stride p

-- `left` is how much of the original full account is still unspent.
-- On the very wait which sets a record, use the old rate, but do not
-- require any rate or credit invariant of a successor below that low.
def Transfer (w : World) (p : Scalar) (s q : State) (loss left n : Nat) :=
  ∃ spent, spent ≤ left ∧ spent ≤ n ∧ spent * stride p ≤ gap s.body q.body ∧
    (0 < gap s.body q.body → grounded w.board q.body.pose = false → spent = min left n) ∧
    (signed s.body.low ≤ signed q.body.pose.y →
      q.body.low = s.body.low ∧ rate s ≤ rate q ∧ Credit p q loss (left-spent)) ∧
    ∀ full need, need ≤ full-(left-spent) →
      before w p full need s.body q.body ≤ full-left

theorem approach (one : 1 ≤ p) (cheap : (loss:Int) ≤ (stride p:Int)*1000000)
    (credit : Credit p s loss left)
    (beats : 0 < n) (pos : 0 ≤ s.gravity.units)
    (update : q.gravity = s.gravity ∨ q.gravity = s.gravity+increment)
    (down : Descent s.body q.body)
    (go : Rest w s.body q.body ∨ ∃ x,
      Flight s.body q.body x ∧ Accurate s n x ∧ Allowance p loss n x) :
    Transfer w p s q loss left n := by
  have step := (ceiling one).1
  have paid' : ∃ spent, spent ≤ left ∧ spent ≤ n ∧ spent*stride p ≤ gap s.body q.body ∧
      (0 < gap s.body q.body → grounded w.board q.body.pose = false → spent = min left n) ∧
      (rate s ≤ rate q → Credit p q loss (left-spent)) := by
    rcases go with ⟨eq,rest⟩|⟨x,fly,fit,allow⟩
    · refine ⟨0,Nat.zero_le _,Nat.zero_le _,by simp,?_,?_⟩
      · intro moved air
        rcases rest with stall|floor
        · simp [gap,stall] at moved
        · rw [air] at floor;cases floor
      · intro up
        rcases credit with hot|cool
        · exact .inl (Int.le_trans hot up)
        · right;rw [eq,Nat.sub_zero];exact cool
    · obtain ⟨rows,next⟩ := paid fly fit allow cheap credit
      exact ⟨min left n,Nat.min_le_left ..,Nat.min_le_right ..,rows,fun _ _ => rfl,
        by rw [show left-min left n = left-n by omega];exact next⟩
  obtain ⟨spent,bounded,time,rows,air,next⟩ := paid'
  refine ⟨spent,bounded,time,rows,air,fun old => ?_,?_⟩
  · have up := increasing down old update pos
    exact ⟨(down.2 old).1,up,next up⟩
  · intro full need tail
    have affordable := (Nat.le_div_iff_mul_le step).mpr rows
    unfold before
    split
    · rename_i idle
      rw [idle,Nat.zero_div] at affordable;omega
    · rename_i moving
      split
      · rename_i aperture
        have zero := Nat.div_eq_of_lt aperture.1
        have all := air (Nat.pos_of_ne_zero moving) aperture.2
        omega
      · omega

-- Non-Hold, non-locking input can spend a reset and can add charge.
-- For an O neither an in-place turn nor an instant shift spends phase.
theorem tap (v : Reach.Valid w s.body) (square : s.body.pose.piece = .o)
    (k : Key) (stay : k ≠ .hold) (live : (press w s k).done = false) :
    let q := press w s k
    q.gravity = s.gravity ∧ cell q.body = cell s.body ∧ Descent s.body q.body := by
  have side (dx : Int) :
      let q := shift w s dx
      q.gravity = s.gravity ∧ cell q.body = cell s.body ∧ Descent s.body q.body := by
    unfold shift;dsimp only;split
    · exact ⟨rfl,rfl,Descent.refl _⟩
    · rename_i clear
      let a := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
      have valid : Reach.Valid w a := by
        refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
          simp only [Reach.Band,a,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
      let c := if w.instant s then slam w 41 a else a
      have go : cell c = cell a ∧ Descent a c := by
        dsimp only [c];split
        · exact slammed valid _
        · exact ⟨rfl,Descent.refl _⟩
      have step : Descent s.body a := by
        simp [Descent,a,Body.moved,Pose.move,Pose.make,restore_coord]
      change s.gravity = s.gravity ∧ cell c.resetDelay = _ ∧ Descent s.body c.resetDelay
      unfold Body.resetDelay;split <;> exact ⟨rfl,go.1,step.then go.2⟩
  have spin (r : Rotation) :
      let q := rotate w s r
      q.gravity = s.gravity ∧ cell q.body = cell s.body ∧ Descent s.body q.body := by
    unfold rotate;dsimp only;split
    · exact ⟨rfl,rfl,Descent.refl _⟩
    · exact ⟨rfl,rotation v square r ‹_›⟩
  unfold press at live ⊢;split
  · exact ⟨rfl,rfl,Descent.refl _⟩
  · rename_i on
    rw [if_neg on] at live
    cases k with
    | left | right => exact side _
    | cw | half | ccw => exact spin _
    | soft => exact ⟨rfl,rfl,Descent.refl _⟩
    | hold => contradiction
    | drop =>
      dsimp only at live ⊢;split at live
      · rw [if_pos ‹_›];exact ⟨rfl,rfl,Descent.refl _⟩
      · cases live

-- The SDF substitution and the 400G saturation case. Check only
-- the endpoint subtraction; the boost can never decrease the result.
private theorem far {d : Fin 10} (aligned : s.now.val%5 = 0)
    (large : (s.soft ∧ w.handling.sdf = 41) ∨ (s.soft = false ∧ 400 ≤ s.gravity)) :
    39*(scale:Int) ≤ (fallDistance w s (duration s d) false).units := by
  let dt := duration s d
  have clock : frac 99 1000 ≤ dt := by
    have grid : ∀ i j : Fin 10, frac 99 1000 ≤
        frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50 := by decide
    let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
    have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
    have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
      dsimp only [endTick,i];omega
    dsimp only [dt,duration];rw [diff,stamp];exact grid i d
  let k := s.body.turns.val-30
  have boost : 0 ≤ (frac 1 2*dt*int k).units := by
    apply mul_nonneg (mul_nonneg (by decide) (elapsed s d))
    rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega)]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (by decide)
  have bound (g : Scalar) (big : 400 ≤ g) : 39*(scale:Int) ≤ (g*dt+frac 1 2*dt*int k).units := by
    have lower : ((400:Scalar)*frac 99 1000).units ≤ (g*dt).units := by
      apply round_le (by decide) _ (by decide)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left clock (by decide))
        (Int.mul_le_mul_of_nonneg_right big (elapsed s d))
    exact Int.le_trans (by decide : (39:Int)*scale ≤ (round (((400:Scalar)*frac 99 1000).units+0) 1).units)
      (round_le (by decide) (Int.add_le_add lower boost) (by decide))
  rcases large with ⟨held,inf⟩|⟨held,high⟩
  · simp only [fallDistance,held,inf,Bool.false_eq_true,if_false,beq_self_eq_true,if_true]
    exact bound 400 (by decide)
  · simp only [fallDistance,held,Bool.false_eq_true,if_false]
    exact bound _ high

private theorem forced {dt y : Scalar} (hit : fallStep w s.body 1 = none) (big : ¬y < 1) :
    (descend w dt true 41 y s).done = true := by
  have nonzero : ¬y ≤ 0 := fun h => big (Int.lt_of_le_of_lt h (by decide))
  rw [descend,if_neg nonzero];dsimp only;rw [if_neg big,hit]
  simp only [Bool.or_true,Bool.true_or,if_true,State.done,lock]

private theorem segment {d : Fin 10} (w : World) (on : s.done = false) (cut : legalCut s d) :
    let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
    let dt := duration s d
    let f := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
    let r := descend w dt f 41 (fallDistance w s dt f) t
    let q := gravity w s d
    q.body = r.body ∧ q.done = r.done ∧ (q.gravity = s.gravity ∨ q.gravity = s.gravity+increment) := by
  intro t dt f r q
  have eq : q = if endTick s d % 50 == 0 && endTick s d / 50 > 7200 then
      {r with gravity:=s.gravity+increment} else r := by
    rw [show q = gravity w s d from rfl,gravity,if_neg (by simp [on,cut])]
  rw [eq]
  split
  · exact ⟨rfl,rfl,.inr rfl⟩
  · exact ⟨rfl,rfl,.inl (fixed_clock ..).1⟩

private theorem unforced {d : Fin 10} (v : Reach.Valid w s.body)
    (on : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false) :
    (decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose) = false := by
  cases test : (decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose)
  · rfl
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let dt := duration s d
  have floor := ((Bool.and_eq_true ..).mp test).2
  have hit : fallStep w t.body 1 = none := Impact.supported_edge v.band floor
  have boost : 0 ≤ (frac 1 2*dt*int (↑(s.body.turns.val-30))).units := by
    apply mul_nonneg (mul_nonneg (by decide) (elapsed s d))
    rw [integral _ (by omega) (by omega)]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (by decide)
  let y := fallDistance w s dt true
  have big : ¬y < 1 := by
    apply Int.not_lt.mpr
    change (1:Scalar).units ≤ (round ((20:Scalar).units+(frac 1 2*dt*int (↑(s.body.turns.val-30))).units) 1).units
    apply Int.le_trans (by decide : (1:Scalar).units ≤ (round ((20:Scalar).units+0) 1).units)
    exact round_le (by decide) (Int.add_le_add (Int.le_refl _) boost) (by decide)
  have end' := forced (dt:=dt) hit big
  have eq := (segment w on cut).2.1
  rw [test] at eq
  exact end'.symm.trans (eq.symm.trans live)

-- Any fixed mino stays within board rows 0..38. Infinite SDF cannot
-- spend a fractional probe, regardless of shape or restored phase.
private theorem column (v : Reach.Valid w b) (u : Reach.Valid w c) (h : Course b c) :
    signed b.pose.y-signed c.pose.y ≤ 38 := by
  have cell (p : Pose) (ok : blocked w.board p = false) (x y : Int) (mem : (x,y) ∈ p.piece.shape) :
      let z := signed p.y + (orient p.piece p.rot x y).2
      0 ≤ z ∧ z < 39 := by
    have inside : ¬blocked w.board p := by simp [ok]
    rw [blocked,List.any_eq_true] at inside
    dsimp only;apply Classical.byContradiction;intro bad
    apply inside
    refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
    simp only [occupied,Bool.or_eq_true,decide_eq_true_eq];omega
  have nonempty (k : Kind) : ∃ x y, (x,y) ∈ k.shape := by
    cases k <;> exact ⟨_,_,List.mem_cons_self ..⟩
  obtain ⟨x,y,mem⟩ := nonempty b.pose.piece
  have a := cell _ v.free x y mem
  have z := cell _ u.free x y (by rwa [h.kind])
  rw [h.kind,h.rot] at z;omega

-- A live stall preserves the complete approach label. Otherwise
-- pay the launch distance before inspecting any new record low.
theorem carry_wait {d : Fin 10} (v : Reach.Valid w s.body) (sdf : w.handling.sdf = 41)
    (on : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false)
    (aligned : s.now.val%5 = 0)
    (one : s.soft = false → s.gravity < 400 → 1 ≤ fallDistance w s (duration s d) false) :
    let c := (gravity w s d).body
    ((gravity w s d).gravity = s.gravity ∨ (gravity w s d).gravity = s.gravity+increment) ∧
    (c = {s.body with locking:=s.body.locking+duration s d} ∨
      Course s.body c ∧ signed c.pose.y < signed s.body.pose.y ∧ Grid c ∧
        ((cell c = cell s.body ∧ grounded w.board c.pose ∧
          (1 < signed s.body.pose.y-signed c.pose.y ∨ lead s.body ≤ cell c)) ∨
          s.soft = false ∧ s.gravity < 400 ∧ Measured s.body c (fallDistance w s (duration s d) false) ∧
            Paid s.body c (fallDistance w s (duration s d) false))) := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let x := fallDistance w s (duration s d) false
  let c := (gravity w s d).body
  have shape := segment w on cut
  dsimp only at shape
  rw [unforced v on cut live] at shape
  have mode : 39*(scale:Int) ≤ x.units ∨ s.soft = false ∧ s.gravity < 400 := by
    by_cases natural : s.soft = false ∧ s.gravity < 400
    · exact .inr natural
    left;apply far aligned
    cases h : s.soft
    · exact .inr ⟨rfl,Int.not_lt.mp (fun lt => natural ⟨h,lt⟩)⟩
    · exact .inl ⟨rfl,sdf⟩
  have first : 1 ≤ x := mode.elim (Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int)))
    (fun h => one h.1 h.2)
  have run : c = {s.body with locking:=s.body.locking+duration s d} ∨
      Result w s.body c x 41 ∧ signed c.pose.y < signed s.body.pose.y := by
    dsimp only [c];rw [shape.1]
    exact logged (s:=t) v _ _ first (shape.2.1.symm.trans live)
  refine ⟨shape.2.2,?_⟩
  rcases run with same|⟨⟨course,move⟩,step⟩
  · exact .inl same
  refine .inr ⟨course,step,course.phase.resolve_left (fun h => by rw [h.1] at step;omega),?_⟩
  rcases move with rest|⟨_,f,cost⟩
  · exact .inl rest
  rcases mode with large|⟨natural,low⟩
  · have u : Reach.Valid w c := (Reach.step v (.wait d)).valid
    have rows := column v u course
    obtain ⟨m,span,lower,_⟩ := f.flight
    have a := cell_range s.body
    have z := cell_range c
    simp only [quantize,scale,Nat.reducePow] at lower large;omega
  · exact .inr ⟨natural,low,f,cost⟩

theorem live_wait {d : Fin 10} (v : Reach.Valid w s.body) (sdf : w.handling.sdf = 41)
    (on : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false)
    (aligned : s.now.val%5 = 0)
    (one : s.soft = false → s.gravity < 400 → 1 ≤ fallDistance w s (duration s d) false) :
    let q := gravity w s d
    Course s.body q.body ∧ (q.gravity = s.gravity ∨ q.gravity = s.gravity+increment) ∧
      (Rest w s.body q.body ∨ s.soft = false ∧ s.gravity < 400 ∧
        Measured s.body q.body (fallDistance w s (duration s d) false)) := by
  obtain ⟨update,same|⟨course,_,_,rest|⟨natural,low,f,_⟩⟩⟩ :=
    carry_wait v sdf on cut live aligned one
  · dsimp only;rw [same]
    exact ⟨⟨Descent.refl _,Int.le_refl _,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,unchanged s.body⟩,
      update,.inl ⟨rfl,.inl rfl⟩⟩
  · exact ⟨course,update,.inl ⟨rest.1,.inr rest.2.1⟩⟩
  · exact ⟨course,update,.inr ⟨natural,low,f⟩⟩

-- The normalized phase after an integer translation or a fresh kick.
theorem turn_grid (v : Reach.Valid w b) {r : Rotation} {p : Pose} {n : Nat}
    (ok : turn w.board b.pose r b.lowerKick = some (p,n)) (g : Grid b ∨ n > 1 ∧ b.total.val ≤ 30) :
    Grid (b.turn w p n) ∧ cell (b.turn w p n) =
      if n > 1 ∧ b.total.val ≤ 30 then 100000 else cell b := by
  have ph : Micro.Phase (b.turn w p n) (if n > 1 ∧ b.total.val ≤ 30 then 100000 else cell b) false := by
    split
    · rename_i young
      obtain ⟨inside,j,l,u,h⟩ := Reach.reset_height v ok (by simp [young])
      have r := row_range p
      have near : Near (frac 1 10) 100000 := by decide
      have base := near.translate (by decide) (by decide) (p.row-1-j) (by omega) (by omega)
      have final := base.translate (by omega) (by omega) j (by omega) (by omega)
      have eq : int (p.row-1-j)+frac 1 10 = frac 1 10+int (p.row-1-j) := by
        change round (_+_) 1 = round (_+_) 1;rw [Int.add_comm]
      rw [show 100000+(p.row-1-j)*1000000+j*1000000 = (p.row-1)*1000000+100000 by omega] at final
      refine ⟨by decide,by decide,inside,?_⟩
      rw [h,eq,show (b.turn w p n).pose = p from (after_delay _).1]
      exact final
    · rename_i old
      have phase := g.resolve_right old
      rw [show b.lowerKick = false by simp [Body.lowerKick,phase.inside.cell.2.2]] at ok
      simpa only [Bool.and_eq_true,decide_eq_true_eq,if_neg old] using
        Micro.Phase.turn phase w r p n ok
  exact ⟨by unfold Grid;rw [identify ph];exact ph,identify ph⟩

-- Numerical hypotheses on pre-collision fallDistance only. For a
-- finite soft drop, soft_bound turns the opening height test into a
-- sufficient lower bound. Infinite SDF needs no numerical certificate.
def Sample (w : World) (p : Scalar) (loss : Nat) (s : State) (d : Fin 10) :=
  let x := fallDistance w s (duration s d) false
  (s.soft → w.handling.sdf ≠ 41 → (signed s.body.pose.y+2)*scale ≤ x.units) ∧
  (s.soft = false → s.gravity < 400 →
    1 ≤ x ∧ Accurate s (d.val+1) x ∧ Allowance p loss (d.val+1) x)

theorem gravity_step {d : Fin 10} (v : Reach.Valid w s.body) (square : s.body.pose.piece = .o)
    (on : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false)
    (aligned : s.now.val%5 = 0) (pos : 0 ≤ s.gravity.units)
    (one : 1 ≤ p) (cheap : (loss:Int) ≤ (stride p:Int)*1000000) (credit : Credit p s loss left)
    (numeric : Sample w p loss s d) :
    Transfer w p s (gravity w s d) loss left (d.val+1) := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let dt := duration s d
  let x := fallDistance w s dt false
  let q := gravity w s d
  have free := unforced v on cut live
  have shape := segment w on cut
  dsimp only at shape
  rw [free] at shape
  have measure : 1 ≤ x ∧ ((signed s.body.pose.y+2)*scale ≤ x.units ∨
      Accurate s (d.val+1) x ∧ Allowance p loss (d.val+1) x) := by
    have bounds := square_range v square
    have unit : (1:Scalar).units ≤ (signed s.body.pose.y+2)*scale := by
      rw [unit_one];simp only [scale,Nat.reducePow];omega
    by_cases large : (s.soft ∧ w.handling.sdf = 41) ∨ (s.soft = false ∧ 400 ≤ s.gravity)
    · have high := far (d:=d) aligned large
      have reach : (signed s.body.pose.y+2)*scale ≤ x.units :=
        Int.le_trans (by simp only [scale,Nat.reducePow];omega) high
      exact ⟨Int.le_trans unit reach,.inl reach⟩
    cases held : s.soft with
    | true =>
      have reach := numeric.1 held (fun inf => large (.inl ⟨held,inf⟩))
      exact ⟨Int.le_trans unit reach,.inl reach⟩
    | false =>
      have small := numeric.2 held (Int.lt_of_not_ge (fun high => large (.inr ⟨held,high⟩)))
      exact ⟨small.1,.inr small.2⟩
  have descent : Descent s.body q.body ∧ (Rest w s.body q.body ∨ Flight s.body q.body x) := by
    rw [shape.1]
    exact wait (s:=t) v dt x measure.1 (shape.2.1.symm.trans live)
  apply approach one cheap credit (Nat.succ_pos _) pos shape.2.2 descent.1
  rcases measure.2 with high|fit
  · have trace : Reach.Trace w s q := Reach.step v (.wait d)
    have kind := trace.kind
    rw [if_pos (Approach.gravity_held w s d).symm] at kind
    exact .inl (soft trace.valid (kind.trans square) high descent.2)
  · exact descent.2.imp_right fun f => ⟨x,f,fit⟩

-- Follow one live O branch, from spawn (possibly after Hold), a
-- restored root, or any later cut. Reversing the actual tape gives
-- an upper bound on the least debt obtained by merging approaches.
def Checked (w : World) (p : Scalar) (loss : Nat) : State → List Action → Prop
  | _,[] => True
  | s,a::l =>
    let q := (motion w).step s a
    Reach.Valid w s.body ∧ s.body.pose.piece = .o ∧ 0 ≤ s.gravity.units ∧ q.done = false ∧
    (match a with
     | .press k => k ≠ .hold
     | .release _ => True
     | .wait d => s.done = false ∧ legalCut s d ∧ s.now.val%5 = 0 ∧ Sample w p loss s d) ∧
    Checked w p loss q l

def debt (w : World) (p : Scalar) (full : Nat) (low : Coord) : State → List Action → Nat
  | _,[] => 0
  | s,a::l =>
    if signed s.body.pose.y < signed low then 0 else
    let q := (motion w).step s a
    let need := debt w p full low q l
    match a with
    | .wait _ => before w p full need s.body q.body
    | _ => need

theorem path (one : 1 ≤ p)
    (cheap : (loss:Int) ≤ (stride p:Int)*1000000) (full : Nat) (l : List Action)
    (checked : Checked w p loss s l) (credit : Credit p s loss left) :
    debt w p full s.body.low s l ≤ full-left := by
  induction l generalizing s left with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    let q := (motion w).step s a
    obtain ⟨v,square,pos,live,ok,tail⟩ := checked
    have suffix (k : Nat) (keep : signed s.body.low ≤ signed q.body.pose.y →
        q.body.low = s.body.low ∧ Credit p q loss k) :
        debt w p full s.body.low q l ≤ full-k := by
      by_cases old : signed s.body.low ≤ signed q.body.pose.y
      · obtain ⟨same,next⟩ := keep old
        rw [←same];exact ih tail next
      · cases l with
        | nil => exact Nat.zero_le _
        | cons b l => rw [debt,if_pos (Int.lt_of_not_ge old)];exact Nat.zero_le _
    rw [debt];split
    · exact Nat.zero_le _
    · cases a with
      | wait d =>
        obtain ⟨on,cut,aligned,sample⟩ := ok
        obtain ⟨spent,_,_,_,_,keep,back⟩ :=
          gravity_step v square on cut live aligned pos one cheap credit sample
        apply back
        exact suffix (left-spent) fun old => ⟨(keep old).1,(keep old).2.2⟩
      | press k =>
        obtain ⟨same,eq,down⟩ := tap v square k ok live
        apply suffix left
        intro old
        refine ⟨(down.2 old).1,?_⟩
        have up := increasing (q:=press w s k) down old (.inl same) pos
        rcases credit with hot|cool
        · left;exact Int.le_trans hot up
        · right;dsimp only [q,motion,Motion.step];rw [eq];exact cool
      | release k =>
        apply suffix left
        intro _
        cases k <;> try exact ⟨rfl,credit⟩
        dsimp only [q,motion,Motion.step];split <;> exact ⟨rfl,credit⟩

end Stride

end FirstLock.BoundaryFlight
