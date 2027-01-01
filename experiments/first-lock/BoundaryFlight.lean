import RawPose
import Impact
import Overrun

/- A restored height gets one exceptional probe. Count whole probes,
   not rows, but keep the same support as the geometric projection. -/
namespace FirstLock.BoundaryFlight
open Scalar Dominance TurnTravel Timed

variable {w : World} {b c : Body}

-- The raw sum and the scaled height can have either sign. Only units
-- matter here, including for a restored negative zero.
private theorem ordered {x y : Int} {n : Nat} (le : x ≤ y) (nz : 0 < n) :
    (round x n).units ≤ (round y n).units := by
  by_cases pos : 0 ≤ x
  · exact round_le pos le nz
  by_cases neg : y < 0
  · have h := round_le (by omega : 0 ≤ -y) (Int.neg_le_neg le) nz
    rw [round_value,round_value,if_neg (by omega),if_neg (by omega),Int.natAbs_neg,Int.natAbs_neg] at h
    rw [round_value,round_value,if_pos (by omega),if_pos neg];exact Int.neg_le_neg h
  · rw [round_value,round_value,if_pos (by omega),if_neg neg];omega

private def digits (y d : Scalar) := ((y+d)*1000000 + frac 1 2).floor

private theorem monotone (y d : Scalar) (small : d ≤ 1) : digits y d ≤ digits y 1 := by
  have sum : (y+d).units ≤ (y+1).units := ordered (Int.add_le_add_left small _) (by decide)
  have mul : ((y+d)*1000000).units ≤ ((y+1)*1000000).units :=
    ordered (Int.mul_le_mul_of_nonneg_right sum (by decide)) (by decide)
  have plus : ((y+d)*1000000 + frac 1 2).units ≤ ((y+1)*1000000 + frac 1 2).units :=
    ordered (Int.add_le_add_right mul _) (by decide)
  exact Int.ediv_le_ediv (by decide : 0 < (scale:Int)) plus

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

end FirstLock.BoundaryFlight
