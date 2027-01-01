import Carry

/- Capped first entry on support. Work on the actual input tape: the
   graph supplies a cut in pose space, never a bound on elapsed time.
   Long waits round one last fraction, not one fraction per beat. -/
namespace FirstLock.OrbitEntry
open Scalar Dominance TurnTravel BoundaryFlight.Stride Aperture Agenda

variable {w : World} {root s q : State} {b c : Body} {x : Scalar} {d : Fin 10}

-- The conservative probe in the graph has .5001 of padding. Use a
-- strictly smaller rounding interval here so that the two separate
-- binary64 calculations need not agree at a half-cell tie.
private theorem digits {i : Int} (p : Micro.Phase b i false)
    (pos : 0 < x.units) (small : x.units < (scale:Int)) :
    let k := Phase.digits (b.y+x) - ((b.pose.row-1)*1000000+i)
    sharp x.units ≤ k ∧ k ≤ -sharp (-x.units) := by
  have range := row_range b.pose
  have lo := p.lo
  have hi := p.hi
  have start := p.exact.tight
  rw [show Micro.pad false = 0 by decide] at start
  let a := (b.y.units+x.units)/(Micro.fine:Int)
  have sum := round_lattice 1038 (by decide) (b.y.units+x.units) 1 a (a+1) (by decide)
    (by simp only [scale,Micro.fine,Nat.reducePow] at start small ⊢;omega)
    (by simp only [a,Micro.fine,Nat.reducePow];omega) (by simp only [a,Micro.fine,Nat.reducePow];omega)
  change a*(Micro.fine:Int) ≤ (b.y+x).units ∧ (b.y+x).units ≤ (a+1)*Micro.fine at sum
  have prod := precision ((b.y+x).units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [a,scale,Micro.fine,Nat.reducePow] at start small sum ⊢;omega)
  change _ ≤ ((b.y+x)*1000000).units*_ ∧ ((b.y+x)*1000000).units*_ ≤ _ at prod
  rw [million] at prod
  have half : (frac 1 2).units = (↑(2^1073:Nat):Int) := by decide
  have last := precision (((b.y+x)*1000000).units+(frac 1 2).units) 1 (by decide)
    (by simp only [a,scale,quantum,Micro.fine,Nat.reducePow] at start small sum prod half ⊢;omega)
  change _ ≤ ((b.y+x)*1000000+frac 1 2).units*_ ∧ ((b.y+x)*1000000+frac 1 2).units*_ ≤ _ at last
  change let k := ((b.y+x)*1000000+frac 1 2).units/(scale:Int) - ((b.pose.row-1)*1000000+i)
         sharp x.units ≤ k ∧ k ≤ -sharp (-x.units)
  simp only [a,sharp,scale,quantum,Micro.fine,Nat.reducePow] at start small sum prod half last ⊢;omega

private theorem identify {i : Int} (p : Micro.Phase b i false) : cell b = i := by
  have range := row_range b.pose
  have lo := p.lo
  have hi := p.hi
  have step : Micro.Step 1 1000000 1000000 41000000 := by unfold Micro.Step;decide
  obtain ⟨k,lower,upper,eq⟩ := p.exact.quantize (by omega) (by omega) step
  change max 1 ((((b.y+1)*1000000 + frac 1 2).floor)%1000000) = i
  rw [eq];omega

def rows (b c : Body) := signed b.pose.y-signed c.pose.y

-- Here the carry is the actual number of rows. At a support the
-- strict overshoot test uses the unrounded distance instead.
def Flight (w : World) (b c : Body) (x : Scalar) :=
  Grid c ∧ (grounded w.board c.pose → x.units ≤ rows b c*scale) ∧
  ∃ k : Int, sharp x.units ≤ k ∧ k ≤ -sharp (-x.units) ∧
    let j := cell b+k-rows b c*1000000
    0 ≤ j ∧ j < 1000000 ∧ cell c = max 1 j

private theorem fractional (v : Reach.Valid w b) (p : Grid b)
    (air : grounded w.board b.pose = false) (pos : 0 < x) (short : x < 1)
    (hit : fallStep w b x = some c) (place : c.pose = b.pose ∨ c.pose = b.pose.move 0 (-1)) :
    Flight w b c x := by
  have lower : 0 < x.units := by rw [←unit_zero];exact pos
  have upper : x.units < (scale:Int) := by rw [←unit_one];exact short
  obtain ⟨_,height,inside,_,kind⟩ := Reach.normalized v.band pos (Int.le_of_lt short) hit
  let m := Phase.digits (b.y+x)
  have exactRow : c.pose.row = m/1000000+1 := by
    rw [←inside.cell.2.1,height];exact (BoundaryFlight.projection v _ pos (Int.le_of_lt short)).1
  have size := row_range c.pose
  have exact := Micro.Near.unscale c.pose.row (m%1000000) (by omega) (by omega) (by omega) (by omega)
  rw [show (c.pose.row-1)*1000000+m%1000000 = m by omega] at exact
  have last : Micro.Phase c (max 1 (m%1000000)) false :=
    ⟨by omega,by omega,inside,by rw [height];exact exact⟩
  have eq := identify last
  have diff : rows b c = c.pose.row-b.pose.row := by simp only [rows,Pose.row,kind];omega
  obtain ⟨l,u⟩ := digits p lower upper
  refine ⟨by unfold Grid;rw [eq];exact last,?_,_,l,u,?_⟩
  · intro floor
    rcases place with same|down
    · rw [same,air] at floor;cases floor
    · rw [diff,down,(row_below _ (clear_y _ _ v.free).1).1]
      simp only [scale,Nat.reducePow] at upper ⊢;omega
  · dsimp only [m] at exactRow eq;dsimp only;omega

-- Overrunning the column preserves the phase: only whole probes
-- succeeded. A live blocked probe also leaves a count below 15.
def ProbeResult (w : World) (b c : Body) (x : Scalar) :=
  let room := (Timed.clearance w 41 b.pose:Int)*scale
  (x.units ≤ room ∧ Flight w b c x) ∨
    (room < x.units ∧ cell c = cell b ∧ c.resets.val < 15)

-- Positive clearance really buys one whole probe per row, as in
-- the boundary table's steps == clearance check. An imported height
-- need not satisfy the stronger regular margin.
def Aligned (w : World) (b : Body) :=
  grounded w.board b.pose = false → ∃ c, fallStep w b 1 = some c ∧ rows b c = 1

theorem aligned (a : Active w b) : Aligned w b := by
  intro air
  obtain ⟨c,hit,_,_,place⟩ := clear_step a air 1 (by decide) (by decide)
  have whereAt := (place.resolve_left fun e => e.1 rfl).1
  have low := clear_y _ _ a.1
  refine ⟨c,hit,?_⟩
  rw [rows,whereAt];simp only [Pose.move,Pose.make]
  rw [signed_coord _ (by omega) (by omega)];omega

private theorem descend_live (dt : Scalar) (fuel : Nat) (v : Reach.Valid w s.body)
    (single : Aligned w s.body)
    (space : Timed.clearance w 41 s.body.pose < fuel) (size : fuel ≤ 41)
    (pos : 0 ≤ x.units) (first : Grid s.body ∨ 1 ≤ x)
    (live : (descend w dt false fuel x s).done = false) :
    ProbeResult w s.body (descend w dt false fuel x s).body x := by
  induction fuel generalizing s x with
  | zero => omega
  | succ n ih =>
    by_cases stop : x ≤ 0
    · rw [descend,if_pos stop]
      have grid := first.resolve_right (fun one => Int.not_lt.mpr one (Int.lt_of_le_of_lt stop (by decide)))
      change x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop
      have span := cell_range s.body
      left;refine ⟨?_,grid,fun _ => ?_,0,?_,?_,?_⟩ <;>
        simp only [rows,sharp,scale,Nat.reducePow] <;> omega
    rw [descend,if_neg stop] at live ⊢;dsimp only at live ⊢
    cases ground : grounded w.board s.body.pose with
    | true =>
      have miss : fallStep w s.body (if x < 1 then x else 1) = none := by
        split
        · rename_i short
          exact grounded_stop w s.body (first.resolve_right (Int.not_le.mpr short)).inside ground _
        · exact Impact.supported_edge v.band ground
      rw [miss] at live ⊢
      dsimp only at live ⊢;split at live
      · cases live
      · rename_i no
        rw [if_neg no]
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at no
        right;refine ⟨?_,rfl,Nat.lt_of_not_ge no.2⟩
        rw [Timed.clearance,if_pos ground,Int.ofNat_zero,Int.zero_mul,←unit_zero]
        exact Int.lt_of_not_ge stop
    | false =>
      by_cases short : x < 1
      · have g := first.resolve_right (Int.not_le.mpr short)
        have a := regular_active v.free (interior_regular _ g.inside)
        obtain ⟨c,hit,_,_,place⟩ := clear_step a ground x (Int.lt_of_not_ge stop) (Int.le_of_lt short)
        have step := fractional v g ground (Int.lt_of_not_ge stop) short hit
          (place.imp And.right And.left)
        have small : x.units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale := by
          change x.units < (1:Scalar).units at short;rw [unit_one] at short
          rw [Timed.clearance,if_neg (by simp [ground])]
          simp only [scale,Nat.reducePow] at short ⊢;omega
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        rw [if_pos short,hit];dsimp only
        have erased : Flight w s.body (Timed.erased s.body c) x := by
          unfold Timed.erased;split <;> exact ⟨step.1.copy rfl rfl,step.2⟩
        cases n with
        | zero => exact Or.inl ⟨small,erased⟩
        | succ n => rw [descend,if_pos empty];exact Or.inl ⟨small,erased⟩
      obtain ⟨c,hit,drop⟩ := single ground
      obtain ⟨next,_,_,room⟩ := BoundaryFlight.full v hit
      obtain ⟨p,same,_⟩ := whole v hit
      let t := {s with body:=Timed.erased s.body c}
      have active : Active w t.body := by dsimp only [t,Timed.erased];split <;> exact next
      have loc : t.body.pose = c.pose := by dsimp only [t,Timed.erased];split <;> rfl
      have grid : Grid c := by unfold Grid;rw [same];exact p
      have kept : Grid t.body ∧ cell t.body = cell s.body := by
        dsimp only [t,Timed.erased];split <;> exact ⟨grid.copy rfl rfl,same⟩
      have moved : signed s.body.pose.y-signed t.body.pose.y = 1 := by rw [loc];exact drop
      rw [if_neg short,hit] at live ⊢
      have whole' : (scale:Int) ≤ x.units := by rw [←unit_one];exact Int.not_lt.mp short
      have after : 0 ≤ (x-1).units := by
        change 0 ≤ (round (x.units-(1:Scalar).units) 1).units
        rw [unit_one];exact Int.le_trans (by decide : 0 ≤ (round 0 1).units) (ordered (by omega) (by decide))
      let k := Timed.clearance w 41 t.body.pose
      have span : (Timed.clearance w 41 s.body.pose:Int) = (k:Int)+1 := by
        dsimp only [k];rw [loc] at moved ⊢;omega
      have more := Overrun.excess_step x short k (by omega)
      have tail := ih (s:=t) (Reach.restored active.1 (Window.cell active.good).2.1)
        (aligned active) (by omega) (by omega) after (.inl kept.1) live
      by_cases over : (k:Int)*scale < (x-1).units
      · obtain ⟨_,eq,low⟩ := tail.resolve_left fun h => Int.not_lt.mpr h.1 over
        right;exact ⟨by rw [span];exact more.mp over,eq.trans kept.2,low⟩
      obtain ⟨small,flight⟩ := tail.resolve_right fun h => over h.1
      have fit := Int.not_lt.mp (mt more.mpr (Int.not_lt.mpr small))
      have sub := Overrun.subtract x whole' (by simp only [scale,Nat.reducePow] at fit ⊢;omega)
      let z := (descend w dt false n (x-1) t).body
      have diff : rows s.body z = rows t.body z+1 := by unfold rows;omega
      left;change _ ∧ Flight w s.body z x
      obtain ⟨g,floor,k,lo,hi,carry⟩ := flight
      refine ⟨by rwa [span],g,fun h => ?_,k+1000000,?_,?_,?_⟩
      · have le : (x-1).units ≤ rows t.body z*scale := floor h
        rw [diff,Int.add_mul,Int.one_mul];omega
      · simp only [sharp,scale,Nat.reducePow] at sub lo ⊢;omega
      · simp only [sharp,scale,Nat.reducePow] at sub hi ⊢;omega
      · dsimp only;rw [show cell s.body+(k+1000000)-rows s.body z*1000000 =
            cell t.body+k-rows t.body z*1000000 by rw [kept.2,diff];omega];exact carry

theorem forced_one (w : World) (s : State) (d : Fin 10) :
    1 ≤ fallDistance w s (duration s d) true := by
  have extra := mul_nonneg (mul_nonneg (x:=frac 1 2) (by decide) (elapsed s d))
    (y:=int (s.body.turns.val-30:Nat)) (by
      rw [integral _ (by omega) (by omega)];exact Int.mul_nonneg (by omega) (by decide))
  exact Int.le_trans (by decide : (1:Scalar).units ≤ (round ((20:Scalar).units+0) 1).units)
    (ordered (Int.add_le_add_left extra _) (by decide))

-- An already-supported forced wait cannot be a live approach.
theorem aligned_probe (v : Reach.Valid w s.body) (single : Aligned w s.body)
    (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (live : (gravity w s d).done = false) :
    ProbeResult w s.body (gravity w s d).body (distance w s d) := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=FirstLock.cap 7 (s.safe.val-1)}
  let run := fun f => descend w (duration s d) f 41 (fallDistance w s (duration s d) f) t
  let f := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  have eq : (gravity w s d).done = (run f).done ∧ (gravity w s d).body = (run f).body := by
    simp only [gravity,on',legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> exact ⟨rfl,rfl⟩
  rw [eq.1] at live;rw [eq.2]
  cases force : f with
  | true =>
    have ground := ((Bool.and_eq_true ..).mp force).2
    rw [force] at live
    dsimp only [run] at live
    rw [descend,if_neg (forced_positive w s d)] at live
    dsimp only [t] at live
    have blocked : fallStep w s.body 1 = none := Impact.supported_edge v.band ground
    have whole : ¬fallDistance w s (duration s d) true < 1 := Int.not_lt.mpr (forced_one w s d)
    rw [if_neg whole,blocked] at live
    simp [State.done,lock] at live
  | false =>
    rw [force] at live
    have pos : 0 ≤ (distance w s d).units := Int.le_trans (by decide : 0 ≤ (1:Scalar).units) one
    exact descend_live (s:=t) _ 41 v single (room _ v.free) (by decide) pos (.inr one) live

theorem live_probe (a : Active w s.body) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (live : (gravity w s d).done = false) :
    ProbeResult w s.body (gravity w s d).body (distance w s d) :=
  aligned_probe (Reach.restored a.1 (Window.cell a.good).2.1) (aligned a) on' legal one live

theorem capped_wait (a : Active w s.body) (on' : s.done = false) (legal : legalCut s d)
    (one : 1 ≤ distance w s d) (live : (gravity w s d).done = false)
    (cap : (gravity w s d).body.resets.val = 15) :
    Flight w s.body (gravity w s d).body (distance w s d) :=
  ((live_probe a on' legal one live).resolve_right fun over => by have := over.2.2;omega).2

variable {m drift n : Nat} {g : Scalar}

-- Twice the full-charge gravity, relative to 20*m. Multiply by
-- 50000/scale to read the excess in microcells per beat.
def excess (g : Scalar) (m : Nat) := 2*g.units+(33-20*(m:Int))*scale

-- The ten-beat upper sample leaves .4999 microcell over ten beats,
-- with an extra .000001 here for its binary64 operations.
def Rate (g : Scalar) (m drift : Nat) :=
  0 ≤ g ∧ g < 20 ∧ 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ drift ∧ drift < 50000 ∧
  (scale:Int) ≤ 5000000*excess g m ∧
  500000000000*excess g m ≤ ((drift:Int)*10000000+499901)*scale

def speed (g : Scalar) := (g+frac 33 2)/10
def padded (g : Scalar) (n : Nat) := speed g*int ((n:Int)*1000000)+frac 5001 10000

-- Use finer spacings before multiplication by 10^7 than for the
-- final microcell count. Neither result is a fused multiply-add.
private theorem rounding (p : Nat) (cap : p ≤ 1054) (a : Int) (b : Nat) (pos : 0 < b)
    (small : a.natAbs < 2^(p+52)*b) :
    let e := (↑(2^p:Nat):Int)
    a-e*b ≤ (round a b).units*b ∧ (round a b).units*b ≤ a+e*b := by
  let e := (↑(2^p:Nat):Int)
  let i := a/(e*b)
  have positive : (0:Int) < e*b :=
    Int.mul_pos (Int.ofNat_pos.mpr (Nat.pow_pos (by decide))) (by omega)
  have l : i*(e*b) ≤ a := (Int.le_ediv_iff_mul_le positive).mp (Int.le_refl _)
  have u : a < (i+1)*(e*b) := (Int.ediv_lt_iff_lt_mul positive).mp (by dsimp only [i];omega)
  rw [←Int.mul_assoc] at l u
  have fit := round_lattice p cap a b i (i+1) pos small l (Int.le_of_lt u)
  have lb := Int.mul_le_mul_of_nonneg_right fit.1 (Int.ofNat_nonneg b)
  have ub := Int.mul_le_mul_of_nonneg_right fit.2 (Int.ofNat_nonneg b)
  change i*e*b ≤ _ at lb
  change _ ≤ (i+1)*e*b at ub
  rw [Int.add_mul,Int.one_mul,Int.add_mul] at u ub
  change a-e*b ≤ _ ∧ _ ≤ a+e*b
  omega

private theorem speed_error (range : 0 ≤ g ∧ g < 20) :
    (20*(speed g).units-(2*g.units+33*scale)).natAbs*10000000000000 ≤ 15*scale ∧
    (scale:Int) ≤ (speed g).units ∧ (speed g).units < 4*(scale:Int) := by
  change (0:Scalar).units ≤ g.units ∧ g.units < (20:Scalar).units at range
  rw [unit_zero,show (20:Scalar).units = 20*(scale:Int) by decide] at range
  have half : (frac 33 2).units = (↑(33*2^1073:Nat):Int) := by decide
  have sum := rounding 1030 (by decide) (g.units+(frac 33 2).units) 1 (by decide)
    (by simp only [scale,half,Nat.reducePow] at range ⊢;omega)
  change _ ≤ (g+frac 33 2).units*1 ∧ (g+frac 33 2).units*1 ≤ _ at sum
  have step := rounding 1030 (by decide) ((g+frac 33 2).units*scale) (10:Scalar).units.natAbs
    (by decide) (by
      rw [show (10:Scalar).units.natAbs = 10*scale by decide]
      simp only [half,scale,Nat.reducePow] at sum range ⊢;omega)
  change _ ≤ (speed g).units*_ ∧ (speed g).units*_ ≤ _ at step
  rw [show (10:Scalar).units.natAbs = 10*scale by decide] at step
  simp only [half,scale,Nat.reducePow] at step sum range ⊢;omega

-- The fed_late scan multiplies the excess *after* subtracting the
-- whole step. This is not the same binary expression as padded.
def halfTie (g : Scalar) (m n : Nat) :=
  let delta := (speed g-int m)*1000000
  (delta*int n-frac 1 2).units.natAbs ≤ (frac 1 10000).units.natAbs

-- Leave a wide margin: below this length even a .51 microcell
-- total cannot reach a half cell. One more beat than this length
-- must cross it even from .49. Neither comparison decides the tie.
theorem half_band (range : 0 ≤ g ∧ g < 20) (whole : m ≤ 3) (size : n ≤ 10)
    (tie : halfTie g m n) :
    49*(scale:Int) ≤ (n:Int)*excess g m*5000000 ∧
    (n:Int)*excess g m*5000000 ≤ 51*(scale:Int) := by
  obtain ⟨dist,lo,hi⟩ := speed_error range
  let d := speed g-int m
  have sub := rounding 1030 (by decide) ((speed g).units-(int m).units) 1 (by decide)
    (by rw [integral _ (by omega) (by omega)]
        simp only [scale,Nat.reducePow] at lo hi ⊢;omega)
  change _ ≤ d.units*1 ∧ d.units*1 ≤ _ at sub
  rw [integral _ (by omega) (by omega)] at sub
  let delta := d*1000000
  have mul := precision (d.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at lo hi sub ⊢;omega)
  change _ ≤ delta.units*scale ∧ delta.units*scale ≤ _ at mul
  rw [million] at mul
  have close : (delta.units-excess g m*50000).natAbs*100000 ≤ scale := by
    simp only [excess,scale,quantum,Nat.reducePow] at dist sub mul ⊢;omega
  have error : ((n:Int)*(delta.units-excess g m*50000)).natAbs*100000 ≤ 10*scale := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat,Nat.mul_assoc];exact Nat.mul_le_mul size close
  rw [Int.mul_sub,←Int.mul_assoc] at error
  have span : delta.units.natAbs ≤ 5000000*scale := by
    simp only [scale,quantum,Nat.reducePow] at lo hi sub mul ⊢;omega
  have bound : ((n:Int)*delta.units).natAbs ≤ 50000000*scale := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat];have := Nat.mul_le_mul size span;omega
  let y := delta*int n
  have prod := precision (delta.units*(int n).units) scale (by decide)
    (by rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm delta.units]
        simp only [scale,Nat.reducePow] at bound ⊢;omega)
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [integral _ (by omega) (by omega),←Int.mul_assoc delta.units,Int.mul_comm delta.units] at prod
  have half : 2*(frac 1 2).units = (scale:Int) := by decide
  have last := precision (y.units-(frac 1 2).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at prod bound half ⊢;omega)
  change _ ≤ (y-frac 1 2).units*1 ∧ (y-frac 1 2).units*1 ≤ _ at last
  change (y-frac 1 2).units.natAbs ≤ _ at tie
  have slack : (frac 1 10000).units.natAbs*9000 ≤ scale := by decide
  simp only [scale,quantum,Nat.reducePow] at error prod half last slack ⊢;omega

private theorem padded_error (range : 0 ≤ g ∧ g < 20) (len : 1 ≤ n ∧ n ≤ 10) :
    let v := (n:Int)*(2*g.units+33*scale)*50000
    v*1000000+500099*scale ≤ (padded g n).units*1000000 ∧
    (padded g n).units*1000000 ≤ v*1000000+500101*scale := by
  obtain ⟨dist,lo,hi⟩ := speed_error range
  have a := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.le_trans (by decide : (0:Int) ≤ scale) lo)
  have z := Int.mul_le_mul (show (n:Int) ≤ 10 by omega) (Int.le_of_lt hi)
    (Int.le_trans (by decide : (0:Int) ≤ scale) lo) (by decide)
  have prod := rounding 1049 (by decide) ((speed g).units*(int ((n:Int)*1000000)).units)
    scale (by decide) (by
      rw [integral _ (by omega) (by omega),Int.mul_comm (speed g).units,Int.mul_right_comm,
        Int.mul_right_comm (n:Int)]
      simp only [scale,Nat.reducePow] at z ⊢;omega)
  let y := speed g*int ((n:Int)*1000000)
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [integral _ (by omega) (by omega),Int.mul_comm (speed g).units,Int.mul_right_comm,
    Int.mul_right_comm (n:Int)] at prod
  have pad : 500100*(scale:Int)-↑(2^1046:Nat) ≤ 1000000*(frac 5001 10000).units ∧
      1000000*(frac 5001 10000).units ≤ 500100*(scale:Int)+↑(2^1046:Nat) := by decide
  have sum := rounding 1049 (by decide) (y.units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at prod pad z ⊢;omega)
  change _ ≤ (padded g n).units*1 ∧ (padded g n).units*1 ≤ _ at sum
  have limit : ((n:Int)*(20*(speed g).units-(2*g.units+33*scale))).natAbs*10000000000000 ≤
      150*scale := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat,Nat.mul_assoc]
    have bound := Nat.mul_le_mul len.2 dist;omega
  rw [Int.mul_sub,Int.mul_left_comm (n:Int) 20] at limit
  simp only [scale,Nat.reducePow] at limit sum prod pad ⊢;omega

-- For the maximum of the ten ceil-divided samples it suffices that
-- one exceeded the whole part and that the tenth is covered.
theorem rate_of_samples (range : 0 ≤ g ∧ g < 20) (whole : (speed g).floor = (m:Int))
    (small : 0 < drift ∧ drift < 50000)
    (positive : ∃ n : Nat, (1 ≤ n ∧ n ≤ 10) ∧ (n:Int)*m*1000000 < (padded g n).floor)
    (ten : (padded g 10).floor ≤ 10*((m:Int)*1000000+drift)) :
    Rate g m drift := by
  have size := (speed_error range).2
  change (speed g).units/(scale:Int) = (m:Int) at whole
  have integral : 1 ≤ m ∧ m ≤ 3 := by simp only [scale,Nat.reducePow] at size whole;omega
  refine ⟨range.1,range.2,integral.1,integral.2,small.1,small.2,?_,?_⟩
  · obtain ⟨n,len,hit⟩ := positive
    have high := (padded_error range len).2
    change _ < (padded g n).units/(scale:Int) at hit
    apply Classical.byContradiction;intro h
    have bad := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_of_not_ge h)) (Int.ofNat_nonneg n)
    rw [Int.mul_left_comm (n:Int) 5000000,excess,Int.mul_add (n:Int),Int.mul_left_comm (n:Int) 2,
      ←Int.mul_assoc (n:Int) _ (scale:Int),Int.mul_sub (n:Int),Int.mul_left_comm (n:Int) 20] at bad
    rw [Int.mul_add (n:Int),Int.mul_left_comm (n:Int) 2] at high
    simp only [scale,Nat.reducePow] at bad high hit;omega
  · have low := (padded_error range (n:=10) (by decide)).1
    change (padded g 10).units/(scale:Int) ≤ _ at ten
    simp only [excess,scale,Nat.reducePow] at low ten ⊢;omega

private def Span (dt : Scalar) (n : Nat) :=
  ((n:Int)*scale-10*dt.units).natAbs ≤ 2^1026 ∧
  ((n:Int)*scale-20*(frac 1 2*dt).units).natAbs ≤ 2^1026

set_option maxHeartbeats 1500000 in
private theorem span (aligned : s.now.val%5 = 0) (legal : legalCut s d) :
    Span (duration s d) (d.val+1) := by
  have all : ∀ i j : Fin 11, i.val < j.val →
      Span (frac (j.val*5) 50 - frac (i.val*5) 50) (j.val-i.val) := by
    unfold Span;decide
  have limit := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  unfold endTick at limit
  let i : Fin 11 := ⟨s.now.val%50/5,by omega⟩
  let j : Fin 11 := ⟨i.val+d.val+1,by dsimp only [i];omega⟩
  have fit := all i j (by dsimp only [j];omega)
  have a : endTick s d - s.now.val + s.now.val%50 = j.val*5 := by dsimp only [endTick,j,i];omega
  have b : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have c : j.val-i.val = d.val+1 := by dsimp only [j];omega
  rw [c] at fit
  rw [duration];dsimp only;rw [a,b];exact fit

private def Probe (g dt : Scalar) (k : Nat) := g*dt+frac 1 2*dt*int k

-- No real-number time model: enclose both products and the addition
-- at the rounded difference of the actual clock endpoints.
private theorem estimate {dt : Scalar} {k : Nat} (clock : Span dt n)
    (length : 1 ≤ n ∧ n ≤ 10) (count : k ≤ 33)
    (base : 0 ≤ g.units ∧ g.units ≤ 400*(scale:Int)) :
    let x := Probe g dt k
    let u := (n:Int)*(2*g.units+(k:Int)*scale)
    (20*x.units-u).natAbs*100000000000 ≤ 3*scale := by
  obtain ⟨time,half⟩ := clock
  have lo := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ n by omega) base.1
  have hi := Int.mul_le_mul_of_nonneg_left (show (n:Int) ≤ 10 by omega) base.1
  have a := Int.mul_le_mul_of_nonneg_left
    (show (n:Int)*scale-↑(2^1026:Nat) ≤ 10*dt.units by omega) base.1
  have b' := Int.mul_le_mul_of_nonneg_left
    (show 10*dt.units ≤ (n:Int)*scale+↑(2^1026:Nat) by omega) base.1
  let u := frac 1 2*dt
  change ((n:Int)*scale-20*u.units).natAbs ≤ 2^1026 at half
  have c := Int.mul_le_mul_of_nonneg_right
    (show (n:Int)*scale-↑(2^1026:Nat) ≤ 20*u.units by omega) (Int.ofNat_nonneg k)
  have e := Int.mul_le_mul_of_nonneg_right
    (show 20*u.units ≤ (n:Int)*scale+↑(2^1026:Nat) by omega) (Int.ofNat_nonneg k)
  have top := Int.mul_le_mul_of_nonneg_right (show (n:Int) ≤ 10 by omega) (Int.ofNat_nonneg k)
  have bot := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg k)
  rw [Int.mul_sub,←Int.mul_assoc,Int.mul_left_comm g.units 10] at a
  rw [Int.mul_add,←Int.mul_assoc g.units (n:Int),Int.mul_left_comm g.units 10] at b'
  rw [Int.sub_mul,Int.mul_right_comm (n:Int),Int.mul_assoc 20] at c
  rw [Int.add_mul,Int.mul_right_comm (n:Int),Int.mul_assoc 20] at e
  have grav := rounding 1032 (by decide) (g.units*dt.units) scale (by decide)
    (by simp only [scale,Nat.reducePow] at a b' base hi ⊢;omega)
  change _ ≤ (g*dt).units*scale ∧ (g*dt).units*scale ≤ _ at grav
  have power := rounding 1032 (by decide) (u.units*(int k).units) scale (by decide)
    (by rw [integral _ (by omega) (by omega),←Int.mul_assoc]
        simp only [scale,Nat.reducePow] at c e top bot ⊢;omega)
  change _ ≤ (u*int k).units*scale ∧ (u*int k).units*scale ≤ _ at power
  rw [integral _ (by omega) (by omega),←Int.mul_assoc u.units] at power
  have sum := rounding 1032 (by decide) ((g*dt).units+(u*int k).units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at a b' c e top bot base lo hi grav power ⊢;omega)
  change _ ≤ (Probe g dt k).units*1 ∧ (Probe g dt k).units*1 ≤ _ at sum
  dsimp only
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 2,Int.mul_comm (n:Int) g.units,←Int.mul_assoc (n:Int) (k:Int)]
  simp only [scale,Nat.reducePow] at a b' c e base grav power sum ⊢;omega

-- Exact shortest difference of adjacent rounded frame endpoints.
def shortest := frac 3 10-frac 2 10

theorem shortest_le : ∀ i : Fin 10, shortest ≤ frac (i.val+1) 10-frac i.val 10 := by decide

-- The 400G clamp cannot bind here. The graph's final min(40, ...)
-- need not be applied to infer these lower tests.
def minimum (g : Scalar) (turns : Nat) := Probe g shortest (turns-30)

-- The capacity scan compares a repeated shortest probe to one long
-- wait. Bound both binary products before taking that difference.
theorem probe_error {i : Nat} (count : i ≤ 63) (base : 0 ≤ g.units ∧ g.units ≤ 400*(scale:Int)) :
    (20*(minimum g i).units-(2*g.units+((i-30:Nat):Int)*scale)).natAbs*100000000000 ≤ 3*scale := by
  simpa only [Int.ofNat_one,Int.one_mul] using estimate (dt:=shortest) (n:=1) (k:=i-30)
    (by unfold Span;decide) (by decide) (by omega) base

theorem travel_error (aligned : s.now.val%5 = 0) (legal : legalCut s d)
    (natural : s.soft = false) (base : 0 ≤ s.gravity.units ∧ s.gravity.units ≤ 400*(scale:Int)) :
    (20*(distance w s d).units-(d.val+1:Int)*BoundaryFlight.Stride.rate s).natAbs*100000000000 ≤ 3*scale := by
  have eq : distance w s d = Probe s.gravity (duration s d) (boost s) := by
    simp [distance,fallDistance,Probe,boost,natural]
  rw [eq,BoundaryFlight.Stride.rate,show min s.gravity.units (400*(scale:Int)) = s.gravity.units by omega]
  exact estimate (n:=d.val+1) (k:=boost s) (span aligned legal) (by omega) (by unfold boost;omega) base

private theorem probe_bound {i : Nat} (speed : Rate g m drift) (count : i ≤ 63) :
    20*(minimum g i).units < (20*(m:Int)-33+((i-30:Nat):Int)+1)*scale := by
  obtain ⟨pos,small,_,_,_,step,_,upper⟩ := speed
  have base : 0 ≤ g.units ∧ g.units ≤ 400*(scale:Int) :=
    ⟨Int.le_trans (by decide : 0 ≤ (0:Scalar).units) pos,Int.le_trans (Int.le_of_lt small) (by decide)⟩
  have near := probe_error count base
  simp only [excess,scale,Nat.reducePow] at near upper ⊢;omega

theorem minimum_turns {i : Nat} (speed : Rate g m drift) (count : i ≤ 63)
    (fast : int m < minimum g i) : i = 63 := by
  have size := speed.2.2.2.1
  have limit := probe_bound speed count
  change (int m).units < _ at fast
  rw [integral _ (by omega) (by omega)] at fast
  simp only [scale,Nat.reducePow] at fast limit;omega

-- All slower launches lie on parallel lanes, spaced by .05 cell.
def lane (s : State) (m : Nat) := 20*(m:Int) - 33 + boost s

def Sample (s : State) (m drift n : Nat) (x : Scalar) :=
  1 ≤ x ∧
  (s.soft → 39*(scale:Int) ≤ x.units) ∧
  (s.soft = false →
    (n:Int)*lane s m*scale < 20*x.units ∧
    (n:Int)*lane s m*50000 ≤ sharp x.units ∧
    -sharp (-x.units) ≤ (n:Int)*lane s m*50000+(n:Int)*drift ∧
    Accurate s n x)

theorem infinite_floor (sdf : w.handling.sdf = 41) (soft : s.soft)
    (aligned : s.now.val%5 = 0) (legal : legalCut s d) :
    39*(scale:Int) ≤ (distance w s d).units := by
  have eq : distance w s d = Probe 400 (duration s d) (boost s) := by
    simp [distance,fallDistance,Probe,boost,sdf,soft]
  have high := estimate (span aligned legal) (n:=d.val+1) (k:=boost s)
    (by omega) (by unfold boost;omega) (g:=400) (by decide)
  have extra := Int.mul_nonneg (Int.ofNat_nonneg (d.val+1)) (Int.ofNat_nonneg (boost s))
  rw [eq];dsimp only at high
  rw [show (400:Scalar).units = 400*(scale:Int) by decide,Int.mul_add,
    ←Int.mul_assoc (↑(d.val+1:Nat):Int) (boost s : Int)] at high
  simp only [scale,Nat.reducePow] at high ⊢;omega

set_option maxHeartbeats 800000 in
theorem sample (sdf : w.handling.sdf = 41) (speed : Rate s.gravity m drift)
    (enough : 20 ≤ lane s m) (aligned : s.now.val%5 = 0) (legal : legalCut s d) :
    Sample s m drift (d.val+1) (distance w s d) := by
  have clock := span aligned legal
  let n := d.val+1
  have length : 1 ≤ n ∧ n ≤ 10 := by dsimp only [n];omega
  have count : boost s ≤ 33 := by unfold boost;omega
  cases soft : s.soft with
  | true =>
    have floor := infinite_floor sdf soft aligned legal
    exact ⟨Int.le_trans (by decide : (1:Scalar).units ≤ 39*(scale:Int)) floor,
      fun _ => floor,fun h => by rw [soft] at h;cases h⟩
  | false =>
    have eq : distance w s d = Probe s.gravity (duration s d) (boost s) := by
      simp [distance,fallDistance,Probe,boost,soft]
    obtain ⟨pos,small,_,_,_,_,lower,upper⟩ := speed
    have base : 0 ≤ s.gravity.units ∧ s.gravity.units ≤ 400*(scale:Int) :=
      ⟨Int.le_trans (by decide : 0 ≤ (0:Scalar).units) pos,Int.le_trans (Int.le_of_lt small) (by decide)⟩
    let x := distance w s d
    have close := estimate clock length count base
    rw [←eq] at close
    change (20*x.units-(n:Int)*(2*s.gravity.units+(boost s:Int)*scale)).natAbs*100000000000 ≤ 3*scale at close
    have identity : (n:Int)*(2*s.gravity.units+(boost s:Int)*scale) =
        (n:Int)*excess s.gravity m+(n:Int)*lane s m*scale := by
      rw [Int.mul_assoc (n:Int) (lane s m),←Int.mul_add];congr 1
      simp only [excess,lane,Int.add_mul,Int.sub_mul];omega
    have fit : Accurate s n x := by
      rw [Accurate,BoundaryFlight.Stride.rate,show min s.gravity.units (400*(scale:Int)) = s.gravity.units by omega]
      unfold boost at close;omega
    rw [identity] at close
    have l := Int.mul_le_mul_of_nonneg_left lower (Int.ofNat_nonneg n)
    have u := Int.mul_le_mul_of_nonneg_left upper (Int.ofNat_nonneg n)
    rw [Int.mul_left_comm (n:Int) 5000000] at l
    rw [Int.mul_left_comm (n:Int) 500000000000,←Int.mul_assoc (n:Int) _ (scale:Int),
      Int.mul_add (n:Int),←Int.mul_assoc (n:Int) (drift:Int)] at u
    have floor := Int.mul_le_mul_of_nonneg_left enough (Int.ofNat_nonneg n)
    have over : (n:Int)*lane s m*scale < 20*x.units := by
      simp only [scale,Nat.reducePow] at l close ⊢;omega
    change Sample s m drift n x
    refine ⟨?_,(fun h => by rw [soft] at h;cases h),fun _ => ⟨over,?_,?_,fit⟩⟩
    · change (1:Scalar).units ≤ x.units
      rw [unit_one];simp only [scale,Nat.reducePow] at over ⊢;omega
    · simp only [sharp,scale,Nat.reducePow] at over ⊢;omega
    · simp only [sharp,scale,Nat.reducePow] at u close ⊢;omega

def lower (b : Body) := min 999999 (trial b (frac 4999 10000))
def upper (b : Body) := min 999999 (trial b (frac 5001 10000))

def alignedBand (b : Body) := lower b/50000 = upper b/50000

-- A nudge from exact zero spends the reserved cell, not an additional
-- cell per wait. A reset to .1 has residue zero in these coordinates.
def offset (h : Int) := max 1 (h%50000)
def start (b : Body) := offset (upper b)
def cut (b : Body) (drift : Nat) := (50000-(start b).toNat+drift-1)/drift

theorem threshold (pos : 0 < drift) (b : Body) (t : Nat) :
    cut b drift ≤ t ↔ 50000 ≤ start b+(t:Int)*drift := by
  have range : 1 ≤ start b ∧ start b < 50000 := by unfold start offset;omega
  have exact := Int.toNat_of_nonneg (show 0 ≤ start b by omega)
  rw [cut,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,←Int.ofNat_mul];omega

private theorem initial (reg : Regular b) (free : blocked w.board b.pose = false)
    (band : alignedBand b) (raw : Raw b.y b.pose.row c.y c.pose.row) :
    offset (cell c) ≤ start b := by
  have bracketed : cell c = trial b (frac 4999 10000) ∨ cell c = trial b (frac 5001 10000) :=
    bracket reg free _ _ raw
  have bounds := cell_range c
  have le : lower b ≤ upper b := by
    let y := (b.y-int (b.pose.row-1))*1000000
    have ord : (y+frac 4999 10000).units ≤ (y+frac 5001 10000).units :=
      ordered (Int.add_le_add_left (by decide) y.units) (by decide)
    change min 999999 (max 1 ((y+frac 4999 10000).units/(scale:Int))) ≤
      min 999999 (max 1 ((y+frac 5001 10000).units/(scale:Int)))
    simp only [scale,Nat.reducePow];omega
  have alt : cell c = lower b ∨ cell c = upper b := by unfold lower upper;omega
  unfold alignedBand at band
  unfold start offset;omega

theorem residue (fly : Flight w b c x) (clock : Sample s m drift n x) (natural : s.soft = false) :
    offset (cell c) ≤ offset (cell b)+(n:Int)*drift := by
  obtain ⟨_,_,k,l,u,rem⟩ := fly
  obtain ⟨_,lo,hi,_⟩ := clock.2.2 natural
  dsimp only at rem
  unfold offset;omega

-- A gate has no cheaper incoming charge than a full-speed launch.
-- This is the graph's minimum-turn test; a smaller count would give
-- a rate at least .05 cell below the full-charge one.
theorem support (speed : Rate s.gravity m drift) (full : s.body.turns.val = 63)
    (clock : Sample s m drift n x) (time : 0 < n) (fly : Flight w s.body c x)
    (ground : grounded w.board c.pose) (narrow : rows s.body c ≤ 2*(m:Int)) :
    n = 1 ∧ rows s.body c = (m:Int)+1 ∧ 50000 ≤ offset (cell s.body)+drift := by
  obtain ⟨_,_,pos,small,_,step,_⟩ := speed
  obtain ⟨_,stop,k,_,hi,rem⟩ := fly
  have paid := stop ground
  have natural : s.soft = false := by
    cases h : s.soft
    · rfl
    · have far := clock.2.1 h
      simp only [scale,Nat.reducePow] at far paid;omega
  obtain ⟨over,_,top,_⟩ := clock.2.2 natural
  have hot : lane s m = 20*(m:Int) := by simp only [lane,boost,full];omega
  rw [hot,Int.mul_left_comm (n:Int) 20] at over
  have fast : (n:Int)*m < rows s.body c := by
    simp only [scale,Nat.reducePow] at over paid;omega
  have one : n = 1 := by
    apply Classical.byContradiction;intro long
    have := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ n by omega) (Int.ofNat_nonneg m)
    omega
  rw [one,Int.ofNat_one,Int.one_mul] at fast
  rw [one,hot,Int.ofNat_one,Int.one_mul,Int.one_mul] at top
  have range := cell_range s.body
  dsimp only at rem
  unfold offset;omega

-- A prefix has not set a record. Keep the charge, reset and raw-height
-- information at the physical vertex, before any reverse-graph merge.
structure Launch (w : World) (root : State) (m drift : Nat) : Prop where
  ready : Carry.Ready w root
  regular : Regular root.body
  held : root.held
  cap : root.body.resets.val = 15
  live : root.done = false
  clock : root.now.val%5 = 0
  band : alignedBand root.body
  speed : Rate root.gravity m drift
  probe : 1 ≤ minimum root.gravity root.body.turns.val

private theorem Launch.enough (h : Launch w root m drift) : 20 ≤ lane root m := by
  have limit := probe_bound (i:=root.body.turns.val) h.speed (by omega)
  have one : (scale:Int) ≤ (minimum root.gravity root.body.turns.val).units := by
    rw [←unit_one];exact h.probe
  simp only [lane,boost,scale,Nat.reducePow] at one limit ⊢;omega

private def budget (root s : State) (drift : Nat) :=
  start root.body+((here s-here root:Nat):Int)*drift

private def PhaseAt (root : State) (b : Body) (credit : Int) :=
  Raw root.body.y root.body.pose.row b.y b.pose.row ∨ Grid b ∧ offset (cell b) ≤ credit

private theorem reserve (root s : State) (drift : Nat) :
    start root.body ≤ budget root s drift :=
  Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))

private theorem current (source : Launch w root m drift)
    (past : PhaseAt root s.body (budget root s drift)) : offset (cell s.body) ≤ budget root s drift :=
  past.elim (fun raw => Int.le_trans (initial source.regular source.ready.valid.free source.band raw)
    (reserve ..)) And.right

private def Wait (w : World) (m drift : Nat) (s q : State) (n : Nat) :=
  ∃ d, n = d.val+1 ∧ q = gravity w s d ∧ legalCut s d ∧ Sample s m drift n (distance w s d)

private theorem inherit_phase {k : Bool} (source : Launch w root m drift)
    (a : Active w s.body) (on' : s.done = false) (live : q.done = false)
    (full : q.body.resets.val = 15) (past : PhaseAt root s.body (budget root s drift))
    (step : Aperture.Motion w 2000000 s q n k) (clock : n = 0 ∨ Wait w m drift s q n)
    (begin : here root ≤ here s) (stamp : here q = here s+n) :
    PhaseAt root q.body (budget root q drift) := by
  have v := Reach.restored a.1 (Window.cell a.good).2.1
  have old := current source past
  have paid : budget root q drift = budget root s drift+(n:Int)*drift := by
    unfold budget
    rw [show here q-here root = here s-here root+n by omega,Int.ofNat_add,Int.add_mul,Int.add_assoc]
  have more : budget root s drift ≤ budget root q drift := by
    rw [paid];exact Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
  cases step with
  | slide flat _ _ =>
    have next := Int.le_trans old more
    rw [←flat.1] at next
    rcases flat.2 with ⟨row,y⟩|g
    · exact past.imp (fun raw => by rwa [row,y]) (fun h => ⟨h.1.copy row y,next⟩)
    · exact Or.inr ⟨g,next⟩
  | twist r p i ok body _ _ =>
    unfold PhaseAt;rw [body]
    by_cases reset : i > 1 ∧ s.body.total.val ≤ 30
    · obtain ⟨g,eq⟩ := turn_grid v ok (.inr reset)
      have first : 1 ≤ start root.body := by unfold start offset;omega
      right;refine ⟨g,?_⟩
      rw [eq,if_pos reset,show offset 100000 = 1 by decide];exact Int.le_trans first (reserve ..)
    rcases past with raw|⟨g,_⟩
    · exact .inl (shifted v ok reset raw)
    obtain ⟨next,eq⟩ := turn_grid v ok (.inl g)
    exact .inr ⟨next,by rw [eq,if_neg reset];exact Int.le_trans old more⟩
  | fall _ time _ natural _ _ _ _ _ _ =>
    obtain ⟨d,_,eq,legal,clock'⟩ := clock.resolve_left (by omega)
    have flight : Flight w s.body q.body (distance w s d) := by
      rw [eq] at live full ⊢
      exact capped_wait a on' legal clock'.1 live full
    right;refine ⟨flight.1,?_⟩
    rw [paid];exact Int.le_trans (residue flight clock' natural) (Int.add_le_add_right old _)

-- The geometry certificate is local. `inside` contains the desired
-- lock vertices and is closed backwards under taps. Each incoming ray
-- ends on support, never on a pending signature. Charge labels are
-- lower bounds; they need not encode the actual rotation history.
structure Layout (w : World) (root : State) (m : Nat) (wanted : Spatial.Signature → Prop) where
  vertex : Target → Prop
  inside : Target → Prop
  charge : Target → Nat
  outside : ¬inside root.target
  source : vertex root.target ∧ charge root.target ≤ root.body.turns.val
  covers : ∀ z : Target, wanted z.key → inside z
  high : ∀ z, vertex z → signed root.body.low ≤ signed z.pose.y
  edges : ∀ (s : State) (a : Action), Active w s.body → s.done = false → s.held →
    s.gravity = root.gravity → s.body.low = root.body.low → s.body.resets.val = 15 →
    vertex s.target → ¬inside s.target →
    max (charge s.target) root.body.turns.val ≤ s.body.turns.val →
    let q := (motion w).step s a
    (q.done = false → vertex q.target ∧ charge q.target ≤ q.body.turns.val) ∧
    (inside q.target →
      (∃ d, a = .wait d) ∧ grounded w.board q.body.pose ∧
      rows s.body q.body ≤ 2*(m:Int) ∧ ¬wanted q.target.key ∧
      int m < minimum root.gravity (max (charge s.target) root.body.turns.val))

variable {wanted : Spatial.Signature → Prop} {layout : Layout w root m wanted}

private structure Prefix (layout : Layout w root m wanted) (drift : Nat) (s : State) : Prop where
  active : Active w s.body
  held : s.held
  live : s.done = false
  aligned : s.now.val%5 = 0
  begin : here root ≤ here s
  speed : s.gravity = root.gravity
  low : s.body.low = root.body.low
  cap : s.body.resets.val = 15
  vertex : layout.vertex s.target
  charge : max (layout.charge s.target) root.body.turns.val ≤ s.body.turns.val
  outside : ¬layout.inside s.target
  phase : PhaseAt root s.body (budget root s drift)

private theorem Prefix.startHere (source : Launch w root m drift) :
    Prefix layout drift root :=
  ⟨regular_active source.ready.valid.free source.regular,source.held,source.live,source.clock,
    Nat.le_refl _,rfl,rfl,source.cap,layout.source.1,by have := layout.source.2;omega,
    layout.outside,.inl .start⟩

-- A live step above the opening low cannot clear either local counter.
private theorem counters {a : Action} {k : Bool} (src : Prefix layout drift s)
    (run : q = (motion w).step s a) (high : signed root.body.low ≤ signed q.body.pose.y)
    (step : Report w 2000000 s q n k) :
    q.held ∧ q.body.low = root.body.low ∧ q.body.resets.val = 15 ∧
      root.body.turns.val ≤ q.body.turns.val := by
  have h := src.low
  have stayed := step.change.resolve_right fun change => by
    obtain ⟨less,eq,_⟩ := change
    rw [h,eq] at less;omega
  have next := Reach.step (s:=s) (Reach.restored src.active.1 (Window.cell src.active.good).2.1) a
  rw [←run] at next
  have held := next.held src.held
  have cost := next.cost
  change min 40 (q.body.low.val-126)*16+(15-q.body.resets.val)+(if q.held then 0 else 41*16) ≤
    min 40 (s.body.low.val-126)*16+(15-s.body.resets.val)+(if s.held then 0 else 41*16) at cost
  rw [held,src.held,stayed.1,src.cap] at cost
  have charge := src.charge
  exact ⟨held,stayed.1.trans h,by omega,Nat.le_trans (by omega) stayed.2⟩

-- This inclusive bound is exactly the last beat strictly before a
-- gravity update, even if the query began in the middle of a frame.
def stable (root s : State) := s.now.val/50 ≤ max (root.now.val/50) 7200

private theorem advance (source : Launch w root m drift) (src : Prefix layout drift s)
    (a : Action) (live : ((motion w).step s a).done = false)
    (time : stable root ((motion w).step s a)) :
    let q := (motion w).step s a
    ∃ n k, Move w s q n k ∧ (n = 0 ∨ Wait w m drift s q n) ∧
      here q = here s+n ∧ q.now.val%5 = 0 ∧ q.gravity = root.gravity := by
  have tap (a : Action) (notWait : ∀ d, a ≠ .wait d)
      (same : ((motion w).step s a).now = s.now)
      (alive : ((motion w).step s a).done = false) :
      ∃ k, Move w s ((motion w).step s a) 0 k ∧
        ((motion w).step s a).gravity = root.gravity := by
    obtain ⟨k,move⟩ := classify a src.held src.live alive (fun d eq => False.elim (notWait d eq))
    have speed := (TurnTravel.path w s [a] src.active).2 same
    refine ⟨k,?_,speed.trans src.speed⟩
    cases a with
    | wait d => exact False.elim (notWait d rfl)
    | release _ | press _ => exact move
  cases a with
  | release k =>
    have same : ((motion w).step s (.release k)).now = s.now := by
      cases k <;> simp [motion,Motion.step,src.live]
    obtain ⟨z,move,speed⟩ := tap (.release k) (by simp) same live
    exact ⟨0,z,move,.inl rfl,by simp [here,same],by rw [same];exact src.aligned,speed⟩
  | press k =>
    have same : ((motion w).step s (.press k)).now = s.now := press_clock ..
    obtain ⟨z,move,speed⟩ := tap (.press k) (by simp) same live
    exact ⟨0,z,move,.inl rfl,by simp [here,same],by rw [same];exact src.aligned,speed⟩
  | wait d =>
    change stable root (gravity w s d) at time
    dsimp only [motion,Motion.step]
    cases legal : legalCut s d with
    | false =>
      have idle : gravity w s d = s := by simp [gravity,legal]
      rw [idle]
      exact ⟨0,false,.flags _ rfl rfl rfl,.inl rfl,rfl,src.aligned,src.speed⟩
    | true =>
      have speed := src.speed
      have hot : Rate s.gravity m drift := by rw [speed];exact source.speed
      have enough : 20 ≤ lane s m := by
        have := src.charge
        have h := source.enough
        simp only [lane,boost] at h ⊢;omega
      have fit := sample source.ready.sdf hot enough src.aligned legal
      have clock := gravity_clock w s d src.live legal
      have begin := src.begin
      simp only [stable,clock] at time
      unfold here at begin
      have fixed : ¬(endTick s d%50 == 0 && decide (endTick s d/50 > 7200)) = true := by
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
        unfold endTick at time ⊢;omega
      refine ⟨d.val+1,false,.fall d src.live legal src.aligned live (fun nat _ => ⟨fit.1,(fit.2.2 nat).2.2.2⟩),
        .inr ⟨d,rfl,rfl,legal,fit⟩,?_,?_,?_⟩
      · simp only [here,clock,endTick];omega
      · rw [clock];unfold endTick;omega
      · rw [gravity,if_neg (by simp [src.live,legal])]
        dsimp only;rw [if_neg fixed,(Timed.fixed_clock ..).1];exact speed

def Before (layout : Layout w root m wanted) (s : State) : List Action → Prop
  | [] => ¬layout.inside s.target
  | a::tail => ¬layout.inside s.target ∧ Before layout ((motion w).step s a) tail

structure Entry (layout : Layout w root m wanted) (drift : Nat) (s : State) : Prop where
  active : Active w s.body
  held : s.held
  outside : ¬layout.inside s.target
  vertex : layout.vertex s.target
  legal : legalCut s 0
  full : s.body.turns.val = 63
  inside : layout.inside (gravity w s 0).target
  live : (gravity w s 0).done = false
  support : grounded w.board (gravity w s 0).body.pose
  width : rows s.body (gravity w s 0).body = (m:Int)+1
  stamp : here (gravity w s 0) = here s+1
  earliest : here root+cut root.body drift ≤ here (gravity w s 0)

private theorem arrive (source : Launch w root m drift) (src : Prefix layout drift s)
    (legal : legalCut s d) (live : (gravity w s d).done = false)
    (full : (gravity w s d).body.resets.val = 15)
    (inside : layout.inside (gravity w s d).target)
    (floor : grounded w.board (gravity w s d).body.pose)
    (narrow : rows s.body (gravity w s d).body ≤ 2*(m:Int))
    (charge : int m < minimum root.gravity (max (layout.charge s.target) root.body.turns.val)) :
    d = 0 ∧ Entry layout drift s := by
  have hot : Rate s.gravity m drift := by rw [src.speed];exact source.speed
  have charged : s.body.turns.val = 63 := by
    have bound := src.charge
    have fullSpeed := minimum_turns source.speed (by omega) charge
    omega
  have enough : 20 ≤ lane s m := by
    have := source.speed.2.2.1
    simp only [lane,boost,charged];omega
  have clock := sample source.ready.sdf hot enough src.aligned legal
  have fly := capped_wait src.active src.live legal clock.1 live full
  obtain ⟨one,width,cross⟩ := support hot charged clock (Nat.succ_pos _) fly floor narrow
  have zero : d = 0 := Fin.ext (show d.val = 0 by omega)
  subst d
  have stamp : here (gravity w s 0) = here s+1 := by
    rw [here,gravity_clock _ _ _ src.live legal]
    simp only [endTick,here,show (0:Fin 10).val = 0 from rfl];omega
  refine ⟨rfl,src.active,src.held,src.outside,src.vertex,legal,charged,inside,live,floor,width,stamp,?_⟩
  have old := current source src.phase
  have lower := src.begin
  have enough : cut root.body drift ≤ here s-here root+1 := by
    apply (threshold source.speed.2.2.2.2.1 _ _).mpr
    rw [Int.ofNat_add,Int.add_mul,Int.ofNat_one,Int.one_mul]
    unfold budget at old;omega
  omega

-- Reaching a live vertex inside the closure or earning a pending lock
-- suffices. In particular an absorbed overshoot at the mouth cannot
-- supply the suffix of a winning tape.
def Reached (layout : Layout w root m wanted) (s : State) :=
  layout.inside s.target ∧ (s.done = false ∨ wanted s.target.key)

private theorem trace (source : Launch w root m drift) (src : Prefix layout drift s)
    (l : List Action) (time : stable root (play w s l)) (goal : Reached layout (play w s l)) :
    ∃ pre tail, l = pre ++ .wait 0 :: tail ∧ Before layout s pre ∧ Entry layout drift (play w s pre) := by
  induction l generalizing s with
  | nil => exact False.elim (src.outside goal.1)
  | cons a l ih =>
    let q := (motion w).step s a
    change stable root (play w q l) at time
    change Reached layout (play w q l) at goal
    have edges := layout.edges s a src.active src.live src.held src.speed src.low src.cap
      src.vertex src.outside src.charge
    have live : q.done = false := by
      cases h : q.done
      · rfl
      · have same : play w q l = q := stopped w q l h
        rw [same] at goal
        have paid := goal.2.resolve_left (by rw [h];decide)
        exact False.elim ((edges.2 goal.1).2.2.2.1 paid)
    have earlier : stable root q := by
      have := clock_lower w q l
      unfold stable play at time;unfold stable;omega
    obtain ⟨n,k,move,when',stamp,aligned,speed⟩ := advance source src a live earlier
    have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
    have pos : 0 ≤ s.gravity.units := by
      rw [src.speed];exact Int.le_trans (by decide : 0 ≤ (0:Scalar).units) source.ready.gravity.1
    have base : Base s 2000000 := by
      simp only [Base,scale,Nat.reducePow];omega
    have step := report source.ready.sdf v pos move base
    obtain ⟨vertex,turns⟩ := edges.1 live
    obtain ⟨held,low,cap,charge⟩ := counters src (q:=q) rfl (layout.high _ vertex) step
    by_cases hit : layout.inside q.target
    · obtain ⟨⟨d,rfl⟩,floor,narrow,_,full⟩ := edges.2 hit
      have legal : legalCut s d := by
        cases h : legalCut s d
        · have same : q = s := by simp [q,motion,Motion.step,gravity,h]
          rw [same] at hit;exact False.elim (src.outside hit)
        · rfl
      obtain ⟨rfl,entry⟩ := arrive source src legal live cap hit floor narrow full
      exact ⟨[],l,rfl,src.outside,entry⟩
    have next : Prefix layout drift q :=
      ⟨(TurnTravel.path w s [a] src.active).1,held,live,aligned,
        by change here root ≤ here ((motion w).step s a);rw [stamp];have := src.begin;omega,
        speed,low,cap,vertex,by change layout.charge q.target ≤ q.body.turns.val at turns;omega,hit,
        inherit_phase source src.active src.live live cap src.phase step.motion when' src.begin stamp⟩
    obtain ⟨pre,tail,eq,before,entry⟩ := ih next time goal
    exact ⟨a::pre,tail,by rw [eq];rfl,⟨src.outside,before⟩,entry⟩

-- A real play prefix ending at the *first* entrance, not just some
-- decomposition of its final pose. Presses, releases and uncut waits
-- all use the same State and motion.step as replay.
theorem first_entry (source : Launch w root m drift) (layout : Layout w root m wanted)
    (l : List Action) (time : stable root (play w root l)) (goal : Reached layout (play w root l)) :
    ∃ pre tail, l = pre ++ .wait 0 :: tail ∧ Before layout root pre ∧
      Entry layout drift (play w root pre) :=
  trace source (Prefix.startHere source) l time goal

-- The graph may use any superset of the zero-time closure of the
-- width m+1 ports. This formulation also covers a final hard drop.
structure OnCut (layout : Layout w root m wanted) (ports : Spatial.Signature → Prop) where
  marked : Target → Prop
  port : ∀ s : State, Active w s.body → s.held → layout.vertex s.target → ¬layout.inside s.target →
    let q := gravity w s 0
    layout.inside q.target → q.done = false → grounded w.board q.body.pose →
    rows s.body q.body = (m:Int)+1 → marked q.target
  tap : ∀ (s : State) (a : Action), Active w s.body → s.held → s.done = false → marked s.target →
    let q := (motion w).step s a
    here q = here s → (q.done = false → marked q.target) ∧ (q.locked → ports q.target.key)

private theorem OnCut.collect {ports : Spatial.Signature → Prop} (h : OnCut layout ports)
    (a : Active w s.body) (held : s.held) (live : s.done = false) (mark : h.marked s.target)
    (l : List Action) (same : here (play w s l) = here s) (paid : (play w s l).locked) :
    ports (play w s l).target.key := by
  induction l generalizing s with
  | nil => change s.locked = true at paid;simp [State.done,paid] at live
  | cons k l ih =>
    let q := (motion w).step s k
    change here (play w q l) = here s at same
    change (play w q l).locked = true at paid
    change ports (play w q l).target.key
    have first : here s ≤ here q := Agenda.lower w s [k]
    have last := Agenda.lower w q l
    have now : here q = here s := by omega
    have step := h.tap s k a held live mark now
    cases active : q.done with
    | true =>
      rw [play,stopped w q l active] at paid ⊢;exact step.2 paid
    | false =>
      have v := Reach.restored a.1 (Window.cell a.good).2.1
      exact ih (s:=q) (TurnTravel.path w s [k] a).1 ((Reach.step (s:=s) v k).held held)
        active (step.1 active) (by omega) paid

-- Only the part of the query up to the threshold needs stable gravity.
-- Every other pending signature has a whole extra beat as lower bound.
theorem lock_time {ports : Spatial.Signature → Prop} (source : Launch w root m drift)
    (layout : Layout w root m wanted) (closed : OnCut layout ports)
    (l : List Action) (locked : (play w root l).locked) (paid : wanted (play w root l).target.key)
    (time : min (here (play w root l)) (here root+cut root.body drift) / 10 ≤
      max (root.now.val/50) 7200) :
    let q := play w root l
    here root+cut root.body drift ≤ here q ∧
    (¬ports q.target.key → here root+cut root.body drift+1 ≤ here q) := by
  dsimp only
  by_cases early : here (play w root l) ≤ here root+cut root.body drift
  · have stable' : stable root (play w root l) := by unfold stable;unfold here at time early;omega
    obtain ⟨pre,tail,eq,_,entry⟩ := first_entry source layout l stable'
      ⟨layout.covers _ paid,.inr paid⟩
    let s := play w root pre
    let q := gravity w s 0
    have result : play w root l = play w q tail := by rw [eq,play,List.foldl_append];rfl
    have later := Agenda.lower w q tail
    have first : here root+cut root.body drift ≤ here q := entry.earliest
    rw [result] at early locked ⊢
    have mark := closed.port s entry.active entry.held entry.vertex entry.outside entry.inside
      entry.live entry.support entry.width
    have v := Reach.restored entry.active.1 (Window.cell entry.active.good).2.1
    have member := closed.collect (s:=q) (TurnTravel.path w s [.wait 0] entry.active).1
      ((Reach.step (s:=s) v (.wait 0)).held entry.held) entry.live mark tail (by omega) locked
    exact ⟨by omega,fun miss => False.elim (miss member)⟩
  · exact ⟨by omega,fun _ => by omega⟩

-- The restored I at tick 90. Use the exact binary64 words from the
-- snapshot: y = 17.000000499999995 is not a normalized grid point.
def shaft : World :=
  ⟨[297864933632,137585771553,1348501632,276052455793,38656425986,1343228032,
    9877745168,68996424973,13053198704,21474936962],none,false,⟨2,10,0,41,true,true,false⟩⟩

def opening : State :=
  ⟨⟨Pose.make .i 3 19,⟨4625478292426947535⟩,coord (-1),.plain,15,61,28,frac 119 4⟩,
    90,⟨4615063774442911118⟩,false,true,0,false,false⟩

set_option maxHeartbeats 800000 in
theorem calibration :
    Launch shaft opening 2 3 ∧
    (speed opening.gravity).floor = 2 ∧
    (∀ i : Fin 10, ((padded opening.gravity (i.val+1)).floor.toNat+i.val)/(i.val+1) = 2000003) ∧
    lower opening.body = 1 ∧ upper opening.body = 1 ∧
    minimum opening.gravity 62 < 2 ∧ 2 < minimum opening.gravity 63 ∧
    cut opening.body 3 = 16667 ∧
    start opening.body+16666*3 = 49999 ∧ start opening.body+16667*3 = 50002 := by
  have valid : Reach.Valid shaft opening.body := Reach.restored (by decide) (by decide)
  have rate : Rate opening.gravity 2 3 :=
    rate_of_samples (by decide) (by decide) (by decide) ⟨1,by decide⟩ (by decide)
  refine ⟨⟨⟨valid,by decide,by decide⟩,?_,by decide,by decide,by decide,by decide,?_,rate,by decide⟩,?_⟩
  · unfold Regular;decide
  · unfold alignedBand;decide
  · decide

theorem shaft_lock {ports : Spatial.Signature → Prop}
    (layout : Layout shaft opening 2 wanted) (closed : OnCut layout ports)
    (l : List Action) (locked : (play shaft opening l).locked)
    (paid : wanted (play shaft opening l).target.key) :
    let q := play shaft opening l
    16667 ≤ here q-here opening ∧ (¬ports q.target.key → 16668 ≤ here q-here opening) := by
  have limit : here opening+cut opening.body 3 = 16685 := by
    rw [calibration.2.2.2.2.2.2.2.1];decide
  have clock : min (here (play shaft opening l)) (here opening+cut opening.body 3) / 10 ≤
      max (opening.now.val/50) 7200 := by omega
  have bound := lock_time calibration.1 layout closed l locked paid clock
  have startHere : here opening = 18 := by decide
  dsimp only at bound ⊢
  exact ⟨by omega,fun miss => by have := bound.2 miss;omega⟩

end FirstLock.OrbitEntry
