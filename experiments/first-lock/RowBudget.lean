import OrbitSchedule

/- Graph::pays_rows, cumulative branch. Price only the waits which
   spend phase. A blocked probe, an instant slam and a release can
   move the clock or the piece, but cannot increase the bill. -/
namespace FirstLock.RowBudget
open Scalar Dominance Aperture OrbitEntry Agenda
open TurnTravel (Active ordered mul_nonneg)
open BoundaryFlight.Stride (Accurate Grid cell cell_range rate sharp turn_grid live_wait slam_course)

variable {w : World} {root s q : State} {b : Body} {x g h : Scalar} {d : Fin 10}
  {i j m n t u a : Nat} {kick : Bool}

-- Absolute beat of the first gravity update, less the opening stamp.
-- The flight ending exactly there still uses the old speed.
def stable (root : State) := max (7201*50-root.now.val) (50-root.now.val%50) / 5

private theorem interval (aligned : root.now.val%5 = 0) :
    stable root = (max (here root/10) 7200+1)*10-here root := by
  unfold stable here;omega

def base (root : State) (t : Nat) :=
  if t < stable root then root.gravity else root.gravity+increment

-- Exact integer units for a microcell. Reserve .50005 for the last
-- rounding and .00004 for the distance sample; Rust charges .5001.
def unit : Int := 100000*scale

def fee (m : Nat) (g : Scalar) (i : Nat) :=
  max 0 (((m:Int)*scale-(minimum g i).units)*100000000000+50009*scale)

theorem probe_mono (pos : 0 ≤ g.units) (up : g ≤ h) (le : i ≤ j) (cap : j ≤ 63) :
    minimum g i ≤ minimum h j := by
  have span : 0 ≤ shortest.units := by decide
  have grav : (g*shortest).units ≤ (h*shortest).units :=
    round_le (Int.mul_nonneg pos span) (Int.mul_le_mul_of_nonneg_right up span) (by decide)
  have charge : (int (i-30:Nat)).units ≤ (int (j-30:Nat)).units := by
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have boost : (frac 1 2*shortest*int (i-30:Nat)).units ≤ (frac 1 2*shortest*int (j-30:Nat)).units :=
    ordered (Int.mul_le_mul_of_nonneg_left charge (by decide)) (by decide)
  exact ordered (Int.add_le_add grav boost) (by decide)

private theorem fee_mono (pos : 0 ≤ root.gravity.units) (small : root.gravity < 20)
    (le : i ≤ j) (cap : j ≤ 63) (time : u ≤ t) :
    fee m (base root t) j ≤ fee m (base root u) i := by
  have inc := BoundaryFlight.Stride.rising (q:={root with gravity:=root.gravity+increment})
    (s:=root) (.inr rfl) pos
  have rise : root.gravity.units ≤ (root.gravity+increment).units := by
    have low : root.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt small) (by decide)
    dsimp only at inc;omega
  have monotone : (base root u).units ≤ (base root t).units ∧ 0 ≤ (base root u).units := by
    unfold base;split <;> split <;> omega
  have p : (minimum (base root u) i).units ≤ (minimum (base root t) j).units :=
    probe_mono monotone.2 monotone.1 le cap
  unfold fee;omega

-- Capacity is zero for skipped charges. The cap at 63 admits all
-- remaining beats. Earlier buckets may have empty vertical spans.
structure Table where
  limit : Nat
  capacity : Nat → Nat
  top : Nat → Int
  bottom : Nat → Int

variable {p : Table}

def finish (p : Table) : Nat → Nat
  | 0 => 0
  | i+1 => min p.limit (finish p i+p.capacity i)

-- Cost of the first i buckets, in the order used by the Rust loop.
def bill (p : Table) (root : State) (m : Nat) : Nat → Int
  | 0 => 0
  | i+1 =>
    let duration := finish p (i+1)-finish p i
    let opening := min duration (stable root-finish p i)
    bill p root m i + opening*fee m root.gravity i +
      (↑(duration-opening:Nat):Int)*fee m (root.gravity+increment) i

private theorem bounded (p : Table) (i : Nat) : finish p i ≤ p.limit := by
  cases i <;> rw [finish] <;> omega

private theorem grows (p : Table) (le : i ≤ j) : finish p i ≤ finish p j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih => rw [finish];have := bounded p k;omega

-- Index the same loop by beat, not by charge. If a real tape has
-- used at most the first i capacities, no billed beat can be more
-- expensive there than in the earliest-fill schedule.
private def bucket (p : Table) : Nat → Nat → Nat
  | 0,_ => 0
  | i+1,t => if t < finish p i then bucket p i t else i

private theorem assigned (p : Table) (cap : i ≤ j) (before : u < finish p (i+1)) :
    bucket p (j+1) u ≤ i := by
  induction cap with
  | refl =>
    clear before
    induction i with
    | zero => simp [bucket]
    | succ i ih => rw [bucket];split <;> omega
  | @step k le ih => rw [bucket,if_pos (Nat.lt_of_lt_of_le before (grows p (Nat.succ_le_succ le)))];exact ih

private theorem exact_bucket (p : Table) (cap : i ≤ j) (after : finish p i ≤ u)
    (before : u < finish p (i+1)) : bucket p (j+1) u = i := by
  induction cap with
  | refl => rw [bucket,if_neg (by omega)]
  | @step k le ih => rw [bucket,if_pos (Nat.lt_of_lt_of_le before (grows p (Nat.succ_le_succ le)))];exact ih

private def spent (p : Table) (root : State) (m : Nat) : Nat → Int
  | 0 => 0
  | t+1 => spent p root m t + fee m (base root t) (bucket p 64 t)

private theorem spent_mono (p : Table) (root : State) (m : Nat) (le : u ≤ t) :
    spent p root m u ≤ spent p root m t := by
  induction le with
  | refl => exact Int.le_refl _
  | step _ ih => rw [spent];unfold fee;omega

private theorem same_fee (p : Table) (root : State) (m : Nat) (cap : i ≤ 63)
    (after : finish p i ≤ t) (before : t+n ≤ finish p (i+1))
    (same : ∀ u, t ≤ u → u < t+n → base root u = g) :
    spent p root m (t+n) = spent p root m t+(n:Int)*fee m g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,spent,same (t+n) (by omega) (by omega),exact_bucket p cap (by omega) (by omega),
      ih (by omega) (fun u a b => same u a (by omega)),Int.ofNat_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

private theorem total (p : Table) (root : State) (m : Nat) (cap : i ≤ 64) :
    spent p root m (finish p i) = bill p root m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let duration := finish p (i+1)-finish p i
    let opening := min duration (stable root-finish p i)
    have le : finish p i ≤ finish p (i+1) := grows p (Nat.le_succ i)
    have early := same_fee p root m (i:=i) (t:=finish p i) (n:=opening) (g:=root.gravity)
      (by omega) (by omega) (by dsimp only [opening,duration];omega)
      (fun u _ b => if_pos (by dsimp only [opening,duration] at b;omega))
    have late := same_fee p root m (i:=i) (t:=finish p i+opening) (n:=duration-opening)
      (g:=root.gravity+increment) (by omega) (by omega) (by dsimp only [opening,duration];omega)
      (fun u a b => if_neg (by dsimp only [opening,duration] at a b;omega))
    rw [show finish p i+opening+(duration-opening) = finish p (i+1) by
      dsimp only [opening,duration];omega,early,ih (by omega)] at late
    exact late

private theorem charge (pos : 0 ≤ root.gravity.units) (small : root.gravity < 20)
    (cap : i ≤ 63) (earlier : u ≤ t) (fits : u+n ≤ finish p (i+1))
    (frame : t < stable root → t+n ≤ stable root) :
    spent p root m u+(n:Int)*fee m (base root t) i ≤ spent p root m (u+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (by omega) (fun h => by have := frame h;omega)
    have index := assigned p cap (u:=u+n) (by omega)
    have next : fee m (base root t) i ≤ fee m (base root (u+n)) (bucket p 64 (u+n)) := by
      by_cases early : u+n ≤ t
      · exact fee_mono pos small index cap early
      have same : base root (u+n) = base root t := by
        unfold base;split <;> split <;> first | rfl | omega
      rw [same];exact fee_mono pos small index cap (Nat.le_refl _)
    rw [←Nat.add_assoc,spent,Int.ofNat_succ,Int.add_mul,Int.one_mul];omega

-- A frame cut never straddles the first rise. This includes launches
-- after subframe zero and waits ending exactly at the margin.
private theorem frame (aligned : root.now.val%5 = 0) (clock : here s = here root+t) (cut : legalCut s d)
    (early : t < stable root) :
    t+(d.val+1) ≤ stable root ∧
    (t+(d.val+1) = stable root → endTick s d % 50 = 0 ∧ endTick s d / 50 > 7200) := by
  have le := of_decide_eq_true ((Bool.and_eq_true ..).mp cut).1
  rw [interval aligned] at early ⊢
  simp only [here,endTick] at clock le early ⊢;omega

private theorem shortest_span (aligned : s.now.val%5 = 0) (cut : legalCut s d) :
    shortest ≤ duration s d := by
  have all : ∀ i j : Fin 10, i.val+(j.val+1) ≤ 10 →
      shortest ≤ frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50 := by decide
  have limit := of_decide_eq_true ((Bool.and_eq_true ..).mp cut).1
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have stop : endTick s d - s.now.val + s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [endTick,i];omega
  rw [duration];dsimp only;rw [stamp] at stop;rw [stamp,stop]
  exact all i d (by dsimp only [i,endTick] at *;omega)

theorem least (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (pos : 0 ≤ s.gravity.units) :
    minimum s.gravity s.body.turns.val ≤ distance w s d := by
  have span : shortest.units ≤ (duration s d).units := shortest_span aligned cut
  have grav : (s.gravity*shortest).units ≤ (s.gravity*duration s d).units :=
    ordered (Int.mul_le_mul_of_nonneg_left span pos) (by decide)
  have half : (frac 1 2*shortest).units ≤ (frac 1 2*duration s d).units :=
    ordered (Int.mul_le_mul_of_nonneg_left span (by decide)) (by decide)
  let i := s.body.turns.val-30
  have nonneg : 0 ≤ (int i).units := by
    rw [integral _ (by dsimp only [i];omega) (by dsimp only [i];omega)]
    exact Int.mul_nonneg (by omega) (by decide)
  have boost : (frac 1 2*shortest*int i).units ≤ (frac 1 2*duration s d*int i).units :=
    ordered (Int.mul_le_mul_of_nonneg_right half nonneg) (by decide)
  simp only [distance,fallDistance,natural,Bool.false_eq_true,if_false]
  exact ordered (Int.add_le_add grav boost) (by decide)

private def Precise (s : State) (n : Nat) (x : Scalar) :=
  (20*x.units-(n:Int)*rate s).natAbs*100000000000 ≤ 3*scale

-- The absolute error is for the entire wait, even for an uncut
-- ten-beat segment. The 1e-9 padding of both span divisions suffices.
private theorem close (exact : Precise s n x) (size : n ≤ 10)
    (pos : 0 ≤ g.units) (up : g.units ≤ min s.gravity.units (400*(scale:Int))) :
    100000000000*((n:Int)*(minimum g s.body.turns.val).units-x.units) ≤ 4*(scale:Int) := by
  let i := s.body.turns.val
  have p := probe_error (i:=i) (by dsimp only [i];omega) ⟨pos,by omega⟩
  have err : 100000000000*(20*(minimum g i).units-rate s) ≤ 3*(scale:Int) := by
    dsimp only [rate,i] at p ⊢;omega
  have times := Int.mul_le_mul_of_nonneg_left err (Int.ofNat_nonneg n)
  rw [Int.mul_left_comm (n:Int) 100000000000,Int.mul_sub,Int.mul_left_comm (n:Int) 20] at times
  simp only [Precise,scale,i,Nat.reducePow] at times exact ⊢;omega

private def Due (n m : Nat) := (n:Int)*m*1000000

private theorem shortage {z : Int}
    (sample : 100000000000*((n:Int)*g.units-x.units) ≤ 4*(scale:Int))
    (lo : sharp x.units ≤ z) (short : z < Due n m) :
    g.units < (m:Int)*scale := by
  apply Int.lt_of_not_ge;intro fast
  have le := Int.mul_le_mul_of_nonneg_left fast (Int.ofNat_nonneg n)
  rw [←Int.mul_assoc] at le
  simp only [Due,sharp,scale,Nat.reducePow] at lo le short sample;omega

private theorem debit {z : Int} (length : 0 < n)
    (sample : 100000000000*((n:Int)*(minimum g i).units-x.units) ≤ 4*(scale:Int))
    (lo : sharp x.units ≤ z) :
    (Due n m-z)*unit ≤ (n:Int)*fee m g i := by
  have payment := Int.mul_le_mul_of_nonneg_left (Int.le_max_right 0
    (((m:Int)*scale-(minimum g i).units)*100000000000+50009*scale)) (Int.ofNat_nonneg n)
  change _ ≤ (n:Int)*fee m g i at payment
  rw [Int.mul_add,←Int.mul_assoc,Int.mul_sub,←Int.mul_assoc] at payment
  simp only [Due,sharp,scale,unit,Nat.reducePow] at lo sample payment ⊢;omega

def reserve (root : State) :=
  let h := OrbitEntry.lower root.body
  if root.body.total.val ≤ 30 then min h 100000 else h

-- Match the rounded subtractions in pays_rows. Empty buckets have
-- duration zero. Clamping is redundant on a nonempty opening bucket
-- because the scan stops at its first whole-rate charge.
private def price (m : Nat) (g : Scalar) (i : Nat) :=
  let x := (int m-minimum g i)*1000000+frac 5001 10000
  if 0 < x then x else 0

def remaining (p : Table) (root : State) (m : Nat) : Nat → Scalar
  | 0 => int (reserve root)
  | i+1 =>
    let duration := finish p (i+1)-finish p i
    let opening := min duration (stable root-finish p i)
    remaining p root m i - int opening*price m root.gravity i -
      int (duration-opening:Nat)*price m (root.gravity+increment) i

-- A nonzero debit has at least .000005 microcell per beat left
-- for the final multiplication and subtraction of the reserve.
private theorem price_floor (rows : m ≤ 4) (count : i ≤ 63)
    (bound : 0 ≤ g.units ∧ g.units ≤ 21*(scale:Int)) (paid : 0 < fee m g i) :
    2*fee m g i+scale ≤ 200000*(price m g i).units := by
  let v := minimum g i
  have error := probe_error count (g:=g) ⟨bound.1,by simp only [scale,Nat.reducePow] at bound ⊢;omega⟩
  have range : -(scale:Int) ≤ v.units ∧ v.units ≤ 4*(scale:Int) := by
    dsimp only [v];simp only [scale,Nat.reducePow] at error bound ⊢;omega
  let diff := (int m).units-v.units
  let a := diff/(↑(2^1032:Nat):Int)
  have tight := round_lattice 1032 (by decide) diff 1 a (a+1) (by decide)
    (by dsimp only [diff];rw [integral _ (by omega) (by omega)]
        simp only [scale,Nat.reducePow] at range ⊢;omega)
    (by simp only [a,Nat.reducePow];omega) (by simp only [a,Nat.reducePow];omega)
  let d := int m-v
  change a*↑(2^1032:Nat) ≤ d.units ∧ d.units ≤ (a+1)*↑(2^1032:Nat) at tight
  dsimp only [a,diff] at tight
  rw [integral _ (by omega) (by omega)] at tight
  let y := d*1000000
  have prod := precision (d.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at range tight ⊢;omega)
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [million] at prod
  have pad : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      (frac 5001 10000).units ≤ (scale:Int) := by decide
  have sum := precision (y.units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [scale,quantum,Nat.reducePow] at prod pad range tight ⊢;omega)
  change _ ≤ (y+frac 5001 10000).units*1 ∧ (y+frac 5001 10000).units*1 ≤ _ at sum
  have lower : (y+frac 5001 10000).units ≤ (price m g i).units := by
    unfold price;dsimp only;split
    · exact Int.le_refl _
    · exact Int.not_lt.mp ‹_›
  simp only [v,fee,scale,quantum,Nat.reducePow] at tight sum pad prod paid ⊢;omega

private theorem exact_count (bound : n < 2^32) : (int n).units = (n:Int)*scale := by
  have eq := round_interval ((n:Int)*scale) 1 ((n:Int)*1048576) ((n:Int)*1048576) (by decide)
    (by simp only [scale,Nat.reducePow] at bound ⊢;omega)
    (by simp only [scale,quantum,Nat.reducePow];omega)
    (by simp only [scale,quantum,Nat.reducePow];omega)
  change (round ((n:Int)*scale) 1).units = _
  simp only [scale,quantum,Nat.reducePow] at eq ⊢;omega

private theorem positive {r y : Scalar} (nonneg : 0 ≤ y.units) (live : 0 < (r-y).units) :
    0 ≤ y.units ∧ y.units < r.units := by
  refine ⟨nonneg,Int.lt_of_not_ge fun less => ?_⟩
  exact Int.not_le.mpr live (Int.le_trans (ordered (show r.units-y.units ≤ 0 by omega) (by decide))
    (by decide : (round 0 1).units ≤ 0))

private theorem cost_nonneg (bound : n < 2^32) : 0 ≤ (int n*price m g i).units := by
  apply mul_nonneg
  · rw [exact_count bound];exact Int.mul_nonneg (by omega) (by decide)
  · unfold price;dsimp only;split
    · exact Int.le_trans (by decide : 0 ≤ (0:Scalar).units) (Int.le_of_lt ‹_›)
    · decide

private theorem subtract {r : Scalar} (rows : m ≤ 4) (count : i ≤ 63) (len : n < 2^32)
    (bound : 0 ≤ g.units ∧ g.units ≤ 21*(scale:Int))
    (start : r.units ≤ 1000000*(scale:Int)) (live : 0 < (r-int n*price m g i).units) :
    (n:Int)*fee m g i ≤ 100000*(r.units-(r-int n*price m g i).units) := by
  let x := price m g i
  let y := int n*x
  have limits : 0 ≤ y.units ∧ y.units < r.units := positive (cost_nonneg len) live
  have down : (r-y).units ≤ r.units := by
    have h := zero_translation r (by simp only [scale,Nat.reducePow] at start ⊢;omega)
    have le : r.units-y.units ≤ r.units+(int 0).units := by
      rw [show (int 0).units = 0 by decide];omega
    have step : (r-y).units ≤ (r+int 0).units := ordered le (by decide)
    rwa [h] at step
  by_cases zero : n = 0 ∨ fee m g i ≤ 0
  · have left : (n:Int)*fee m g i ≤ 0 := by
      rcases zero with rfl|free
      · simp
      · exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg _) free
    exact Int.le_trans left (Int.mul_nonneg (by decide) (show 0 ≤ r.units-(r-y).units by omega))
  have cap : ((int n).units*x.units).natAbs < 2^1106*scale := by
    have pos : 0 ≤ (int n).units*x.units := by
      rw [exact_count len]
      apply Int.mul_nonneg (Int.mul_nonneg (by omega) (by decide))
      dsimp only [x,price];split
      · exact Int.le_trans (by decide : 0 ≤ (0:Scalar).units) (Int.le_of_lt ‹_›)
      · decide
    apply Nat.lt_of_not_ge;intro large
    have high := Int.ofNat_le.mpr large
    rw [Int.natAbs_of_nonneg pos] at high
    have huge : 1000000*(scale:Int) ≤ y.units :=
      Int.le_trans (by decide : 1000000*(scale:Int) ≤ (round (↑(2^1106*scale:Nat)) scale).units)
        (ordered high (by decide))
    omega
  have prod := precision _ _ (by decide) cap
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [exact_count len,Int.mul_right_comm] at prod
  have diff := precision (r.units-y.units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at start ⊢;omega)
  change _ ≤ (r-y).units*1 ∧ (r-y).units*1 ≤ _ at diff
  have paid : 0 < fee m g i := by omega
  have step := Int.mul_le_mul_of_nonneg_left (price_floor rows count bound paid) (Int.ofNat_nonneg n)
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 2,Int.mul_left_comm (n:Int) 200000] at step
  change (n:Int)*fee m g i ≤ 100000*(r.units-(r-y).units)
  dsimp only [x] at prod
  simp only [scale,quantum,Nat.reducePow] at prod diff step ⊢;omega

-- A positive result of the binary loop certifies the integer account.
-- Each earlier subtraction must also have been positive, so even an
-- oversized attempted duration cannot hide a negative intermediate.
theorem budget (size : p.limit < 2^32) (rows : m ≤ 4)
    (gravity : 0 ≤ root.gravity ∧ root.gravity < 20)
    (accepted : 0 < (remaining p root m 64).units) : bill p root m 64 < reserve root*unit := by
  have pos : 0 ≤ root.gravity.units := Int.le_trans (by decide : 0 ≤ (0:Scalar).units) gravity.1
  have low : 0 ≤ root.gravity.units ∧ root.gravity.units ≤ 21*(scale:Int) :=
    ⟨pos,Int.le_trans (Int.le_of_lt gravity.2) (by decide)⟩
  have high : 0 ≤ (root.gravity+increment).units ∧ (root.gravity+increment).units ≤ 21*(scale:Int) := by
    have up := BoundaryFlight.Stride.rising (s:=root) (q:={root with gravity:=root.gravity+increment})
      (.inr rfl) pos
    have le : (root.gravity+increment).units ≤ (20+increment).units :=
      ordered (Int.add_le_add_right (Int.le_of_lt gravity.2) _) (by decide)
    dsimp only at up;exact ⟨by omega,Int.le_trans le (by decide)⟩
  have guard (j : Nat) (count : j ≤ 64) (live : 0 < (remaining p root m j).units) :
      (remaining p root m j).units ≤ 1000000*(scale:Int) ∧
      100000*(remaining p root m j).units + bill p root m j ≤ reserve root*unit := by
    induction j with
    | zero =>
      have range : 1 ≤ reserve root ∧ reserve root ≤ 999999 := by
        dsimp only [reserve,OrbitEntry.lower,trial];split <;> omega
      rw [remaining,bill,integral _ (by omega) (by omega)]
      simp only [unit,scale,Nat.reducePow];omega
    | succ i ih =>
      let n := finish p (i+1)-finish p i
      let a := min n (stable root-finish p i)
      let r := remaining p root m i
      let mid := r-int a*price m root.gravity i
      have len : n < 2^32 := by have := bounded p (i+1);dsimp only [n];omega
      have first : a < 2^32 := by dsimp only [a];omega
      have last : n-a < 2^32 := by omega
      change 0 < (mid-int (n-a:Nat)*price m (root.gravity+increment) i).units at live
      have midPos : 0 < mid.units := by have := positive (cost_nonneg last) live;omega
      have old : 0 < r.units := by have := positive (cost_nonneg first) midPos;omega
      obtain ⟨bound,prev⟩ := ih (by omega) old
      have early := subtract (i:=i) rows (by omega) first low bound midPos
      have free : 0 ≤ fee m root.gravity i := Int.le_max_left ..
      have short := Int.mul_nonneg (Int.ofNat_nonneg a) free
      have middle : mid.units ≤ 1000000*(scale:Int) := by dsimp only [mid,r];omega
      have late := subtract (i:=i) rows (by omega) last high middle live
      have extra := Int.mul_nonneg (Int.ofNat_nonneg (n-a))
        (show 0 ≤ fee m (root.gravity+increment) i from Int.le_max_left ..)
      rw [remaining,bill]
      dsimp only [mid,r,a,n] at early late short extra middle ⊢;omega
  have := guard 64 (by decide) accepted
  omega

-- floor((span + PAD) / speed) as computed by the geometry scan.
-- The padded integer is still more than 4e-11 above the span after
-- binary rounding. Rounding the quotient cannot skip an integer.
def durationCap (span : Int) (v : Scalar) :=
  ((int span+frac 1 1000000000)/v).floor.toNat

private theorem duration_bound {span : Int} (width : 0 ≤ span ∧ span ≤ 255)
    (one : (scale:Int) ≤ x.units)
    (fits : 100000000000*((n:Int)*x.units-span*scale) ≤ 4*(scale:Int)) :
    n ≤ durationCap span x := by
  let y := int span+frac 1 1000000000
  have padded : 100000000000*(y.units-span*scale) ≥ 4*(scale:Int) := by
    have pad : (scale:Int) ≤ 1000000001*(frac 1 1000000000).units ∧
        (frac 1 1000000000).units ≤ (scale:Int) := by decide
    have step := round_lattice 1038 (by decide) ((int span).units+(frac 1 1000000000).units)
      1 (span*68719476736+32) ((span+1)*68719476736) (by decide)
    rw [integral _ (by omega) (by omega)] at step
    change 100000000000*((round ((int span).units+(frac 1 1000000000).units) 1).units-span*scale) ≥ _
    rw [integral _ (by omega) (by omega)]
    simp only [scale,Nat.reducePow] at step pad ⊢;omega
  have positive : 0 < x.units := Int.lt_of_lt_of_le (by decide) one
  have le := Int.mul_le_mul_of_nonneg_left one (Int.ofNat_nonneg n)
  have low : (n:Int)*x.units ≤ y.units := by omega
  have q := round_lower (y.units*scale) x.units.natAbs (n*1048576) (by omega)
    (by simp only [scale,Nat.reducePow] at le fits ⊢;omega)
    (by rw [Int.natAbs_of_nonneg (Int.le_of_lt positive),Int.ofNat_mul,Int.mul_assoc (n:Int),
          show (((1048576:Nat):Int)*quantum) = (scale:Int) by decide,Int.mul_right_comm]
        exact Int.mul_le_mul_of_nonneg_right low (by decide))
  have enough : (n:Int) ≤ (round (y.units*scale) x.units.natAbs).units/(scale:Int) := by
    simp only [Int.ofNat_mul,quantum,scale,Nat.reducePow] at q ⊢;omega
  have cast := Int.toNat_of_nonneg (Int.le_trans (Int.ofNat_nonneg n) enough)
  change n ≤ ((round (y.units*scale) x.units.natAbs).units/(scale:Int)).toNat
  omega

-- Include the ray in the cumulative extrema at every higher charge.
-- Its eligibility for the scan is checked at the vertex's *minimum*
-- label, not at the actual departure charge or the rate after a rise.
structure Scan (w : World) (root : State) (p : Table) (m : Nat) where
  vertex : Target → Prop
  minimumCharge : Target → Nat
  source : vertex root.target ∧ minimumCharge root.target ≤ root.body.turns.val
  span : ∀ z i, vertex z → max (minimumCharge z) root.body.turns.val ≤ i → i ≤ 63 →
    let v := (minimum root.gravity (max (minimumCharge z) root.body.turns.val)).units
    v < (m:Int)*scale → v ≤ (Timed.clearance w 41 z.pose:Int)*scale →
    signed z.pose.y ≤ p.top i ∧ p.bottom i ≤ signed z.pose.y-Timed.clearance w 41 z.pose
  count : ∀ i, root.body.turns.val ≤ i → i ≤ 63 → p.bottom i ≤ p.top i →
    (minimum root.gravity i).units < (m:Int)*scale →
    p.limit ≤ p.capacity i ∨ i < 63 ∧ p.top i-p.bottom i ≤ 255 ∧
      durationCap (p.top i-p.bottom i) (minimum root.gravity i) ≤ p.capacity i

variable {scan : Scan w root p m}

-- The active charge has used a beats in all, possibly intermixed
-- with blocked waits and instant shifts. Previous unblocked waits
-- have paid m rows each. Only the last one needs a distance bound.
private theorem capacity (listed : scan.vertex s.target)
    (label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val)
    (pos : 0 ≤ root.gravity.units) (one : 1 ≤ minimum root.gravity s.body.turns.val)
    (slow : (minimum root.gravity s.body.turns.val).units < (m:Int)*scale)
    (least : minimum root.gravity s.body.turns.val ≤ x)
    (fits : x.units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (sample : 100000000000*((n:Int)*(minimum root.gravity s.body.turns.val).units-x.units) ≤ 4*(scale:Int))
    (height : s.body.turns.val < 63 → 0 < a →
      signed s.body.pose.y+(a:Int)*m ≤ p.top s.body.turns.val)
    (limit : a+n ≤ p.limit) :
    a+n ≤ p.capacity s.body.turns.val ∧
      (s.body.turns.val < 63 → signed s.body.pose.y+(a:Int)*m ≤ p.top s.body.turns.val) := by
  have early := probe_mono pos (Int.le_refl _) label (by omega)
  obtain ⟨high,low⟩ := scan.span s.target s.body.turns.val listed label (by omega)
    (Int.lt_of_le_of_lt early slow) (Int.le_trans early (Int.le_trans least fits))
  change signed s.body.pose.y ≤ _ at high
  change _ ≤ signed s.body.pose.y-Timed.clearance w 41 s.body.pose at low
  have bound (cool : s.body.turns.val < 63) :
      signed s.body.pose.y+(a:Int)*m ≤ p.top s.body.turns.val := by
    by_cases used : 0 < a
    · exact height cool used
    · rw [show a = 0 by omega,Int.ofNat_zero,Int.zero_mul,Int.add_zero];exact high
  refine ⟨?_,bound⟩
  rcases scan.count s.body.turns.val (by omega) (by omega) (by omega) slow with all|⟨cool,width,count⟩
  · omega
  have before := bound cool
  have paid := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt slow) (Int.ofNat_nonneg a)
  rw [←Int.mul_assoc] at paid
  refine Nat.le_trans (duration_bound ⟨by omega,width⟩ (by rw [←unit_one];exact one) ?_) count
  rw [Int.ofNat_add,Int.add_mul]
  simp only [scale,Nat.reducePow] at paid fits sample ⊢;omega

-- A successful turn is the only operation able to lift the piece.
-- It increments the local charge even when lifetime turns are spent.
theorem change (sdf : w.handling.sdf = 41) (v : Reach.Valid w s.body)
    (move : Move w s q n kick) :
    (q.body.pose.rot = s.body.pose.rot ∧ q.body.total = s.body.total ∧
      signed q.body.pose.y ≤ signed s.body.pose.y) ∨
    (q.body.turns.val = min 63 (s.body.turns.val+1) ∧
      ∃ r p i, r ≠ 0 ∧ turn w.board s.body.pose r s.body.lowerKick = some (p,i) ∧
        q.body = s.body.turn w p i) := by
  cases move with
  | flags _ eq _ _ => left;rw [eq];exact ⟨rfl,rfl,Int.le_refl _⟩
  | twist r p i key ok =>
    right;refine ⟨?_,r,p,i,key,ok,rfl⟩
    simp only [Body.turn,Body.resetDelay,cap];split <;> rfl
  | side dx _ =>
    left;unfold shift;dsimp only;split
    · exact ⟨rfl,rfl,Int.le_refl _⟩
    rename_i clear
    let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    have valid : Reach.Valid w b := by
      refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
        simp only [Reach.Band,b,Body.moved,row_side] <;> first | exact v.band | exact v.fresh
    have same : b.pose.y = s.body.pose.y := by simp [b,Pose.move,Pose.make,restore_coord]
    let c := if w.instant s then slam w 41 b else b
    have run : BoundaryFlight.Stride.Course b c := by
      dsimp only [c];split
      · exact (slam_course valid 41).2
      · exact .refl _
    have down := run.down.1
    rw [same] at down
    change c.resetDelay.pose.rot = _ ∧ c.resetDelay.total = _ ∧ signed c.resetDelay.pose.y ≤ _
    unfold Body.resetDelay;split <;> exact ⟨run.rot,run.total,down⟩
  | fall _ on' cut aligned live sample =>
    have course := (live_wait v sdf on' cut live aligned (fun a b => (sample a b).1)).1
    exact Or.inl ⟨course.rot,course.total,course.down.1⟩

theorem no_lift (sdf : w.handling.sdf = 41) (v : Reach.Valid w s.body)
    (move : Move w s q n kick) (fixed : s.body.turns = q.body.turns)
    (unsaturated : s.body.turns.val < 63) :
    signed q.body.pose.y ≤ signed s.body.pose.y := by
  rcases change sdf v move with pair|⟨turn,_⟩
  · exact pair.2.2
  · rw [←fixed] at turn;omega

-- Use the order of the three operations in capped_entry, including
-- the multiplication by 100000 before adding the full-charge boost.
def sample (peak : Scalar) (n : Nat) :=
  ((peak*100000+1650000)*int n+frac 5001 10000).floor

-- Each ceil-divided sample is bounded by m whole rows plus gain.
def Upper (peak : Scalar) (limit m gain : Nat) :=
  ∀ n : Nat, 1 ≤ n → n ≤ 10 → n ≤ limit → sample peak n ≤ (n:Int)*((m:Int)*1000000+gain)

private theorem sample_bound (pos : 0 ≤ g.units) (small : g < 20) (len : 1 ≤ n ∧ n ≤ 10) :
    (n:Int)*(2*g.units+33*scale)*5000000000+50006*scale < (sample g n+1)*unit := by
  have hi : g.units ≤ 20*(scale:Int) := Int.le_trans (Int.le_of_lt small) (by decide)
  let top := g*100000+1650000
  let v := 2*g.units+33*scale
  have near : (top.units-v*50000).natAbs ≤ 2*quantum := by
    have a : (100000:Scalar).units = 100000*(scale:Int) := by decide
    have b : (1650000:Scalar).units = 1650000*(scale:Int) := by decide
    have prod := precision (g.units*(100000:Scalar).units) scale (by decide)
      (by simp only [a,scale,Nat.reducePow] at hi ⊢;omega)
    change _ ≤ (g*100000).units*scale ∧ (g*100000).units*scale ≤ _ at prod
    have sum := precision ((g*100000).units+(1650000:Scalar).units) 1 (by decide)
      (by simp only [a,b,quantum,scale,Nat.reducePow] at prod hi ⊢;omega)
    change _ ≤ top.units*1 ∧ top.units*1 ≤ _ at sum
    simp only [v,a,b,quantum,scale,Nat.reducePow] at prod sum ⊢;omega
  have step : ((n:Int)*(top.units-v*50000)).natAbs ≤ 20*quantum := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat];have := Nat.mul_le_mul len.2 near;omega
  rw [Int.mul_sub,←Int.mul_assoc] at step
  have low : 0 ≤ top.units := by simp only [v,scale,quantum,Nat.reducePow] at near;omega
  have max := Int.mul_le_mul_of_nonneg_right (show (n:Int) ≤ 10 by omega) low
  have min := Int.mul_nonneg (Int.ofNat_nonneg n) low
  let y := top*int n
  have prod := precision (top.units*(int n).units) scale (by decide)
    (by rw [integral _ (by omega) (by omega),←Int.mul_assoc,Int.mul_comm top.units]
        simp only [v,scale,quantum,Nat.reducePow] at max min near hi ⊢;omega)
  change _ ≤ y.units*scale ∧ y.units*scale ≤ _ at prod
  rw [integral _ (by omega) (by omega),←Int.mul_assoc top.units,Int.mul_comm top.units] at prod
  have pad : 500099*(scale:Int) ≤ 1000000*(frac 5001 10000).units ∧
      (frac 5001 10000).units ≤ (scale:Int) := by decide
  have sum := precision (y.units+(frac 5001 10000).units) 1 (by decide)
    (by simp only [v,scale,quantum,Nat.reducePow] at prod max min near hi pad ⊢;omega)
  change _ ≤ (y+frac 5001 10000).units*1 ∧ (y+frac 5001 10000).units*1 ≤ _ at sum
  change (n:Int)*v*5000000000+50006*scale < ((y+frac 5001 10000).units/(scale:Int)+1)*unit
  simp only [unit,scale,quantum,Nat.reducePow] at step prod sum pad ⊢;omega

variable {gain : Nat} {peak : Scalar}

private theorem upper_step (table : Upper peak p.limit m gain) (speed : s.gravity ≤ peak)
    (pos : 0 ≤ s.gravity.units) (small : peak < 20)
    (precise : Precise s n x) (len : 1 ≤ n ∧ n ≤ 10) (limit : n ≤ p.limit) :
    -sharp (-x.units) ≤ Due n m+(n:Int)*gain := by
  have cap : rate s ≤ 2*peak.units+33*scale := by
    change s.gravity.units ≤ peak.units at speed
    unfold rate;simp only [scale,Nat.reducePow];omega
  have high := Int.mul_le_mul_of_nonneg_left cap (Int.ofNat_nonneg n)
  have boundary := table n len.1 len.2 limit
  rw [Int.mul_add (n:Int) ((m:Int)*1000000),←Int.mul_assoc (n:Int) (m:Int)] at boundary
  have envelope := sample_bound (Int.le_trans pos speed) small len
  simp only [Due,unit,Precise,sharp,scale,Nat.reducePow] at envelope high precise ⊢;omega

-- At the first shortfall the launch rate must be below m. At every
-- earlier rate there is no upward wrap: the rounded displacement is
-- at most n*m rows, regardless of the absolute row or nudge.
private def Cool (m : Nat) (s : State) := rate s < 20*(m:Int)*scale

private theorem direction {z : Int} (precise : Precise s n x)
    (lo : sharp x.units ≤ z) (hi : z ≤ -sharp (-x.units)) :
    (z < Due n m → Cool m s) ∧ (Cool m s → z ≤ Due n m) := by
  constructor
  · intro short
    apply Int.lt_of_not_ge;intro hot
    have h := Int.mul_le_mul_of_nonneg_left hot (Int.ofNat_nonneg n)
    rw [←Int.mul_assoc,Int.mul_left_comm (n:Int) 20] at h
    simp only [Due,Precise,sharp,scale,Nat.reducePow] at precise short h lo;omega
  · intro cool
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt cool) (Int.ofNat_nonneg n)
    rw [←Int.mul_assoc (n:Int),Int.mul_left_comm (n:Int) 20] at h
    simp only [Due,Precise,sharp,scale,Nat.reducePow] at precise h hi ⊢;omega

private def Account (p : Table) (root : State) (m : Nat) (s : State) (t : Nat) :=
  ∃ u a : Nat, a ≤ u ∧ u ≤ t ∧ u ≤ finish p s.body.turns.val+a ∧
    u ≤ finish p (s.body.turns.val+1) ∧
    (s.body.turns.val < 63 → 0 < a → signed s.body.pose.y+(a:Int)*m ≤ p.top s.body.turns.val) ∧
    reserve root*unit ≤ cell s.body*unit + spent p root m u

private theorem fresh (enough : reserve root ≤ cell s.body) : Account p root m s t := by
  exact ⟨0,0,by omega,by omega,by omega,by omega,fun _ e => by omega,
    by rw [spent,Int.add_zero];exact Int.mul_le_mul_of_nonneg_right enough (by decide)⟩

-- Once the counter changes, close the old bucket. At 63 the geometric
-- invariant is no longer needed, so arbitrary further kicks are safe.
private theorem carry (turns : i ≤ q.body.turns.val) (used : a ≤ u) (time : u ≤ t)
    (prior : u ≤ finish p i+a) (fits : u ≤ finish p (i+1))
    (height : i = q.body.turns.val → i < 63 → 0 < a →
      signed q.body.pose.y+(a:Int)*m ≤ p.top i)
    (balance : reserve root*unit ≤ cell q.body*unit + spent p root m u) :
    Account p root m q t := by
  by_cases same : i = q.body.turns.val
  · subst i;exact ⟨u,a,used,time,prior,fits,height rfl,balance⟩
  have line := Nat.le_trans fits (grows p (j:=q.body.turns.val) (by omega))
  exact ⟨u,0,by omega,time,by omega,Nat.le_trans line (grows p (by omega)),fun _ e => by omega,balance⟩

private theorem flat (old : Account p root m s t) (turns : s.body.turns.val ≤ q.body.turns.val)
    (down : s.body.turns.val = q.body.turns.val → s.body.turns.val < 63 →
      signed q.body.pose.y ≤ signed s.body.pose.y)
    (same : cell q.body = cell s.body) : Account p root m q (t+n) := by
  obtain ⟨u,a,used,time,prior,fits,height,balance⟩ := old
  refine carry turns used (by omega) prior fits ?_ (by rwa [same])
  intro fixed young active
  have := height young active
  have := down fixed young;omega

structure Start (w : World) (root : State) (p : Table) (m : Nat) : Prop where
  ready : Carry.Ready w root
  regular : Regular root.body
  held : root.held
  live : root.done = false
  aligned : root.now.val%5 = 0
  whole : 1 ≤ minimum root.gravity root.body.turns.val
  size : p.limit < 2^32
  rows : m ≤ 4
  accepted : 0 < (remaining p root m 64).units

-- Price a possibly failing last flight *before* adding its row drop
-- to the height invariant. The last ray, not an assumed successful
-- debit, bounds the number of beats that can be attempted.
private theorem collect {z : Int} (start : Start w root p m)
    (listed : scan.vertex s.target)
    (label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val)
    (old : Account p root m s t) (exact : Precise s n x)
    (least : minimum root.gravity s.body.turns.val ≤ x)
    (fits : x.units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (len : 1 ≤ n ∧ n ≤ 10) (limit : t+n ≤ p.limit)
    (initial : root.gravity.units ≤ min s.gravity.units (400*(scale:Int)))
    (current : 0 ≤ (base root t).units ∧ (base root t).units ≤ min s.gravity.units (400*(scale:Int)))
    (frame : t < stable root → t+n ≤ stable root)
    (lo : sharp x.units ≤ z) (short : z < Due n m)
    (rem : 0 ≤ cell s.body+z-rows s.body q.body*1000000 ∧
      cell s.body+z-rows s.body q.body*1000000 < 1000000 ∧
      cell q.body = max 1 (cell s.body+z-rows s.body q.body*1000000))
    (turns : s.body.turns.val ≤ q.body.turns.val) :
    (n:Int)*m ≤ rows s.body q.body ∧ Account p root m q (t+n) := by
  obtain ⟨u,a,used,time,prior,_,height,balance⟩ := old
  have pos : 0 ≤ root.gravity.units := Int.le_trans (by decide : 0 ≤ (0:Scalar).units) start.ready.gravity.1
  have sample := close exact len.2 pos initial
  have one : 1 ≤ minimum root.gravity s.body.turns.val :=
    Int.le_trans start.whole (probe_mono (j:=s.body.turns.val) pos (Int.le_refl _) (by omega) (by omega))
  obtain ⟨count,line⟩ := capacity (scan:=scan) (s:=s) listed label pos one (shortage sample lo short)
    least fits sample height (by omega)
  have available : u+n ≤ finish p (s.body.turns.val+1) := by rw [finish];omega
  have step := charge (m:=m) (i:=s.body.turns.val) pos start.ready.gravity.2 (by omega) time available frame
  have cost := debit (m:=m) len.1 (close exact len.2 current.1 current.2) lo
  have totalCost := spent_mono p root m (Nat.le_trans available (grows p (j:=64) (by omega)))
  rw [total p root m (by decide)] at totalCost
  have budget := budget start.size start.rows start.ready.gravity start.accepted
  have paid : (n:Int)*m ≤ rows s.body q.body := by
    simp only [Due,unit,scale,Nat.reducePow] at cost budget balance;omega
  refine ⟨paid,carry (a:=a+n) turns (by omega) (by omega) (by omega) available ?_ ?_⟩
  · intro _ young _
    have := line young
    rw [Int.ofNat_add,Int.add_mul];unfold rows at paid;omega
  · have := cell_range s.body
    simp only [Due,unit,scale,Nat.reducePow] at cost short balance ⊢;omega

-- The upper allowance starts with either raw endpoint or a kick.
-- A fresh kick can clear debt but never starts below the reserve.
def initial (root : State) := max (upper root.body) 100000

def allowance (root : State) (gain t : Nat) :=
  min 999999 (initial root+(t:Int)*gain)

private theorem raw (start : Start w root p m)
    (h : Raw root.body.y root.body.pose.row b.y b.pose.row) :
    reserve root ≤ cell b ∧ cell b ≤ initial root := by
  have endpoint : cell b = trial root.body (frac 4999 10000) ∨ cell b = trial root.body (frac 5001 10000) :=
    bracket start.regular start.ready.valid.free _ _ h
  let y := (root.body.y-int (root.body.pose.row-1))*1000000
  have ord : (y+frac 4999 10000).units ≤ (y+frac 5001 10000).units :=
    ordered (Int.add_le_add_left (by decide) y.units) (by decide)
  have le : trial root.body (frac 4999 10000) ≤ trial root.body (frac 5001 10000) := by
    change max 1 ((y+frac 4999 10000).units/(scale:Int)) ≤ max 1 ((y+frac 5001 10000).units/(scale:Int))
    simp only [scale,Nat.reducePow];omega
  have span := cell_range b
  dsimp only [reserve,initial,OrbitEntry.lower,upper];split <;> omega

-- Optional phase tightening in capped_entry. Before the first turn,
-- every candidate is grounded and every successful turn is a kick.
def OnlyKicks (scan : Scan w root p m) :=
  root.body.total.val ≤ 30 ∧
  ∀ z, scan.vertex z → scan.minimumCharge z ≤ root.body.turns.val →
    Timed.clearance w 41 z.pose = 0 ∧
    ∀ r b i, r ≠ 0 → turn w.board z.pose r false = some (b,i) → 1 < i

private def Tight (scan : Scan w root p m) (gain : Nat) (s : State) (t : Nat) :=
  OnlyKicks scan →
    (scan.minimumCharge s.target ≤ root.body.turns.val ∧ s.body.total = root.body.total) ∨
    (Grid s.body ∧ cell s.body ≤ 100000+(t:Int)*gain)

private structure Phase (scan : Scan w root p m) (gain : Nat) (s : State) (t : Nat) : Prop where
  grid : OrbitSchedule.RawOrGrid root s.body
  high : cell s.body ≤ initial root+(t:Int)*gain
  credit : Cool m s → Account p root m s t
  tight : Tight scan gain s t

private structure At (scan : Scan w root p m) (gain : Nat) (s : State) (t : Nat) : Prop where
  active : Active w s.body
  live : s.done = false
  held : s.held
  aligned : s.now.val%5 = 0
  clock : here s = here root+t
  vertex : scan.vertex s.target
  label : max (scan.minimumCharge s.target) root.body.turns.val ≤ s.body.turns.val
  lifetime : root.body.total.val ≤ s.body.total.val
  gravity : root.gravity.units ≤ min s.gravity.units (400*(scale:Int))
  rise : stable root ≤ t → (root.gravity+increment).units ≤ min s.gravity.units (400*(scale:Int))
  phase : Phase scan gain s t

private theorem At.kicked (src : At scan gain s t) (only : OnlyKicks scan) (one : 1 ≤ x)
    (fits : x.units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale) :
    cell s.body ≤ 100000+(t:Int)*gain := by
  rcases src.phase.tight only with ⟨cost,_⟩|paid
  · have empty : Timed.clearance w 41 s.body.pose = 0 := (only.2 _ src.vertex cost).1
    rw [empty,Int.ofNat_zero,Int.zero_mul] at fits
    exact False.elim (Int.not_lt.mpr fits (Int.lt_of_lt_of_le (by decide : 0 < (1:Scalar).units) one))
  · exact paid.2

private theorem Start.pos (start : Start w root p m) : 0 ≤ root.gravity.units :=
  Int.le_trans (by decide : 0 ≤ (0:Scalar).units) start.ready.gravity.1

private theorem At.current (src : At scan gain s t) (start : Start w root p m) :
    0 ≤ (base root t).units ∧ (base root t).units ≤ min s.gravity.units (400*(scale:Int)) := by
  unfold base;split
  · exact ⟨start.pos,src.gravity⟩
  · have pos := start.pos
    have h := BoundaryFlight.Stride.rising (s:=root) (q:={root with gravity:=root.gravity+increment})
      (.inr rfl) pos
    dsimp only at h;exact ⟨by omega,src.rise (by omega)⟩

private theorem At.sample (src : At scan gain s t) (start : Start w root p m)
    (legal : legalCut s d) : Aperture.Sample w s d := by
  intro natural small
  have up : root.gravity ≤ s.gravity := by
    have := src.gravity;change root.gravity.units ≤ s.gravity.units;omega
  have pos : 0 ≤ s.gravity.units := Int.le_trans start.pos up
  have label := src.label
  have one := Int.le_trans start.whole
    (probe_mono (j:=s.body.turns.val) start.pos up (by omega) (by omega))
  have bound := travel_error (w:=w) src.aligned legal natural
    ⟨pos,Int.le_trans (Int.le_of_lt small) (by decide)⟩
  refine ⟨Int.le_trans one (least src.aligned legal natural pos),?_⟩
  simp only [Accurate,Int.ofNat_succ] at bound ⊢;omega

private theorem At.fly (src : At scan gain s t) (start : Start w root p m)
    (table : Upper peak p.limit m gain) (speed : s.gravity ≤ peak) (cap : peak < 20)
    (legal : legalCut s d) (natural : s.soft = false) (small : s.gravity < 400)
    (fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (limit : t+(d.val+1) ≤ p.limit)
    (fly : OrbitEntry.Flight w s.body q.body (distance w s d))
    (turns : s.body.turns.val ≤ q.body.turns.val) (up : rate s ≤ rate q) :
    (d.val+1:Int)*m ≤ rows s.body q.body ∧ Phase scan gain q (t+(d.val+1)) := by
  let n := d.val+1
  have len : 1 ≤ n ∧ n ≤ 10 := by dsimp only [n];omega
  have initial := src.gravity
  have positive := start.pos
  have pos : 0 ≤ s.gravity.units := by omega
  have exact : Precise s n (distance w s d) := travel_error src.aligned legal natural
    ⟨pos,Int.le_trans (Int.le_of_lt small) (by decide)⟩
  have minStep : minimum root.gravity s.body.turns.val ≤ distance w s d := by
    have now := least (w:=w) src.aligned legal natural pos
    exact Int.le_trans (probe_mono positive (Int.le_trans initial (Int.min_le_left ..))
      (Nat.le_refl _) (by omega)) now
  obtain ⟨grid,_,z,lo,hi,rem⟩ := fly
  dsimp only at rem
  have dir := direction (m:=m) exact lo hi
  have span := cell_range s.body
  have paid : (n:Int)*m ≤ rows s.body q.body ∧ (Cool m q → Account p root m q (t+n)) := by
    by_cases short : z < Due n m
    · obtain ⟨enough,after⟩ := collect (scan:=scan) (s:=s) (q:=q) start src.vertex src.label
        (src.phase.credit (dir.1 short)) exact minStep fits len limit initial (src.current start)
        (fun h => (frame start.aligned src.clock legal h).1) lo short rem turns
      exact ⟨enough,fun _ => after⟩
    have down : (n:Int)*m ≤ rows s.body q.body := by unfold Due at short;omega
    refine ⟨down,fun cool => ?_⟩
    have before : Cool m s := Int.lt_of_le_of_lt up cool
    have cap := dir.2 before
    have nonneg := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg m)
    unfold Due at cap short
    exact flat (src.phase.credit before) turns (fun _ _ => by unfold rows at down;omega) (by omega)
  have high := upper_step (p:=p) table speed pos cap exact len (by dsimp only [n];omega)
  have step := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg gain)
  have grow (h : Int) (pre : cell s.body ≤ h+(t:Int)*gain) :
      cell q.body ≤ h+(↑(t+n:Nat):Int)*gain := by
    rw [Int.ofNat_add,Int.add_mul];unfold Due at high;omega
  refine ⟨paid.1,Or.inr grid,grow _ src.phase.high,paid.2,fun only => Or.inr ⟨grid,?_⟩⟩
  exact grow _ (src.kicked only (src.sample start legal natural small).1 fits)

-- A blocked wait and a tap that did not reset the fraction propagate
-- the existing credit. Off-grid translations recheck both endpoints;
-- they need not round to the same cell on different rows.
private theorem At.plain (src : At scan gain s t) (start : Start w root p m)
    (v : Reach.Valid w s.body) (move : Move w s q n kick)
    (turns : s.body.turns.val ≤ q.body.turns.val) (up : rate s ≤ rate q)
    (step : Aperture.Motion w 2000000 s q n kick)
    (straight : q.body.pose.rot = s.body.pose.rot → scan.minimumCharge q.target ≤ scan.minimumCharge s.target)
    (stalled : ∀ d : Fin 10, n = d.val+1 → s.soft = false → s.gravity < 400 → cell q.body = cell s.body) :
    Phase scan gain q (t+n) := by
  have acc := Int.mul_nonneg (Int.ofNat_nonneg (t+n)) (Int.ofNat_nonneg gain)
  have cost := Int.mul_nonneg (Int.ofNat_nonneg n) (Int.ofNat_nonneg gain)
  have tight : Tight scan gain q (t+n) := by
    intro only
    rcases src.phase.tight only with ⟨label,total⟩|⟨grid,high⟩
    · rcases change start.ready.sdf v move with ⟨rot,same,_⟩|⟨_,r,b,i,key,ok,body⟩
      · exact Or.inl ⟨Nat.le_trans (straight rot) label,same.trans total⟩
      have clean : s.body.lowerKick = false := TurnMask.Good.kick src.active.good
      have test := (only.2 _ src.vertex label).2 r b i key (by rwa [←clean])
      have reset := And.intro test (show s.body.total.val ≤ 30 by rw [total];exact only.1)
      obtain ⟨after,eq⟩ := turn_grid v ok (.inr reset)
      right;rw [body,eq,if_pos reset];exact ⟨after,by omega⟩
    right;rw [Int.ofNat_add,Int.add_mul] at acc ⊢
    cases step with
    | slide flat _ _ =>
      exact ⟨flat.2.elim (fun e => grid.copy e.1 e.2) id,by rw [flat.1];omega⟩
    | twist r _ _ ok body _ _ =>
      obtain ⟨after,eq⟩ := turn_grid v ok (.inl grid)
      rw [body,eq];exact ⟨after,by split <;> omega⟩
    | fall d time _ natural small _ _ _ _ after =>
      exact ⟨after,by rw [stalled d time natural small];omega⟩
  have freshPhase (grid : OrbitSchedule.RawOrGrid root q.body)
      (bounds : reserve root ≤ cell q.body ∧ cell q.body ≤ initial root) :
      Phase scan gain q (t+n) :=
    ⟨grid,by omega,fun _ => fresh bounds.1,tight⟩
  have kept (grid : OrbitSchedule.RawOrGrid root q.body) (same : cell q.body = cell s.body) :
      Phase scan gain q (t+n) := by
    have before := src.phase.high
    refine ⟨grid,by rw [Int.ofNat_add,Int.add_mul];omega,fun cool => ?_,tight⟩
    exact flat (src.phase.credit (Int.lt_of_le_of_lt up cool)) turns
      (fun eq => no_lift start.ready.sdf v move (Fin.ext eq)) same
  cases step with
  | slide slide _ _ =>
    refine kept ?_ slide.1
    rcases slide.2 with ⟨row,y⟩|grid
    · exact src.phase.grid.imp (fun raw => by rwa [row,y]) (fun g => g.copy row y)
    · exact Or.inr grid
  | twist r p i ok body _ _ =>
    by_cases reset : i > 1 ∧ s.body.total.val ≤ 30
    · obtain ⟨g,eq⟩ := turn_grid v ok (.inr reset)
      apply freshPhase (Or.inr (by rw [body];exact g))
      have prior := src.lifetime
      rw [body,eq,if_pos reset];dsimp only [reserve,initial];rw [if_pos (by omega)];omega
    rcases src.phase.grid with before|grid
    · have after : Raw root.body.y root.body.pose.row q.body.y q.body.pose.row := by
        rw [body];exact shifted v ok reset before
      exact freshPhase (Or.inl after) (raw start after)
    obtain ⟨g,eq⟩ := turn_grid v ok (.inl grid)
    exact kept (Or.inr (by rw [body];exact g)) (by rw [body,eq,if_neg reset])
  | fall d time _ natural small _ _ _ _ grid => exact kept (Or.inr grid) (stalled d time natural small)

-- Local checks on the actual input tape. The graph propagates the
-- same label down each ray or across a shift, and charges one for a
-- turn. The no-record check is on low, not the possibly kicked pose.
structure Edge (scan : Scan w root p m) (peak : Scalar) (s : State) (a : Action) : Prop where
  legal : ∀ d, a = .wait d → legalCut s d
  speed : s.gravity ≤ peak
  low : ((motion w).step s a).body.low = s.body.low
  vertex : scan.vertex ((motion w).step s a).target
  cost : let q := (motion w).step s a
         scan.minimumCharge q.target ≤ min 63 (scan.minimumCharge s.target+
           if q.body.pose.rot = s.body.pose.rot then 0 else 1)

def Trace (scan : Scan w root p m) (peak : Scalar) (s : State) : List Action → Prop
  | [] => True
  | a::l => Edge scan peak s a ∧ Trace scan peak ((motion w).step s a) l

-- Every unblocked natural wait on this tape pays the stated number
-- of rows. Long uncut waits pay for each beat but round only once.
def Paid (w : World) (m : Nat) (s : State) (a : Action) :=
  ∀ d, a = .wait d → s.soft = false →
    (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale →
    (d.val+1:Int)*m ≤ rows s.body ((motion w).step s a).body

def AllPaid (w : World) (m : Nat) (s : State) : List Action → Prop
  | [] => True
  | a::l => Paid w m s a ∧ AllPaid w m ((motion w).step s a) l

private theorem At.update (src : At scan gain s t) (start : Start w root p m)
    (move : Move w s q n kick) (step : Report w 2000000 s q n kick)
    (later : stable root ≤ t+n) :
    (root.gravity+increment).units ≤ min q.gravity.units (400*(scale:Int)) := by
  by_cases before : stable root ≤ t
  · exact Int.le_trans (src.rise before) step.base
  have early := Nat.lt_of_not_ge before
  cases move with
  | flags | side | twist => omega
  | fall d on' legal _ _ _ =>
    obtain ⟨le,change⟩ := frame start.aligned src.clock legal early
    obtain ⟨end',large⟩ := change (by omega)
    have update : (FirstLock.gravity w s d).gravity = s.gravity+increment := by
      simp [FirstLock.gravity,on',legal,end',large]
    have rank : root.gravity.units ≤ s.gravity.units := by have := src.gravity;omega
    have base : (root.gravity+increment).units ≤ (s.gravity+increment).units :=
      ordered (Int.add_le_add_right rank _) (by decide)
    have small : (root.gravity+increment).units ≤ (20+increment).units :=
      ordered (Int.add_le_add_right (Int.le_of_lt start.ready.gravity.2) _) (by decide)
    rw [update]
    exact Int.le_min.mpr ⟨base,Int.le_trans small (by decide)⟩

private theorem step (src : At scan gain s t) (start : Start w root p m)
    (table : Upper peak p.limit m gain) (small : peak < 20)
    (a : Action) (edge : Edge scan peak s a) (live : ((motion w).step s a).done = false)
    (limit : here ((motion w).step s a) ≤ here root+p.limit) :
    Paid w m s a ∧ ∃ t', At scan gain ((motion w).step s a) t' := by
  let q := (motion w).step s a
  let n := match a with | .wait d => d.val+1 | _ => 0
  have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
  obtain ⟨kick,move⟩ := classify a src.held src.live live (fun d eq =>
    ⟨edge.legal d eq,src.aligned,src.sample start (edge.legal d eq)⟩)
  change Move w s q n kick at move
  have g := src.gravity
  have pos : 0 ≤ s.gravity.units := by have := start.pos;omega
  have base : Base s 2000000 := by simp only [Base,scale,Nat.reducePow];omega
  have r := report start.ready.sdf v pos move base
  have keep : q.body.low = s.body.low := edge.low
  have turns := (r.change.resolve_right fun e => by have := e.1;rw [keep] at this;omega).2
  have up : rate s ≤ rate q := by
    have charge : (((s.body.turns.val-30:Nat):Int)*scale) ≤ ((q.body.turns.val-30:Nat):Int)*scale :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    have := r.base;unfold rate;omega
  have price : scan.minimumCharge q.target ≤ min 63 (scan.minimumCharge s.target+
      if q.body.pose.rot = s.body.pose.rot then 0 else 1) := edge.cost
  have straight (rot : q.body.pose.rot = s.body.pose.rot) :
      scan.minimumCharge q.target ≤ scan.minimumCharge s.target := by rw [if_pos rot] at price;omega
  have label : max (scan.minimumCharge q.target) root.body.turns.val ≤ q.body.turns.val := by
    have old := src.label
    split at price
    · omega
    · rename_i changed
      have turn := ((change start.ready.sdf v move).resolve_left (fun same => changed same.1)).1
      omega
  have time : q.now.val%5 = 0 ∧ here q = here root+(t+n) := by
    have same (eq : q.now = s.now) (zero : n = 0) : q.now.val%5 = 0 ∧ here q = here root+(t+n) := by
      simp only [here,eq,zero,Nat.add_zero];exact ⟨src.aligned,src.clock⟩
    cases a with
    | press k => exact same (press_clock ..) rfl
    | release k => exact same (by cases k <;> simp [q,motion,Motion.step,src.live]) rfl
    | wait d =>
      have stamp := src.clock
      simp only [q,n,motion,Motion.step,here,gravity_clock _ _ _ src.live (edge.legal d rfl),endTick]
      unfold here at stamp;omega
  have finishStep (paid : Paid w m s a) (phase : Phase scan gain q (t+n)) :
      Paid w m s a ∧ ∃ t', At scan gain q t' := by
    exact ⟨paid,t+n,(TurnTravel.path w s [a] src.active).1,live,(Reach.step v a).held src.held,
      time.1,time.2,edge.vertex,label,Nat.le_trans src.lifetime r.total,Int.le_trans g r.base,
      src.update start move r,phase⟩
  by_cases wait : ∃ d, a = .wait d
  · obtain ⟨d,rfl⟩ := wait
    have legal := edge.legal d rfl
    by_cases natural : s.soft = false
    · have slow : s.gravity < 400 :=
        Int.lt_trans (Int.lt_of_le_of_lt edge.speed small) (by decide)
      have one := (src.sample start legal natural slow).1
      rcases live_probe src.active src.live legal one live with ⟨fits,fly⟩|⟨over,same,_⟩
      · have len : t+(d.val+1) ≤ p.limit := by
          change here q ≤ _ at limit
          have now : here q = here root+(t+(d.val+1)) := time.2
          omega
        obtain ⟨paid,phase⟩ := src.fly (q:=q) start table edge.speed small legal natural slow fits len fly turns up
        exact finishStep (by intro e eq _ _;cases eq;exact paid) phase
      · exact finishStep (by intro e eq _ fit;cases eq;exact False.elim (Int.not_lt.mpr fit over))
          (src.plain start v move turns up r.motion straight (fun _ _ _ _ => same))
    · exact finishStep (fun _ _ f _ => False.elim (natural f))
        (src.plain start v move turns up r.motion straight (fun _ _ f _ => False.elim (natural f)))
  · have zero : n = 0 := by
      cases a with
      | wait d => exact False.elim (wait ⟨d,rfl⟩)
      | press | release => rfl
    exact finishStep (fun d eq => False.elim (wait ⟨d,eq⟩))
      (src.plain start v move turns up r.motion straight (fun _ eq => False.elim (by omega)))

private theorem run (start : Start w root p m) (table : Upper peak p.limit m gain) (small : peak < 20)
    (src : At scan gain s t) (keys : List Action) (path : Trace scan peak s keys)
    (live : (play w s keys).done = false) (limit : here (play w s keys) ≤ here root+p.limit) :
    AllPaid w m s keys ∧ ∃ t', At scan gain (play w s keys) t' := by
  induction keys generalizing s t with
  | nil => exact ⟨trivial,t,src⟩
  | cons a l ih =>
    let q := (motion w).step s a
    change (play w q l).done = false at live
    have next : q.done = false := by
      cases h : q.done
      · rfl
      · have same : play w q l = q := stopped w q l h
        rw [same,h] at live;cases live
    obtain ⟨paid,t',atNext⟩ := step src start table small a path.1 next (Nat.le_trans (Agenda.lower w q l) limit)
    obtain ⟨tail,finish⟩ := ih atNext path.2 live limit
    exact ⟨⟨paid,tail⟩,finish⟩

private theorem opening (start : Start w root p m) : At scan gain root 0 := by
  have high : root.gravity.units ≤ 400*(scale:Int) := Int.le_trans (Int.le_of_lt start.ready.gravity.2) (by decide)
  have bounds := raw (b:=root.body) start .start
  refine ⟨TurnTravel.regular_active start.ready.valid.free start.regular,start.live,start.held,
    start.aligned,rfl,scan.source.1,by have := scan.source.2;omega,Nat.le_refl _,by omega,?_,
    Or.inl .start,by simpa using bounds.2,fun _ => fresh bounds.1,fun _ => Or.inl ⟨scan.source.2,rfl⟩⟩
  rw [interval start.aligned];omega

-- Whole-row payment on every natural, non-overrunning wait and the
-- resulting upper phase at the single-beat launch in capped_entry.
theorem pays_rows (start : Start w root p m) (table : Upper peak p.limit m gain) (small : peak < 20)
    (keys : List Action) (path : Trace scan peak root keys)
    (live : (play w root keys).done = false) (limit : here (play w root keys) ≤ here root+p.limit) :
    let s := play w root keys
    AllPaid w m root keys ∧ cell s.body ≤ allowance root gain (here s-here root) := by
  obtain ⟨paid,t,dest⟩ := run start table small (opening start) keys path live limit
  have clock := dest.clock
  have high := dest.phase.high
  have span := cell_range (play w root keys).body
  dsimp only [allowance];rw [show here (play w root keys)-here root = t by omega]
  exact ⟨paid,by omega⟩

-- The exit scan can reuse this subframe at a later occurrence.
-- Replace only the gravity and charge; both rounded endpoints in
-- duration are unchanged, including a subtraction at frame end.
private theorem exit_speed (aligned : s.now.val%5 = 0) (legal : legalCut s 0)
    (natural : s.soft = false) (pos : 0 ≤ s.gravity.units) (up : s.gravity ≤ g) (small : g < 20) :
    let z := OrbitSchedule.top w {s with gravity:=g} 0
    distance w s 0 ≤ z ∧ z.floor ≤ 40 := by
  let dt := duration s 0
  let i := s.body.turns.val-30
  let q := {s with gravity:=g,soft:=false,body:={s.body with turns:=63}}
  have nonneg : 0 ≤ dt.units :=
    Int.le_trans (by decide : 0 ≤ shortest.units) (shortest_span aligned legal)
  have grav : (s.gravity*dt).units ≤ (g*dt).units :=
    ordered (Int.mul_le_mul_of_nonneg_right up nonneg) (by decide)
  have le : (int i).units ≤ (int 33).units := by
    rw [integral _ (by dsimp only [i];omega) (by dsimp only [i];omega),integral _ (by decide) (by decide)]
    exact Int.mul_le_mul_of_nonneg_right (by dsimp only [i];omega) (by decide)
  have boost : (frac 1 2*dt*int i).units ≤ (frac 1 2*dt*int 33).units :=
    ordered (Int.mul_le_mul_of_nonneg_left le (mul_nonneg (by decide) nonneg)) (by decide)
  change distance w s 0 ≤ distance w q 0 ∧ (distance w q 0).floor ≤ 40
  constructor
  · simp only [q,distance,fallDistance,natural,Bool.false_eq_true,if_false]
    exact ordered (Int.add_le_add grav boost) (by decide)
  · have exact := travel_error (s:=q) (w:=w) aligned legal rfl
      ⟨Int.le_trans pos up,Int.le_trans (Int.le_of_lt small) (by decide)⟩
    have cap : q.gravity.units ≤ 20*(scale:Int) := Int.le_trans (Int.le_of_lt small) (by decide)
    have cost : rate q ≤ 73*(scale:Int) := by
      unfold rate;simp only [scale,Nat.reducePow] at cap ⊢;omega
    change (distance w q 0).units/(scale:Int) ≤ 40
    simp only [show (0:Fin 10).val = 0 by rfl,Int.ofNat_zero,Int.zero_add,Int.one_mul,scale,Nat.reducePow]
      at exact cost ⊢;omega

-- If the actual exit survives at capped pressure, its maximum-speed
-- sample must cross the same threshold. The exit itself is outside
-- the prefix budget. Even a new record there cannot slow this probe.
theorem capped_entry (start : Start w root p m)
    (table : Upper peak p.limit m gain) (small : peak < 20)
    (keys : List Action) (path : Trace scan peak root keys)
    (endAt : play w root keys = s) (live : s.done = false) (limit : here s ≤ here root+p.limit)
    (legal : legalCut s 0) (natural : s.soft = false) (exitLive : (gravity w s 0).done = false)
    (fit : (gravity w s 0).body.resets.val = 15 ∨
      (distance w s 0).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale)
    (later : here s-here root ≤ t) (up : s.gravity ≤ g) (bounded : g < 20)
    (gate : (n:Int) ≤ rows s.body (gravity w s 0).body) (tighten : Bool)
    (kicks : tighten → OnlyKicks scan) :
    0 < OrbitSchedule.advance s.body.pose.row
      (if tighten then min 999999 (100000+(t:Int)*gain) else allowance root gain t)
      (OrbitSchedule.top w {s with gravity:=g} 0) n := by
  obtain ⟨_,u,src⟩ := run start table small (opening start) keys path (by rwa [endAt]) (by rwa [endAt])
  rw [endAt] at src
  have pos : 0 ≤ s.gravity.units := by have := start.pos;have := src.gravity;omega
  have one := (src.sample start legal natural
    (Int.lt_trans (Int.lt_of_le_of_lt up bounded) (by decide))).1
  have probe := live_probe src.active live legal one exitLive
  obtain ⟨fits,fly⟩ := probe.resolve_right (fun over => by omega)
  obtain ⟨maximal,size⟩ := exit_speed (w:=w) src.aligned legal natural pos up bounded
  let h := if tighten then min 999999 (100000+(t:Int)*gain) else allowance root gain t
  have high : cell s.body ≤ h := by
    have span := cell_range s.body
    have phase := src.phase.high
    have clock := src.clock
    have step := Int.mul_le_mul_of_nonneg_right (show (u:Int) ≤ t by omega) (Int.ofNat_nonneg gain)
    dsimp only [h,allowance];split
    · have := src.kicked (kicks ‹_›) one fits;omega
    · omega
  have v := Reach.restored src.active.1 (Window.cell src.active.good).2.1
  have kind := (live_wait v start.ready.sdf live legal exitLive src.aligned
    (fun f b => (src.sample start legal f b).1)).1.kind
  have projected := OrbitSchedule.project src.active live legal one fits high
    (by dsimp only [h,allowance];split <;> omega) size maximal fly.1 kind
  have := cell_range (gravity w s 0).body
  unfold OrbitSchedule.advance;dsimp only [h] at projected;omega

end FirstLock.RowBudget
