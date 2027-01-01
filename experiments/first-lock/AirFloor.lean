import BoundaryFlight

/- A positive fall ending short of support has already normalized its
   height. The margin left by that probe pays for a small upward bias
   in the reverse table, even when the restored height was integral. -/
namespace FirstLock.AirFloor
open Scalar Dominance TurnTravel Timed Micro

variable {w : World} {s : State} {d : Fin 10} {x dt g f : Scalar}

-- A near-whole final probe from a normalized height cannot stay put.
private theorem next_row {b : Body} (inside : Interior b) (small : x < 1)
    (near : (scale:Int) ≤ x.units+quantum) : b.pose.row < (advanceY b.y x).ceil := by
  let r := b.pose.row
  have range : -199 ≤ r ∧ r < 200 := row_range b.pose
  change x.units < (1:Scalar).units at small;rw [unit_one] at small
  have cell : (b.y+x).floor = r := by
    have lo : (r-1)*scale+quantum ≤ b.y.units := inside.lo
    have hi : b.y.units ≤ r*scale-quantum := inside.hi
    have band := round_interval (b.y.units+x.units) 1 (r*1048576) ((r+1)*1048576-1) (by decide)
    change (round (b.y.units+x.units) 1).units / (scale:Int) = r
    simp only [scale,quantum,Nat.reducePow] at band lo hi small near ⊢;omega
  let k := ((b.y+x)*1000000+frac 1 2).floor
  have digits : r*1000000 ≤ k ∧ k ≤ (r+1)*1000000 ∧ _ := TurnMask.quantized _ _ range cell
  obtain ⟨lo,hi,_⟩ := digits
  have top : k < 200000000 := by
    have cast (y : Coord) : signed y = (y.val:Int)-128 := rfl
    simp only [r,Pose.row,Kind.origin,cast] at hi;split at hi <;> omega
  have dest : Inside (advanceY b.y x) (k/1000000+1) := unscale k (by omega) top
  rw [dest.cell.2.1];change r < _;omega

-- A blocked probe on a normalized body implies support. On the first
-- whole probe of a restored body it may instead be a two-row collision;
-- in either case the lock-time slam cannot change the failed probe.
private theorem stalled {n : Nat} (pos : ¬x ≤ 0)
    (miss : fallStep w s.body (if x < 1 then x else 1) = none)
    (whole : fallStep w s.body 1 = none) :
    (descend w dt false (n+1) x s).body.pose = s.body.pose := by
  let b := {s.body with locking:=s.body.locking+dt}
  have again : fallStep w b 1 = none := by
    simp only [fallStep,b] at whole ⊢
    cases e : fallMotion w s.body.pose s.body.y 1 with
    | none => rfl
    | some a => rw [e] at whole;cases whole
  rw [descend,if_neg pos];dsimp only;rw [miss];dsimp only
  split
  · change (slam w 41 b).pose = _
    rw [slam,again]
  · rfl

-- Charge one row per full probe. The exceptional first probe can
-- consume two rows but still costs only one unit of distance.
private theorem probes (s : State) (dt x : Scalar) (fuel : Nat) (m : Int)
    (valid : Reach.Valid w s.body) (space : clearance w 41 s.body.pose < fuel)
    (fall : signed s.body.pose.y - signed (descend w dt false fuel x s).body.pose.y = m)
    (air : m < (clearance w 41 s.body.pose:Int)) (ready : 0 < m ∨ Interior s.body) :
    x.units+quantum < (m+1)*scale := by
  induction fuel generalizing s x m with
  | zero => omega
  | succ n ih =>
    by_cases stop : x ≤ 0
    · rw [descend,if_pos stop] at fall
      change x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop
      simp only [scale,quantum,Nat.reducePow] at *;omega
    have pos : 0 < x := Int.lt_of_not_ge stop
    let step : Scalar := if x < 1 then x else 1
    have positive : 0 < step := by dsimp only [step];split <;> first | exact pos | decide
    have small : step ≤ 1 := by
      dsimp only [step];split
      · rename_i lt;exact Int.le_of_lt lt
      · decide
    by_cases short : x < 1 ∧ 0 < m
    · have lt : x.units < (1:Scalar).units := short.1
      rw [unit_one] at lt;simp only [scale,quantum,Nat.reducePow] at lt ⊢;omega
    cases hit : fallStep w s.body step with
    | none =>
      have floor (h : Interior s.body) : grounded w.board s.body.pose := by
        cases e : grounded w.board s.body.pose with
        | true => rfl
        | false =>
          obtain ⟨c,go,_⟩ := interior_clear w s.body h valid.free e step positive small
          rw [go] at hit;cases hit
      have whole : fallStep w s.body 1 = none := by
        by_cases part : x < 1
        · have h := ready.resolve_left (fun p => short ⟨part,p⟩)
          exact grounded_stop w s.body h (floor h) 1
        · simpa only [step,if_neg part] using hit
      rw [stalled stop hit whole] at fall
      have h := ready.resolve_left (by omega)
      rw [clearance,if_pos (floor h)] at air;omega
    | some c =>
      let t := {s with body:=erased s.body c}
      have place : t.body.pose = c.pose := by dsimp only [t,erased];split <;> rfl
      rw [descend,if_neg stop] at fall;dsimp only at fall;rw [hit] at fall
      change signed s.body.pose.y - signed (descend w dt false n (x-step) t).body.pose.y = m at fall
      by_cases part : x < 1
      · have stayed : ¬0 < m := fun p => short ⟨part,p⟩
        have inside := ready.resolve_left stayed
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        have e : step = x := if_pos part
        rw [e] at hit fall
        have done : descend w dt false n (x-x) t = t := by
          cases n <;> simp only [descend,if_pos empty]
        rw [done,place] at fall
        obtain ⟨dest,_,same|⟨_,down,_⟩⟩ := interior_fall w _ _ inside (clear_y _ _ valid.free).1 x pos
          (Int.le_of_lt part) hit
        · rw [same] at fall
          have eq := (Inside.cell dest).2.1
          rw [fall_height w _ _ x inside hit,same] at eq
          rw [show m = 0 by omega,Int.zero_add,Int.one_mul]
          apply Int.lt_of_not_ge;intro near
          have := next_row inside part near;omega
        · have row := (row_below _ (clear_y _ _ valid.free).1).1
          simp only [Pose.row,Pose.move,Pose.make] at row
          rw [down] at fall;simp only [Pose.move,Pose.make] at fall;omega
      · have e : step = 1 := if_neg part
        rw [e] at hit fall
        obtain ⟨active,_,jump,len⟩ := BoundaryFlight.full valid hit
        have clean := (Reach.normalized valid.band (by decide) (by decide) hit).2.2.1
        have next : Interior t.body := by dsimp only [t,erased];split <;> exact clean
        have openCell : blocked w.board t.body.pose = false := by
          rw [place];exact active.1
        have state := Reach.restored openCell (Inside.cell next).2.1
        let j := signed s.body.pose.y - signed c.pose.y
        have k : 1 ≤ j := by dsimp only [j];omega
        have len' : (clearance w 41 s.body.pose:Int) = j + clearance w 41 t.body.pose := by
          rw [place];exact len
        have tail := ih t (x-1) (m-j) state (by omega) (by rw [place];dsimp only [j];omega)
          (by omega) (.inr next)
        by_cases hi : x.units < 64*(scale:Int)
        · change ¬ x.units < (1:Scalar).units at part;rw [unit_one] at part
          rw [Overrun.subtract x (by omega) hi] at tail
          simp only [scale,Nat.reducePow] at tail ⊢;omega
        · have cap := room _ valid.free
          have over := (Overrun.excess_step x part 40 (by decide)).mpr
            (by simp only [scale,Nat.reducePow] at hi ⊢;omega)
          simp only [scale,quantum,Nat.reducePow] at over tail ⊢;omega

private def bias := frac 1 10000000

def limit (g f : Scalar) (beats : Nat) :=
  (faster (g*frac beats 10) (frac 5 100) * f + bias).floor.toNat

-- The clock subtracts two rounded endpoints; the table divides once.
private theorem clock (aligned : s.now.val%5 = 0) (cut : legalCut s d) :
    let t := frac (d.val+1) 10
    let actual := duration s d
    Small t 1 ∧ Small actual 1 ∧ frac 99 1000 ≤ actual ∧ t.units ≤ actual.units+fine := by
  have grid : ∀ i j : Fin 10, i.val+(j.val+1) ≤ 10 →
      let t := frac (j.val+1) 10
      let actual := frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50
      Small t 1 ∧ Small actual 1 ∧ frac 99 1000 ≤ actual ∧ t.units ≤ actual.units+fine := by
    unfold Small;decide
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have room := of_decide_eq_true ((Bool.and_eq_true ..).mp cut).1
  have fit : i.val+(d.val+1) ≤ 10 := by dsimp only [i,endTick] at *;omega
  have sub : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have stop : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [i,endTick];omega
  rw [duration];dsimp only;rw [stop,sub];exact grid i d fit

private theorem product (h : Small g 90) (t : Small dt 1) :
    Small (faster (g*dt) (frac 5 100)) 101 ∧
    g.units*dt.units-(fine:Int)*scale ≤ (g*dt).units*scale ∧
    (g*dt).units*scale ≤ g.units*dt.units+(fine:Int)*scale := by
  have lo := Int.mul_nonneg h.1 t.1
  have hi := Int.mul_le_mul_of_nonneg_left t.2 h.1
  have err := accurate (g.units*dt.units) scale (by decide)
    (by simp only [Small,scale,Nat.reducePow] at h hi ⊢;omega)
  change _ ≤ (g*dt).units*scale ∧ (g*dt).units*scale ≤ _ at err
  refine ⟨?_,err⟩
  have floor : Small (frac 5 100) 101 := by unfold Small;decide
  simp only [Small,faster_order,scale,fine,Nat.reducePow] at h hi err floor ⊢;omega

-- Each rounding is bounded separately, including the final addition.
-- A quantum (2^-20) is the guaranteed post-probe height margin.
private theorem padded {t : Scalar} (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ f = int k)
    (small : Small g 90) (a : Small t 1) (b : Small dt 1) (le : t.units ≤ dt.units+fine) :
    (faster (g*t) (frac 5 100)*f+bias).units ≤
      (faster (g*dt) (frac 5 100)*f+0).units+quantum := by
  obtain ⟨k,lo,hi,eq⟩ := finite
  obtain ⟨left,_,up⟩ := product small a
  obtain ⟨right,low,_⟩ := product small b
  have clockCost := Int.mul_le_mul_of_nonneg_left le small.1
  rw [Int.mul_add] at clockCost
  have close : (faster (g*t) (frac 5 100)).units ≤
      (faster (g*dt) (frac 5 100)).units + 92*fine := by
    simp only [Small,faster_order,scale,fine,Nat.reducePow] at clockCost small low up ⊢;omega
  have compare := Int.mul_le_mul_of_nonneg_right close (Int.ofNat_nonneg k)
  rw [Int.add_mul] at compare
  obtain ⟨x,_,xhi⟩ := times _ _ k eq lo (by omega) left
  obtain ⟨y,ylo,_⟩ := times _ _ k eq lo (by omega) right
  have extra : Small bias 101 := by unfold Small;decide
  have paid : bias.units ≤ 7000*(fine:Int) := by decide
  have lhs := (added _ _ x extra).2.2
  have rhs := (added _ 0 y (by unfold Small;decide)).2.1
  rw [unit_zero] at rhs
  simp only [fine,quantum,Nat.reducePow] at compare xhi ylo paid lhs rhs ⊢;omega

-- A larger departure gravity and any accumulated turns can only add
-- distance. Compare after both separate SDF products made by the engine.
private theorem actual (soft : s.soft) (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ g.units) (rise : g ≤ s.gravity) (time : 0 ≤ dt.units) :
    (faster (g*dt) (frac 5 100) * w.handling.sdf + 0).units ≤
      (fallDistance w s dt false).units := by
  let f := w.handling.sdf
  obtain ⟨k,lo,hi,eq⟩ := finite
  have exact : f.units = (k:Int)*scale := by
    dsimp only [f];rw [eq,integral _ (by omega) (by omega)]
  have nz : 0 ≤ f.units := by rw [exact];exact Int.mul_nonneg (by omega) (by decide)
  have finiteDrop : (w.handling.sdf == 41) = false := by
    apply (beq_eq_false_iff_ne ..).mpr
    intro infinite
    dsimp only [f] at exact
    rw [infinite,show (41:Scalar).units = 41*(scale:Int) by decide] at exact
    simp only [scale,Nat.reducePow] at exact;omega
  have base : (g*dt).units ≤ (s.gravity*dt).units :=
    round_le (Int.mul_nonneg pos time) (Int.mul_le_mul_of_nonneg_right rise time) (by decide)
  have raw : (faster (g*dt) (frac 5 100)*f).units ≤
      (faster (s.gravity*dt*f) (frac 5 100*f)).units := by
    rw [faster_order];unfold faster;split
    · exact Int.le_max_right ..
    · exact Int.le_trans (round_le (Int.mul_nonneg (mul_nonneg pos time) nz)
        (Int.mul_le_mul_of_nonneg_right base nz) (by decide)) (Int.le_max_left ..)
  have start : 0 ≤ (faster (g*dt) (frac 5 100)*f).units := by
    apply mul_nonneg _ nz;rw [faster_order];exact Int.le_trans (by decide) (Int.le_max_right ..)
  have boost : (0:Scalar).units ≤ (frac 1 2*dt*int (↑(s.body.turns.val-30))).units := by
    rw [unit_zero];apply mul_nonneg (mul_nonneg (by decide) time)
    rw [integral _ (by omega) (by omega)];exact Int.mul_nonneg (by omega) (by decide)
  simp only [fallDistance,soft,finiteDrop,Bool.not_true,Bool.false_eq_true,if_false]
  exact round_le (Int.add_nonneg start (by decide)) (Int.add_le_add raw boost) (by decide)

-- At 90 G even a single legal beat at SDF 5 exceeds available room.
-- Thus arbitrary restored gravities need no global rounding bound.
private theorem fast (high : 90 ≤ g) (slow : frac 99 1000 ≤ dt)
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ f = int k) :
    41*(scale:Int) ≤ (faster (g*dt) (frac 5 100)*f+0).units := by
  obtain ⟨k,lo,hi,eq⟩ := finite
  have five : (5:Scalar).units ≤ f.units := by
    rw [eq,integral _ (by omega) (by omega),show (5:Scalar).units = 5*(scale:Int) by decide]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  let x := (90:Scalar)*frac 99 1000
  have bound : x.units ≤ (faster (g*dt) (frac 5 100)).units := by
    rw [faster_order];apply Int.le_trans _ (Int.le_max_left ..)
    apply round_le (by decide) _ (by decide)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left slow (by decide))
      (Int.mul_le_mul_of_nonneg_right high (Int.le_trans (by decide) slow))
  have mult : (x*5).units ≤ (faster (g*dt) (frac 5 100)*f).units := by
    apply round_le (by decide) _ (by decide)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left five (by decide))
      (Int.mul_le_mul_of_nonneg_right bound (Int.le_trans (by decide) five))
  exact Int.le_trans (by decide : 41*(scale:Int) ≤ (x*5+0).units)
    (round_le (by decide) (Int.add_le_add_right mult _) (by decide))

theorem lower {rows : Nat} (valid : Reach.Valid w s.body) (on : s.done = false)
    (cut : legalCut s d) (aligned : s.now.val%5 = 0) (soft : s.soft)
    (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (pos : 0 ≤ g.units) (rise : g ≤ s.gravity)
    (fall : signed s.body.pose.y - signed (gravity w s d).body.pose.y = (rows:Int))
    (moved : 0 < rows) (air : rows < clearance w 41 s.body.pose) :
    limit g w.handling.sdf (d.val+1) ≤ rows := by
  have free : grounded w.board s.body.pose = false := by
    cases h : grounded w.board s.body.pose with
    | false => rfl
    | true => rw [clearance,if_pos h] at air;omega
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let x := fallDistance w s (duration s d) false
  have travel : signed t.body.pose.y - signed (descend w (duration s d) false 41 x t).body.pose.y =
      (rows:Int) := by
    simp only [gravity,on,cut,free,Bool.not_true,Bool.false_eq_true,Bool.or_self,Bool.and_false,
      if_false] at fall
    split at fall <;> exact fall
  have cap := room _ valid.free
  have stop : x.units+quantum < ((rows:Int)+1)*scale :=
    probes t _ _ 41 _ valid cap travel (Int.ofNat_lt.mpr air) (.inl (Int.ofNat_lt.mpr moved))
  obtain ⟨a,b,slow,le⟩ := clock aligned cut
  have less := actual soft finite pos rise b.1
  by_cases high : 90 ≤ g
  · have huge : 41*(scale:Int) ≤ x.units := Int.le_trans (fast high slow finite) less
    simp only [scale,quantum,Nat.reducePow] at stop huge;omega
  have small : Small g 90 := by
    have bound : g.units < (90:Scalar).units := Int.lt_of_not_ge high
    rw [show (90:Scalar).units = 90*(scale:Int) by decide] at bound
    exact ⟨pos,Int.le_of_lt bound⟩
  have upper := Int.lt_of_le_of_lt (padded finite small a b le)
    (Int.lt_of_le_of_lt (Int.add_le_add_right less _) stop)
  have below := (Int.ediv_lt_iff_lt_mul (by decide : 0 < (scale:Int))).mpr upper
  have cast (a : Int) (lt : a < (rows:Int)+1) : a.toNat ≤ rows := by
    have le : a ≤ rows := by omega
    cases a
    · exact Int.ofNat_le.mp le
    · exact Nat.zero_le _
  exact cast _ below

end FirstLock.AirFloor
