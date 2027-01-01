import OrbitEntry

/- The grid is an over-approximation of live waits, not an instruction to
   cut a gravity segment. A last *successful* fractional probe may land on
   support. Only a further, blocked probe requires a spare reset. -/
namespace FirstLock.CreditGrid
open Scalar Dominance Aperture
open TurnTravel (Active room ordered)
open OrbitEntry (rows Aligned offset)
open BoundaryFlight.Stride (cell cell_range Grid quantize rate)

variable {w : World} {s q : State} {b c : Body} {d : Fin 10} {x : Scalar}

abbrev gap (w : World) (b : Body) := Timed.clearance w 41 b.pose

def Kept (b c : Body) := c.turns = b.turns ∧ c.resets = b.resets ∧ c.total = b.total

private def History (b c : Body) :=
  signed c.low < signed b.low ∨ c.low = b.low ∧ Kept b c

private theorem History.then {a : Body} (h : History a b) (j : History b c) : History a c := by
  rcases h with h|⟨same,r,t,u⟩ <;> rcases j with j|⟨eq,r',t',u'⟩
  · exact .inl (Int.lt_trans j h)
  · exact .inl (by rwa [eq])
  · exact .inl (by rwa [same] at j)
  · exact .inr ⟨eq.trans same,r'.trans r,t'.trans t,u'.trans u⟩

private theorem history (active : Active w c) (hit : fallStep w b x = some c) :
    History b (Timed.erased b c) := by
  have total : c.total = b.total := by
    unfold fallStep at hit
    cases e : fallMotion w b.pose b.y x with
    | none => rw [e] at hit;cases hit
    | some pair =>
      rw [e] at hit
      have eq : b.recordFall pair.1 pair.2 = c := Option.some.inj hit
      rw [←eq];unfold Body.recordFall;split <;> rfl
  rcases (Natural.Power.record active hit).2 with ⟨low,eq,_⟩|⟨_,same,r,t⟩
  · unfold Timed.erased;split <;> exact Or.inl (by simp only [eq];exact low)
  · unfold Timed.erased;split <;> exact Or.inr ⟨same,r,t,total⟩

private def Flight (b c : Body) (x : Scalar) :=
  ∃ k : Int, quantize x.units ≤ k ∧ k ≤ -quantize (-x.units) ∧
    let j := cell b+k-rows b c*1000000
    0 ≤ j ∧ j < 1000000 ∧ cell c = max 1 j

private structure Run (w : World) (b c : Body) (x : Scalar) : Prop where
  kept : History b c
  grid : Grid b → Grid c
  ray : (gap w b:Int) = rows b c + gap w c
  move : (x.units ≤ (gap w b:Int)*scale ∧ Flight b c x) ∨
    ((gap w b:Int)*scale < x.units ∧ gap w c = 0 ∧ cell c = cell b ∧ c.resets.val < 15)

private theorem identify {i : Int} (p : Micro.Phase b i false) : cell b = i := by
  have range := row_range b.pose
  have lo := p.lo
  have hi := p.hi
  have step : Micro.Step 1 1000000 1000000 41000000 := by unfold Micro.Step;decide
  obtain ⟨k,l,u,eq⟩ := p.exact.quantize (by omega) (by omega) step
  change max 1 ((((b.y+1)*1000000 + frac 1 2).floor)%1000000) = i
  rw [eq];omega

private theorem fraction (v : Reach.Valid w b) (g : Grid b) (pos : 0 < x) (short : x < 1)
    (hit : fallStep w b x = some c) : Grid (Timed.erased b c) ∧ Flight b (Timed.erased b c) x := by
  have lo : 0 < x.units := by rw [←unit_zero];exact pos
  have hi : x.units < (scale:Int) := by rw [←unit_one];exact short
  have budget : Micro.Step x (quantize x.units) (-quantize (-x.units)) := by
    simp only [Micro.Step,Micro.margin,if_false,quantize,scale,Nat.reducePow] at lo hi ⊢;omega
  obtain ⟨k,l,u,loc,p,_⟩ := g.fall w (clear_y _ _ v.free).1 pos (Int.le_of_lt short) budget hit
  have step : signed c.pose.y = if cell b+k < 1000000 then signed b.pose.y else signed b.pose.y-1 := by
    rw [loc];split
    · rfl
    · have row := (row_below b.pose (clear_y _ _ v.free).1).1
      simp only [Pose.row,Pose.move,Pose.make] at row ⊢;omega
  have eq : cell (Timed.erased b c) = cell c := by unfold Timed.erased;split <;> rfl
  have atRow : (Timed.erased b c).pose = c.pose := by unfold Timed.erased;split <;> rfl
  have lim := budget.2.1
  have low := budget.1
  have span := cell_range b
  have grid : Grid c := by unfold Grid;rw [identify p];exact p
  refine ⟨by unfold Timed.erased;split <;> exact grid.copy rfl rfl,k,l,u,?_⟩
  simp only [eq,identify p,Micro.next,rows,atRow,step];split <;> omega

-- Consume whole probes first and round only the one final fraction.
-- An aligned first whole probe may start at a restored non-grid height.
private theorem inspect (dt : Scalar) (fuel : Nat) (v : Reach.Valid w s.body)
    (single : Aligned w s.body) (start : Grid s.body ∨ 1 ≤ x)
    (space : gap w s.body < fuel) (pos : 0 ≤ x.units)
    (live : (descend w dt false fuel x s).done = false) :
    Run w s.body (descend w dt false fuel x s).body x := by
  induction fuel generalizing s x with
  | zero => omega
  | succ n ih =>
    by_cases stop : x ≤ 0
    · rw [descend,if_pos stop]
      change x.units ≤ (0:Scalar).units at stop;rw [unit_zero] at stop
      have span := cell_range s.body
      refine ⟨.inr ⟨rfl,rfl,rfl,rfl⟩,id,by simp [rows],.inl ⟨?_,0,?_,?_,?_⟩⟩ <;>
        simp only [rows,quantize,scale,Nat.reducePow] <;> omega
    rw [descend,if_neg stop] at live ⊢;dsimp only at live ⊢
    cases floor : grounded w.board s.body.pose with
    | true =>
      have miss : fallStep w s.body (if x < 1 then x else 1) = none := by
        split
        · rename_i short
          exact grounded_stop w s.body (start.resolve_right (Int.not_le.mpr short)).inside floor _
        · exact Impact.supported_edge v.band floor
      rw [miss] at live ⊢;dsimp only at live ⊢;split at live
      · cases live
      · rename_i no
        rw [if_neg no]
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at no
        have empty : gap w s.body = 0 := by rw [gap,Timed.clearance,if_pos floor]
        refine ⟨.inr ⟨rfl,rfl,rfl,rfl⟩,fun g => g.copy rfl rfl,by simp [rows,gap],
          .inr ⟨?_,empty,rfl,Nat.lt_of_not_ge no.2⟩⟩
        rw [empty,Int.ofNat_zero,Int.zero_mul,←unit_zero];exact Int.lt_of_not_ge stop
    | false =>
      obtain ⟨a,whole,fall⟩ := single floor
      by_cases short : x < 1
      · have g := start.resolve_right (Int.not_le.mpr short)
        have p := Int.lt_of_not_ge stop
        obtain ⟨c,hit,active,_,_,length⟩ := BoundaryFlight.fractional v whole x p (Int.le_of_lt short)
        have small : x.units ≤ (gap w s.body:Int)*scale := by
          change x.units < (1:Scalar).units at short;rw [unit_one] at short
          rw [gap,Timed.clearance,if_neg (by simp [floor])]
          simp only [scale,Nat.reducePow] at short ⊢;omega
        have empty : x-x ≤ 0 := by
          change (round (x.units-x.units) 1).units ≤ (0:Scalar).units;rw [Int.sub_self];decide
        rw [if_pos short,hit];dsimp only
        have result : Run w s.body (Timed.erased s.body c) x := by
          obtain ⟨grid,fly⟩ := fraction v g p short hit
          refine ⟨history active hit,fun _ => grid,?_,.inl ⟨small,fly⟩⟩
          unfold Timed.erased;split <;> exact length
        cases n with
        | zero => exact result
        | succ n => rw [descend,if_pos empty];exact result
      obtain ⟨next,_,_,length⟩ := BoundaryFlight.full v whole
      obtain ⟨p,same,_⟩ := BoundaryFlight.Stride.whole v whole
      let t := {s with body:=Timed.erased s.body a}
      have active : Active w t.body := by dsimp only [t,Timed.erased];split <;> exact next
      have loc : t.body.pose = a.pose := by dsimp only [t,Timed.erased];split <;> rfl
      have grid : Grid a := by unfold Grid;rw [same];exact p
      have kept : Grid t.body ∧ cell t.body = cell s.body := by
        dsimp only [t,Timed.erased];split <;> exact ⟨grid.copy rfl rfl,same⟩
      have moved : rows s.body t.body = 1 := by unfold rows;rw [loc];exact fall
      have span : (gap w s.body:Int) = (gap w t.body:Int)+1 := by
        rw [gap,gap,loc];unfold rows at fall;omega
      rw [if_neg short,whole] at live ⊢
      have unit : (scale:Int) ≤ x.units := by rw [←unit_one];exact Int.not_lt.mp short
      have after : 0 ≤ (x-1).units := by
        change 0 ≤ (round (x.units-(1:Scalar).units) 1).units
        rw [unit_one];exact Int.le_trans (by decide : 0 ≤ (round 0 1).units) (ordered (by omega) (by decide))
      have tail := ih (s:=t) (x:=x-1) (Reach.restored active.1 (Window.cell active.good).2.1)
        (OrbitEntry.aligned active) (.inl kept.1) (by omega) after live
      let z := (descend w dt false n (x-1) t).body
      have diff : rows s.body z = rows t.body z+1 := by unfold rows at moved ⊢;omega
      have bound : gap w s.body < 41 := room _ v.free
      have more := Overrun.excess_step x short (gap w t.body) (by omega)
      change Run w s.body z x
      have eq : (gap w t.body:Int) = rows t.body z + gap w z := tail.ray
      refine ⟨(history next whole).then tail.kept,fun _ => tail.grid kept.1,by omega,?_⟩
      rcases tail.move with ⟨fit,k,l,u,rem⟩|⟨over,ground,id,low⟩
      · have fits : x.units ≤ (gap w s.body:Int)*scale := by
          rw [span];exact Int.not_lt.mp (mt more.mpr (Int.not_lt.mpr fit))
        have sub := Overrun.subtract x unit (by simp only [scale,Nat.reducePow] at fits ⊢;omega)
        left;refine ⟨fits,k+1000000,?_,?_,?_⟩
        · simp only [quantize,scale,Nat.reducePow] at sub l ⊢;omega
        · simp only [quantize,scale,Nat.reducePow] at sub u ⊢;omega
        · dsimp only;rw [show cell s.body+(k+1000000)-rows s.body z*1000000 =
              cell t.body+k-rows t.body z*1000000 by rw [kept.2,diff];omega];exact rem
      · exact .inr ⟨by rw [span];exact more.mp over,ground,id.trans kept.2,low⟩

private theorem run (v : Reach.Valid w s.body) (single : Aligned w s.body)
    (on' : s.done = false) (cut : legalCut s d) (live : (gravity w s d).done = false)
    (start : Grid s.body ∨ 1 ≤ distance w s d) (pos : 0 ≤ (distance w s d).units) :
    Run w s.body (gravity w s d).body (distance w s d) := by
  let t := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let go := fun f => descend w (duration s d) f 41 (fallDistance w s (duration s d) f) t
  let f := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  have eq : (gravity w s d).done = (go f).done ∧ (gravity w s d).body = (go f).body := by
    simp only [gravity,on',cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> exact ⟨rfl,rfl⟩
  rw [eq.1] at live;rw [eq.2]
  cases force : f with
  | true =>
    have ground := ((Bool.and_eq_true ..).mp force).2
    rw [force] at live
    dsimp only [go] at live
    rw [descend,if_neg (forced_positive w s d)] at live
    dsimp only [t] at live
    have blocked : fallStep w s.body 1 = none := Impact.supported_edge v.band ground
    have whole : ¬fallDistance w s (duration s d) true < 1 :=
      Int.not_lt.mpr (OrbitEntry.forced_one w s d)
    rw [if_neg whole,blocked] at live
    simp [State.done,lock] at live
  | false =>
    rw [force] at live
    exact inspect (s:=t) _ 41 v single start (room _ v.free) pos live

-- The same base and per-beat drift bound may cover the entire search
-- window, even if the gravity rises at a frame boundary.
def speed (base : Nat) (b : Body) := base + (b.turns.val-30)

structure Speed (g : Scalar) (base drift : Nat) : Prop where
  positive : 0 < base
  small : g.units ≤ 400*(scale:Int)
  lo : (base:Int)*scale ≤ 2*g.units
  hi : 100000*g.units ≤ ((base:Int)*50000+drift)*scale

variable {base drift n : Nat}

private theorem estimate (bounds : Speed s.gravity base drift) (aligned : s.now.val%5 = 0)
    (cut : legalCut s d) (plain : s.soft = false) :
    let x := distance w s d
    let k := (d.val+1)*speed base s.body
    0 ≤ x.units ∧ (k:Int)*50000 ≤ quantize x.units ∧
      -quantize (-x.units) ≤ (k:Int)*50000+↑((d.val+1)*drift) ∧
      (x.units ≤ (gap w s.body:Int)*scale → k ≤ gap w s.body*20) := by
  obtain ⟨pos,small,low,high⟩ := bounds
  have nonneg : 0 ≤ s.gravity.units := by simp only [scale,Nat.reducePow] at low;omega
  have err := OrbitEntry.travel_error (w:=w) aligned cut plain ⟨nonneg,small⟩
  have lower : (speed base s.body:Int)*scale ≤ rate s := by
    simp only [rate,Int.min_eq_left small,speed,Int.ofNat_add,Int.add_mul];omega
  have upper : 50000*rate s ≤ ((speed base s.body:Int)*50000+drift)*scale := by
    simp only [rate,Int.min_eq_left small,speed,Int.ofNat_add,Int.add_mul,Int.mul_assoc,
      scale,Nat.reducePow] at high ⊢;omega
  have a := Int.mul_le_mul_of_nonneg_left lower (Int.ofNat_nonneg (d.val+1))
  have z := Int.mul_le_mul_of_nonneg_left upper (Int.ofNat_nonneg (d.val+1))
  rw [←Int.mul_assoc] at a
  rw [Int.mul_left_comm _ 50000,←Int.mul_assoc (↑(d.val+1:Nat):Int) _ (scale:Int),
    Int.mul_add (↑(d.val+1:Nat):Int),
    ←Int.mul_assoc (↑(d.val+1:Nat):Int)] at z
  have positive : (0:Int) < ↑((d.val+1)*speed base s.body) :=
    Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos d.val)
      (show 0 < speed base s.body by unfold speed;omega))
  dsimp only
  refine ⟨?_,?_,?_,fun fits => Int.ofNat_le.mp ?_⟩ <;>
    simp only [Int.ofNat_mul,Int.ofNat_add,Int.ofNat_one,quantize,scale,Nat.reducePow] at * <;>
    omega

def band (b : Body) := (cell b).toNat / 50000

theorem band_lt (b : Body) : band b < 20 := by
  have span := cell_range b
  have cast := Int.toNat_of_nonneg (show 0 ≤ cell b by omega)
  change ((cell b).toNat:Int) = cell b at cast
  unfold band;omega

-- This is the exact ordinary shift, including its carry lane. The
-- possible nudge from zero to one stays in the residue budget.
structure Shift (w : World) (b c : Body) (distance : Nat) : Prop where
  fits : distance ≤ gap w b*20
  down : 0 ≤ rows b c
  travel : band b + distance = (rows b c).toNat*20 + band c

private theorem project (flight : Flight b c x) {k budget : Nat}
    (lo : (k:Int)*50000 ≤ quantize x.units)
    (hi : -quantize (-x.units) ≤ (k:Int)*50000+budget)
    (residue : offset (cell b)+budget < 50000) :
    0 ≤ rows b c ∧ band b + k = (rows b c).toNat*20+band c ∧
    offset (cell c) ≤ offset (cell b)+budget := by
  obtain ⟨m,l,u,rem⟩ := flight
  dsimp only at rem
  have src := cell_range b
  have casts (a : Body) : ((cell a).toNat:Int) = cell a :=
    Int.toNat_of_nonneg (Int.le_trans (by decide) (cell_range a).1)
  have fromCell := casts b
  have toCell := casts c
  have down : 0 ≤ rows b c := by omega
  have cast : ((rows b c).toNat:Int) = rows b c := Int.toNat_of_nonneg down
  simp only [band,offset] at residue ⊢;omega

structure Segment (w : World) (b c : Body) (x : Scalar) (advance budget : Nat) : Prop where
  kept : Kept b c
  grid : Grid b → Grid c
  ray : (gap w b:Int) = rows b c + gap w c
  residue : offset (cell c) ≤ offset (cell b)+budget
  move : Shift w b c advance ∨
    ((gap w b:Int)*scale < x.units ∧ gap w c = 0 ∧ cell c = cell b ∧ b.resets.val < 15)

-- The precondition on raw heights is local to the *first* probe.
-- Normalized sub-row starts need no minimum-distance hypothesis.
theorem segment (v : Reach.Valid w s.body) (single : Aligned w s.body)
    (on' : s.done = false) (cut : legalCut s d) (aligned : s.now.val%5 = 0)
    (live : (gravity w s d).done = false) (old : (gravity w s d).body.low = s.body.low)
    (start : Grid s.body ∨ 1 ≤ distance w s d)
    (bounds : Speed s.gravity base drift)
    (residue : offset (cell s.body)+↑((d.val+1)*drift) < 50000)
    (soft : s.soft → w.handling.sdf = 41 ∧ gap w s.body ≤ 38) :
    Segment w s.body (gravity w s d).body (distance w s d)
      ((d.val+1)*speed base s.body) ((d.val+1)*drift) := by
  have far (h : s.soft) : (gap w s.body:Int)*scale < (distance w s d).units := by
    obtain ⟨sdf,space⟩ := soft h
    have long := OrbitEntry.infinite_floor sdf h aligned cut
    simp only [scale,Nat.reducePow] at long ⊢;omega
  have pos : 0 ≤ (distance w s d).units := by
    cases h : s.soft
    · exact (estimate bounds aligned cut h).1
    · exact Int.le_trans (Int.mul_nonneg (Int.ofNat_nonneg _) (by decide)) (Int.le_of_lt (far h))
  obtain ⟨hist,grid,ray,move⟩ := run v single on' cut live start pos
  have kept := (Or.resolve_left hist (by rw [old];omega)).2
  rcases move with ⟨fits,flight⟩|⟨over,floor,same,spare⟩
  · have plain : s.soft = false := Bool.eq_false_iff.mpr fun h => Int.not_le.mpr (far h) fits
    obtain ⟨_,lo,hi,size⟩ := estimate bounds aligned cut plain
    obtain ⟨down,cost,carry⟩ := project flight lo hi residue
    exact ⟨kept,grid,ray,carry,.inl ⟨size fits,down,cost⟩⟩
  · exact ⟨kept,grid,ray,by rw [same];exact Int.le_add_of_nonneg_right (Int.ofNat_nonneg _),
      .inr ⟨over,floor,same,by rwa [←kept.2.1]⟩⟩

variable {amount budget v t span : Nat}

-- The two possible destinations are exactly plain and carry. In
-- particular, carry is impossible on the last row at zero shift.
theorem Shift.lanes (move : Shift w b c amount) :
    let r := amount/20
    let j := band b+amount%20
    (j < 20 ∧ (rows b c).toNat = r ∧ band c = j) ∨
      (20 ≤ j ∧ (rows b c).toNat = r+1 ∧ band c = j-20 ∧ r+1 ≤ gap w b) := by
  have lo := band_lt b
  have hi := band_lt c
  have cost := move.travel
  have fits := move.fits
  dsimp only;omega

-- For an airborne endpoint every virtual split is still airborne.
-- This is only a statement about the projected graph, not re-timing
-- of the physical tape.
theorem Segment.split (seg : Segment w b c x (n*v) budget)
    (air : 0 < gap w c) (cut : t ≤ n) :
    let h := band b+t*v
    h/20 < gap w b ∧ h%20+(n-t)*v = ((rows b c).toNat-h/20)*20+band c ∧
      h/20 ≤ (rows b c).toNat := by
  have move := seg.move.resolve_right (fun over => by have := over.2.1;omega)
  have cost := move.travel
  have ray := seg.ray
  have down : ((rows b c).toNat:Int) = rows b c := Int.toNat_of_nonneg move.down
  have le := Nat.mul_le_mul_right v cut
  have sum : t*v+(n-t)*v = n*v := by rw [←Nat.add_mul,Nat.add_sub_of_le cut]
  have hi := band_lt c
  dsimp only;omega

theorem frame {root : State} {last : Nat}
    (cut : legalCut s d) (stamp : s.now.val = root.now.val+5*t)
    (fits : t+(d.val+1) ≤ last) :
    d.val+1 ≤ min (last-t) (10-(root.now.val%50/5+t)%10) := by
  have legal := of_decide_eq_true ((Bool.and_eq_true ..).mp cut).1
  unfold endTick at legal;omega

-- Enumerate backwards from min(span, room/speed), stopping as soon
-- as the earlier input phase cannot cover the deficit.
def extensions (room v t : Nat) : Nat → List Nat
  | 0 => []
  | last+1 =>
    if t < last+1 ∧ room-(last+1)*v < 20
    then (last+1) :: extensions room v t last else []

private theorem member {room last : Nat} (later : t < n) (fits : n ≤ last)
    (paid : room-n*v < 20) : n ∈ extensions room v t last := by
  induction last with
  | zero => omega
  | succ last ih =>
    have le := Nat.mul_le_mul_right v fits
    rw [extensions,if_pos (by omega),List.mem_cons]
    exact (Nat.eq_or_lt_of_le fits).imp_right (fun lt => ih (by omega))

def lane (word phase : Nat) := (word >>> (6*phase)) &&& 31

-- Even with zero spare resets a successful wait can end on support.
-- Each such longer wait is retained after `covered` breaks the forward
-- loop; the packed right shift recovers exactly its launching lane.
theorem Segment.support (seg : Segment w b c x (n*v) budget)
    (floor : gap w c = 0) (full : x.units ≤ (gap w b:Int)*scale ∨ b.resets.val = 15)
    (positive : 0 < v) (later : t < n) (fits : n ≤ span) :
    let room := gap w b*20
    let deficit := room-n*v
    n*v ≤ room ∧ deficit < 20 ∧ band b = deficit+band c ∧
      n ∈ extensions room v t (min span (room/v)) ∧
      ∀ word, lane (word >>> (deficit*6)) (band c) = lane word (band b) := by
  have move := seg.move.resolve_right (fun over => by
    obtain ⟨large,_,_,spare⟩ := over;omega)
  have cost := move.travel
  have size := move.fits
  have ray := seg.ray
  have down : ((rows b c).toNat:Int) = rows b c := Int.toNat_of_nonneg move.down
  have low := band_lt b
  have high := band_lt c
  have paid : gap w b*20-n*v < 20 := by omega
  have eq : band b = gap w b*20-n*v+band c := by omega
  dsimp only
  refine ⟨size,paid,eq,member later (Nat.le_min.mpr ⟨fits,(Nat.le_div_iff_mul_le positive).mpr size⟩)
    paid,fun word => ?_⟩
  rw [lane,lane,←Nat.shiftRight_add,eq,Nat.mul_add,Nat.mul_comm _ 6]

-- A two-column, six-row well. The low is inherited, not reset at
-- entry. At 8.5G the 6- and 7-beat endpoints are .03 and .88. A
-- real cut at beat six makes the final probe a forced lock.
def well : World := ⟨[63,63,63,63,0,0,63,63,63,63],none,false,⟨2,10,0,41,true,true,false⟩⟩

def launch : State :=
  ⟨⟨Pose.make .o 3 5,frac 3293 100,coord (-1),.plain,15,30,31,0⟩,
    0,frac 17 2,false,true,0,false,false⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem uncut :
    let six := gravity well launch 5
    let seven := gravity well launch 6
    Segment well launch.body seven.body (distance well launch 6) (7*17) 7 ∧
    gap well launch.body = 6 ∧ cell launch.body = 930000 ∧
    six.done = false ∧ gap well six.body = 0 ∧ cell six.body = 30000 ∧
    seven.done = false ∧ gap well seven.body = 0 ∧ cell seven.body = 880000 ∧
    (gravity well six 0).locked ∧ extensions 120 17 1 7 = [7,6] := by
  have grid : Grid launch.body := by unfold Grid;decide
  have valid : Reach.Valid well launch.body := Reach.restored (by decide) (by decide)
  have single := OrbitEntry.aligned (TurnTravel.regular_active valid.free (interior_regular _ grid.inside))
  have bounds : Speed launch.gravity 17 1 := ⟨by decide,by decide,by decide,by decide⟩
  refine ⟨segment (d:=6) valid single (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl grid) bounds (by decide) (by decide),?_⟩
  decide

end FirstLock.CreditGrid
