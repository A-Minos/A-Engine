import Dominance

/- Whole steps used by instant shifts and by a gravity segment with
   excess distance. Keep the record low distinct from the pose height:
   downward kicks change only the latter. -/
namespace FirstLock.TurnMask
open Scalar Dominance

def Good (b : Body) := Window b.y b.pose.row

theorem Good.kick {b : Body} (h : Good b) : b.lowerKick = false := by
  simp only [Body.lowerKick,(Window.cell h).2.2,Bool.false_and]

def Fresh (c : Body) := c.resets = 0 ∧ c.turns = 0

-- Until saturation, every local turn also costs a reset. After saturation
-- the only way back into the unspent range clears both counts together.
def excess (b : Body) := if b.resets.val < 15 then b.turns.val - b.resets.val else 0

theorem Fresh.excess_eq {b : Body} (h : Fresh b) : excess b = 0 := by
  simp [excess,h.1,h.2]

def Below (b c : Body) :=
  signed c.pose.y < signed b.pose.y ∧ signed c.pose.y < signed b.low

-- Keep the 0.5 rounding bias and both binary64 errors below 0.51
-- millionths. The phase-limited last cut also needs this upper bound.
theorem quantized (x : Scalar) (r : Int) (hr : -199 ≤ r ∧ r < 200) (cell : x.floor = r) :
    let m := (x*1000000+frac 1 2).floor
    r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧ 100*m*scale ≤ 100000000*x.units+51*scale := by
  change x.units/(scale:Int) = r at cell
  have mul := precision (x.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,Nat.reducePow] at cell ⊢;omega)
  change _ ≤ (x*1000000).units * _ ∧ (x*1000000).units * _ ≤ _ at mul
  rw [million] at mul
  have half : (frac 1 2).units = (↑(2^1073:Nat):Int) := by decide
  have add := precision ((x*1000000).units+(frac 1 2).units) 1 (by decide)
    (by simp only [quantum,scale,Nat.reducePow] at cell mul half ⊢;omega)
  change _ ≤ (x*1000000+frac 1 2).units * _ ∧ (x*1000000+frac 1 2).units * _ ≤ _ at add
  let m := (x*1000000+frac 1 2).units/(scale:Int)
  change r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧ 100*m*scale ≤ 100000000*x.units+51*scale
  simp only [m,quantum,scale,Nat.reducePow] at cell mul add half ⊢;omega

-- At the looser regular margin a rounded full step need not be assumed
-- to cross *exactly* one row. It must nevertheless cross at least one.
private theorem quantize (y : Scalar) (r : Int) (hr : -199 ≤ r ∧ r < 200)
    (cell : (y+1).floor = r) : r*scale ≤ (advanceY y 1).units := by
  let m := ((y+1)*1000000+frac 1 2).floor
  have range : r*1000000 ≤ m ∧ m ≤ (r+1)*1000000 ∧ _ := quantized (y+1) r hr cell
  let z := int m / 1000000
  have band : r*scale ≤ z.units ∧ z.units ≤ (r+1)*scale := by
    change r*scale ≤ (round ((int m).units*scale) (1000000:Scalar).units.natAbs).units ∧
      (round ((int m).units*scale) (1000000:Scalar).units.natAbs).units ≤ (r+1)*scale
    rw [integral _ (by omega) (by omega),million,
      show (1000000*(scale:Int)).natAbs = 1000000*scale by decide]
    have h := round_interval (m*(scale:Int)*scale) (1000000*scale) (r*1048576)
      ((r+1)*1048576) (by decide)
    simp only [quantum,scale,Nat.reducePow] at h ⊢;omega
  change r*scale ≤ (if z.isInt then z+frac 1 1000000 else z).units
  split
  · have small : 0 ≤ (frac 1 1000000).units ∧ (frac 1 1000000).units ≤ (scale:Int) := by decide
    change r*scale ≤ (round (z.units+(frac 1 1000000).units) 1).units
    have h := round_interval (z.units+(frac 1 1000000).units) 1 (r*1048576)
      ((r+2)*1048576) (by decide)
    simp only [quantum,scale,Nat.reducePow] at h small band ⊢;omega
  · exact band.1

-- One or more new lows erase both local counters but never the timer.
structure Fall (b c : Body) : Prop where
  good : Good c
  down : signed c.pose.y ≤ signed b.pose.y
  timer : c.locking = b.locking
  counters : (c.turns = b.turns ∧ c.resets = b.resets ∧ c.low = b.low) ∨
    (Fresh c ∧ Below b c)

variable {b c e : Body} {w : World}

theorem Fall.excess_le (h : Fall b c) : excess c ≤ excess b := by
  rcases h.counters with ⟨turns,resets,_⟩|⟨fresh,_⟩
  · simp [excess,turns,resets]
  · rw [fresh.excess_eq];exact Nat.zero_le _

private theorem Fall.refl (h : Good b) : Fall b b :=
  ⟨h,Int.le_refl _,rfl,.inl ⟨rfl,rfl,rfl⟩⟩

private theorem Fall.trans (a : Fall b c) (h : Fall c e) : Fall b e := by
  refine ⟨h.good,Int.le_trans h.down a.down,h.timer.trans a.timer,?_⟩
  have one := a.down
  have two := h.down
  rcases a.counters with ⟨t,r,l⟩|⟨fresh,below⟩ <;>
    rcases h.counters with ⟨t',r',l'⟩|⟨fresh',below'⟩
  · exact .inl ⟨t'.trans t,r'.trans r,l'.trans l⟩
  · exact .inr ⟨fresh',by unfold Below at below' ⊢;rw [l] at below';omega⟩
  · exact .inr ⟨⟨r'.trans fresh.1,t'.trans fresh.2⟩,by unfold Below at *;omega⟩
  · exact .inr ⟨fresh',by unfold Below at *;omega⟩

private theorem full (h : Good b) (ok : fallStep w b 1 = some c) : Fall b c := by
  unfold fallStep at ok
  cases probe : fallMotion w b.pose b.y 1 with
  | none => rw [probe] at ok;cases ok
  | some pair =>
    obtain ⟨p,y⟩ := pair
    have band := fall_window _ _ _ _ _ _ h (by decide) (by decide) probe
    rw [probe] at ok
    have eq : b.recordFall p y = c := Option.some.inj ok
    have pos : y = advanceY b.y 1 ∧ p.piece = b.pose.piece := by
      simp only [fallMotion] at probe
      generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = check at probe
      split at probe
      · cases probe
      · cases probe;exact ⟨rfl,rfl⟩
    have lower : signed p.y < signed b.pose.y := by
      have raw := (Window.translate h (row_range _) 1 (by decide) (by decide)).cell.1
      rw [show int 1 = (1:Scalar) from rfl,Int.add_sub_cancel] at raw
      have bound : b.pose.row*scale ≤ y.units := by
        rw [pos.1];exact quantize b.y b.pose.row (row_range b.pose) raw
      have row := band.cell.1
      change y.units/(scale:Int) = p.row-1 at row
      simp only [Pose.row,pos.2,scale,Nat.reducePow] at bound row;omega
    rw [← eq];unfold Body.recordFall;split
    · rename_i low
      have crossed : signed p.y < signed b.low := by
        change (int (p.piece.origin-signed b.low)).units < y.units at low
        have lim := row_range {p with y:=b.low}
        simp only [Pose.row] at lim
        rw [integral _ (by omega) (by omega)] at low
        have row := band.cell.2.1
        change -((-y.units)/(scale:Int)) = p.row at row
        simp only [Pose.row,scale,Nat.reducePow] at low row;omega
      exact ⟨band,Int.le_of_lt lower,rfl,.inr ⟨⟨rfl,rfl⟩,lower,crossed⟩⟩
    · exact ⟨band,Int.le_of_lt lower,rfl,.inl ⟨rfl,rfl,rfl⟩⟩

theorem slam_history (w : World) (b : Body) (n : Nat) (h : Good b) : Fall b (slam w n b) := by
  induction n generalizing b with
  | zero => exact Fall.refl h
  | succ n ih =>
    rw [slam]
    cases ok : fallStep w b 1 with
    | none => exact Fall.refl h
    | some c =>
      have step := full h ok
      exact step.trans (ih c step.good)

theorem good_turn (h : Good b) (r : Rotation) (q : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (q,n)) : Good (b.turn w q n) := by
  let raw := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  have old : Window raw b.pose.row := by
    dsimp only [raw];split
    · rw [(Window.cell h).1]
      have bounds := row_range b.pose
      let a := {b with y:=int (b.pose.row-1)+frac 1 10}
      exact regular_window a (interior_regular a (kick_inside _ (by omega) (by omega)))
    · exact h
  let dy := signed b.pose.y - signed q.y
  have change : b.pose.row+dy = q.row := by
    simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok];omega
  have cast (c : Coord) : signed c = (c.val:Int)-128 := rfl
  have range : -300 ≤ dy ∧ dy ≤ 300 := by simp only [dy,cast];omega
  have next := old.translate (row_range _) dy range.1 range.2
  rw [change] at next
  simp only [Good,Body.turn,(after_delay _).1,(after_delay _).2.2,(Window.cell h).2.2,
    Bool.and_false,Bool.false_eq_true,if_false]
  exact next

-- The graph is enabled by a regular snapshot, not by rechecking the
-- tighter Rust margin at each later node.
private theorem descend_good (s : State) (h : Good s.body) (dt : Scalar) (forced : Bool)
    (n : Nat) (d : Scalar) :
    let b := (descend w dt forced n d s).body
    Good b ∧ excess b ≤ excess s.body := by
  induction n generalizing s d with
  | zero => exact ⟨h,Nat.le_refl _⟩
  | succ n ih =>
    rw [descend]
    split
    · exact ⟨h,Nat.le_refl _⟩
    · rename_i pos
      dsimp only
      let step := if d < 1 then d else 1
      have low : 0 < step := by
        dsimp only [step];split
        · exact Int.lt_of_not_ge pos
        · decide
      have high : step ≤ 1 := by
        dsimp only [step];split
        · rename_i lt;exact Int.le_of_lt lt
        · exact Int.le_refl _
      cases motion : fallMotion w s.body.pose s.body.y step with
      | none =>
        simp only [fallStep,show (if d < 1 then d else 1) = step from rfl,motion,Option.map]
        split
        · have fall := slam_history w {s.body with locking:=s.body.locking+dt} 41 h
          exact ⟨fall.good,fall.excess_le⟩
        · exact ⟨h,Nat.le_refl _⟩
      | some pair =>
        obtain ⟨p,y⟩ := pair
        have inside := fall_window _ _ _ _ _ _ h low high motion
        have cover : Good (s.body.recordFall p y) := by unfold Body.recordFall;split <;> exact inside
        have step_ok : fallStep w s.body step = some (s.body.recordFall p y) := by
          simp only [fallStep,motion,Option.map]
        rw [step_ok]
        dsimp only
        have count : excess (s.body.recordFall p y) ≤ excess s.body := by
          unfold Body.recordFall;split
          · exact Nat.zero_le _
          · exact Nat.le_refl _
        let next := {s with body:=Timed.erased s.body (s.body.recordFall p y)}
        have keep : Good next.body ∧ excess next.body ≤ excess s.body := by
          dsimp only [next,Timed.erased];split <;> exact ⟨cover,count⟩
        obtain ⟨band,bound⟩ := ih next keep.1 (d-step)
        exact ⟨band,Nat.le_trans bound keep.2⟩

theorem good_wait (s : State) (h : Good s.body) (w : World) (d : Fin 10) :
    Good (gravity w s d).body ∧ excess (gravity w s d).body ≤ excess s.body := by
  unfold gravity;split
  · exact ⟨h,Nat.le_refl _⟩
  · dsimp only
    split
    · dsimp only;apply descend_good;exact h
    · apply descend_good;exact h

-- The selector in Turns::allows tests expiring first. Applicability is
-- intentionally not a partition. A free label promises no constraint;
-- a spent label remains applicable even if a timer test also succeeds.
inductive Lane where
  | free | spent | expiring
  deriving DecidableEq

def minimum := frac 1 10 - frac 1 (2^52)

def Lane.fits : Lane → Body → Prop
  | .free, _ => True
  | .spent, b => 15 ≤ b.resets.val
  | .expiring, b => 14 ≤ b.resets.val ∧ b.locking + minimum > 30

def select (b : Body) :=
  if b.resets.val+1 ≥ 15 ∧ b.locking + minimum > 30 then Lane.expiring
  else if b.resets.val ≥ 15 then Lane.spent else Lane.free

theorem selected (b : Body) : (select b).fits b := by
  unfold select;split
  · rename_i h;exact ⟨by omega,h.2⟩
  · split
    · assumption
    · trivial

-- Both the final turn mask and the pressure table use the shortest
-- possible interval between two independently rounded endpoints.
theorem expires (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0)
    (late : s.body.locking + minimum > 30) : s.body.locking + duration s d > 30 := by
  have grid : ∀ i j : Fin 10, minimum.units ≤
      (frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50).units := by decide
  have elapsed : minimum.units ≤ (duration s d).units := by
    let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
    have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
    have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
      dsimp only [endTick,i];omega
    rw [duration];dsimp only;rw [diff,stamp];exact grid i d
  have pos : 0 ≤ s.body.locking.units+minimum.units := by
    apply Int.not_lt.mp;intro neg
    change (30:Scalar).units < (round (s.body.locking.units+minimum.units) 1).units at late
    rw [round_value,if_pos neg] at late
    have : 0 < (30:Scalar).units := by decide
    omega
  exact Int.lt_of_lt_of_le late (round_le pos (Int.add_le_add_left elapsed _) (by decide))

-- A positive blocked probe is different from exhausting distance on
-- support. Save the body at the blocked probe, before lock() and its slam.
def impact (w : World) : Nat → Scalar → Body → Option Body
  | 0,_,_ => none
  | n+1,d,b =>
    if d ≤ 0 then none else
    let step := if d < 1 then d else 1
    match fallStep w b step with
    | none => some b
    | some c => impact w n (d-step) (Timed.erased b c)

private theorem impact_history (s : State) (h : Good s.body) (n : Nat) (d : Scalar)
    (hit : impact w n d s.body = some c) (dt : Scalar) (forced : Bool)
    (live : (descend w dt forced n d s).locked = false) :
    Fall s.body c ∧ ¬ c.locking + dt > 30 ∧ forced = false ∧ c.resets.val < 15 := by
  induction n generalizing s d with
  | zero => cases hit
  | succ n ih =>
    rw [impact] at hit
    rw [descend] at live
    by_cases z : d ≤ 0
    · rw [if_pos z] at hit;cases hit
    rw [if_neg z] at hit live
    dsimp only at hit live
    cases step : fallStep w s.body (if d < 1 then d else 1) with
    | none =>
      rw [step] at hit live
      have same : s.body = c := Option.some.inj hit
      subst c
      dsimp only at live;split at live
      · cases live
      · rename_i stay
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true] at stay
        exact ⟨Fall.refl h,stay.1.1,stay.1.2,by omega⟩
    | some x =>
      rw [step] at hit live
      by_cases short : d < 1
      · have stop : d-d ≤ 0 := by
          change (round (d.units-d.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        rw [if_pos short] at hit
        cases n <;> simp [impact,stop] at hit
      · rw [if_neg short] at step hit live
        have path := full h step
        have keep : Fall s.body (Timed.erased s.body x) := by
          unfold Timed.erased;split
          · exact path
          · exact ⟨path.good,path.down,path.timer,path.counters⟩
        let next := {s with body:=Timed.erased s.body x}
        obtain ⟨last,open'⟩ := ih next keep.good (d-1) hit live
        exact ⟨keep.trans last,open'⟩

def forced (w : World) (s : State) :=
  decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose

def contact (w : World) (s : State) :=
  impact w 41 (fallDistance w s (duration s 0) (forced w s)) s.body

-- On contact with excess, expiring cannot continue *even past a new
-- low*. Spent can continue only after falling below the record. In either
-- case a natural lock is still allowed if its own key is the requested one.
theorem live_contact (s : State) (h : Good s.body) (aligned : s.now.val%5 = 0)
    (on : s.done = false) (cut : legalCut s 0)
    (hit : contact w s = some c) (live : (gravity w s 0).locked = false) :
    ¬ Lane.expiring.fits s.body ∧ (Lane.spent.fits s.body → Below s.body c) := by
  let next := {s with now:=Fin.ofNat' (endTick s 0) (by decide), safe:=cap 7 (s.safe.val-1)}
  let f := forced w s
  let d := fallDistance w s (duration s 0) f
  have alive : (descend w (duration s 0) f 41 d next).locked = false := by
    simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false] at live
    split at live <;> exact live
  obtain ⟨path,ok,_,low⟩ := impact_history (w:=w) next h 41 d hit _ _ alive
  constructor
  · rintro ⟨_,late⟩
    rw [path.timer] at ok
    exact ok (expires s 0 aligned late)
  · intro spent
    rcases path.counters with ⟨_,same,_⟩|⟨_,lower⟩
    · rw [same] at low
      exact False.elim (Nat.not_lt_of_le spent low)
    · exact lower

-- Zero clearance and exhausted resets override even zero gravity. A
-- later turn on support is impossible; only the contact itself can score.
theorem grounded_spent (s : State) (h : Good s.body) (aligned : s.now.val%5 = 0)
    (on : s.done = false) (cut : legalCut s 0) (spent : Lane.spent.fits s.body)
    (ground : grounded w.board s.body.pose) : (gravity w s 0).locked = true := by
  have high : forced w s = true := by
    exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true spent,ground⟩
  have hit : contact w s = some s.body := by
    rw [contact,high,impact,if_neg (forced_positive w s 0)]
    dsimp only;rw [supported w s.body h ground]
  cases live : (gravity w s 0).locked
  · have low := (live_contact s h aligned on cut hit live).2 spent
    exact False.elim (Int.lt_irrefl _ low.1)
  · rfl

end FirstLock.TurnMask
