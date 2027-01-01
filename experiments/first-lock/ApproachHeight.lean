import RouteRows

/- Count the first whole probe and the last fractional probe separately.
   All whole probes in between stay on a fixed microcell lattice. Thus
   rounding cost is per segment, not proportional to the drop height. -/
namespace FirstLock.Approach
open Scalar Micro Dominance TurnTravel Agenda

private def Normal (y : Scalar) := ∃ m : Int, -200000000 ≤ m ∧ m ≤ 200000000 ∧
  m%1000000 ≠ 0 ∧ Near y m

variable {w : World} {s : State} {b c : Body} {d : Scalar}

private theorem size (h : Active w b) : b.y.units.natAbs ≤ 64*scale := by
  have free := clear_y _ _ h.1
  have span := h.good
  simp only [TurnMask.Good,Dominance.Window,Pose.row,Kind.origin,scale,Nat.reducePow] at span ⊢
  split at span <;> omega

private theorem normalize (h : Active w b) (pos : 0 < d) (small : d ≤ 1) :
    Normal (advanceY b.y d) ∧ (advanceY b.y d).units ≤ b.y.units + d.units + 106000*(fine:Int) ∧
    (d = 1 → (advanceY b.y d).ceil ≤ b.pose.row+1 →
      (advanceY b.y d).units ≤ b.y.units + d.units + 70000*(fine:Int)) := by
  let x := b.y+d
  have bounds := size h
  change (0:Scalar).units < d.units at pos
  change d.units ≤ (1:Scalar).units at small
  rw [unit_zero] at pos;rw [unit_one] at small
  have fit := accurate (b.y.units+d.units) 1 (by decide)
    (by simp only [scale,Nat.reducePow] at bounds small ⊢;omega)
  change _ ≤ x.units*1 ∧ x.units*1 ≤ _ at fit
  have cell : -199 ≤ x.floor ∧ x.floor < 200 := by
    change -199 ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) < 200
    simp only [scale,fine,Nat.reducePow] at bounds small fit ⊢;omega
  let m := (x*1000000+frac 1 2).floor
  have order : x.floor*1000000 ≤ m ∧ m ≤ (x.floor+1)*1000000 ∧
      100*m*scale ≤ 100000000*x.units+51*scale := TurnMask.quantized x x.floor cell rfl
  let r := m/1000000+1
  let i := m%1000000
  have span : -200 ≤ r ∧ r ≤ 201 ∧ 0 ≤ i ∧ i < 1000000 := by dsimp only [r,i];omega
  have scaleBack := Near.unscale r i span.1 span.2.1 span.2.2.1 span.2.2.2
  rw [show (r-1)*1000000+i = m by dsimp only [r,i];omega] at scaleBack
  let k := (r-1)*1000000+max 1 i
  have close : Near (advanceY b.y d) k := scaleBack
  have ok : -200000000 ≤ k ∧ k ≤ 200000000 ∧ k%1000000 ≠ 0 ∧ k ≤ m+1 := by
    dsimp only [k,r,i]
    have room : -65 ≤ x.floor ∧ x.floor ≤ 66 := by
      change -65 ≤ x.units/(scale:Int) ∧ x.units/(scale:Int) ≤ 66
      simp only [scale,fine,Nat.reducePow] at bounds small fit ⊢;omega
    omega
  have upper := close.tight.2
  refine ⟨⟨k,ok.1,ok.2.1,ok.2.2.1,close⟩,?_,?_⟩
  · simp only [scale,fine,pad,Nat.reducePow,if_false,Bool.false_eq_true] at fit order upper ⊢;omega
  intro full row
  by_cases whole : i = 0
  · have eq : k = (r-1)*1000000+1 := by dsimp only [k];omega
    rw [eq] at close upper
    rw [(close.inside (by decide) (by decide)).cell.2.1] at row
    -- The first full probe may gain the entire one-microcell nudge.
    have lower := h.good.1
    rw [full,unit_one]
    rw [full] at upper
    simp only [scale,fine,pad,Nat.reducePow,if_false,Bool.false_eq_true] at lower upper ⊢;omega
  · have val : k = m := by dsimp only [k,r,i] at whole ⊢;omega
    rw [val] at upper
    simp only [scale,fine,pad,Nat.reducePow,if_false,Bool.false_eq_true] at fit order upper ⊢;omega

private theorem whole (normal : Normal b.y) :
    (advanceY b.y 1).units ≤ b.y.units + (1:Scalar).units + 2*(fine:Int) := by
  obtain ⟨m,lo,hi,non,near⟩ := normal
  have step : Step 1 1000000 1000000 41000000 := by decide
  obtain ⟨k,a,z,eq⟩ := near.quantize (by omega) (by omega) step
  have bound := near.tight.1
  let r := m/1000000+2
  let i := m%1000000
  have span : -200 ≤ r ∧ r ≤ 201 ∧ 1 ≤ i ∧ i < 1000000 := by dsimp only [r,i];omega
  have result := Near.unscale r i span.1 span.2.1 (by omega) span.2.2.2
  rw [show max 1 i = i by omega,show (r-1)*1000000+i = m+k by dsimp only [r,i];omega,← eq] at result
  have endNear : Near (advanceY b.y 1) (m+k) := by rw [← eq];exact result
  have upper := endNear.tight.2
  simp only [unit_one,scale,fine,pad,Nat.reducePow,if_false,Bool.false_eq_true] at bound upper ⊢;omega

private theorem raw (e : fallStep w b d = some c) : c.y = advanceY b.y d := by
  simp only [fallStep,fallMotion] at e
  generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = probe at e
  generalize advanceY b.y d = y at e ⊢
  split at e
  · cases e
  · have eq : b.recordFall (b.pose.project y) y = c := Option.some.inj e
    rw [← eq];unfold Body.recordFall;split <;> rfl

private theorem rest (v : Active w s.body) (floor : grounded w.board s.body.pose)
    (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar) :
    (descend w dt forced n d s).body.y = s.body.y := by
  cases n with
  | zero => rfl
  | succ n =>
    let b := {s.body with locking:=s.body.locking+dt}
    have eq : slam w 41 b = b := by rw [slam,supported w b v.good floor]
    rw [descend];split
    · rfl
    · dsimp only;rw [supported w s.body v.good floor];dsimp only;split
      · simp only [lock,eq]
      · rfl

theorem segment_height (v : Active w s.body) (dt : Scalar) (forced : Bool) (n : Nat)
    (d : Scalar) (upper : d.units ≤ 128*(scale:Int)) (error : Int)
    (allow : error = 176000 ∨ (error = 106000 ∧ Normal s.body.y)) :
    (descend w dt forced n d s).body.y.units ≤
      s.body.y.units + max 0 d.units + (error+3*n)*fine := by
  induction n generalizing s d error with
  | zero =>
    change s.body.y.units ≤ _
    simp only [fine,Nat.reducePow] at *;omega
  | succ n ih =>
    by_cases stopped : d ≤ 0
    · rw [descend,if_pos stopped]
      simp only [fine,Nat.reducePow];omega
    cases floor : grounded w.board s.body.pose with
    | true => rw [rest v floor];simp only [fine,Nat.reducePow];omega
    | false =>
      rw [descend,if_neg stopped];dsimp only
      by_cases short : d < 1
      · have p : 0 < d := Int.lt_of_not_ge stopped
        obtain ⟨c,hit,_⟩ := clear_step v floor d p (Int.le_of_lt short)
        have small := (normalize v p (Int.le_of_lt short)).2.1
        rw [if_pos short,hit]
        let next := {s with body:=Timed.erased s.body c}
        have zero : d-d ≤ 0 := by
          change (round (d.units-d.units) 1).units ≤ (0:Scalar).units;rw [Int.sub_self];decide
        have endAt : descend w dt forced n (d-d) next = next := by
          cases n with
          | zero => rfl
          | succ n => rw [descend,if_pos zero]
        have height : next.body.y = advanceY s.body.y d := by
          dsimp only [next,Timed.erased];split <;> exact raw (c:=c) hit
        change (descend w dt forced n (d-d) next).body.y.units ≤ _
        rw [endAt,height];simp only [fine,Nat.reducePow] at small ⊢;omega
      · obtain ⟨c,hit,valid,_,whereTo⟩ := clear_step v floor 1 (by decide) (by decide)
        obtain ⟨normal,_,limit⟩ := normalize v (d:=1) (by decide) (by decide)
        have small := limit rfl (by
          rw [← raw hit,(Dominance.Window.cell valid.good).2.1]
          rcases whereTo with ⟨bad,_⟩|⟨moved,_⟩
          · exact False.elim (bad rfl)
          · rw [moved,(row_below s.body.pose (clear_y _ _ v.1).1).1];omega)
        let next := {s with body:=Timed.erased s.body c}
        have post : Active w next.body := by dsimp only [next,Timed.erased];split <;> exact valid
        have height : next.body.y = advanceY s.body.y 1 := by
          dsimp only [next,Timed.erased];split <;> exact raw (c:=c) hit
        change ¬d.units < (1:Scalar).units at short
        have gap := accurate (d.units-(1:Scalar).units) 1 (by decide)
          (by rw [unit_one] at short ⊢;simp only [scale,Nat.reducePow] at upper short ⊢;omega)
        change _ ≤ (d-1).units*1 ∧ (d-1).units*1 ≤ _ at gap
        have room : (d-1).units ≤ 128*(scale:Int) := by
          simp only [unit_one,scale,fine,Nat.reducePow] at upper gap ⊢;omega
        have tail := ih post _ room 106000 (.inr ⟨rfl,by rw [height];exact normal⟩)
        rw [height] at tail
        rw [if_neg (show ¬d < 1 from short),hit]
        change (descend w dt forced n (d-1) next).body.y.units ≤ _
        rcases allow with rfl|⟨rfl,grid⟩
        · simp only [fine,Nat.reducePow] at tail small gap ⊢;omega
        · have tight := whole (b:=s.body) grid
          simp only [fine,Nat.reducePow] at tail tight gap ⊢;omega

-- With no surplus local turns, immunity precedes acceleration and
-- survives every new low. Until then, a kick may still restore .1.
def Coupled (b : Body) := 30 < b.total.val ∨ b.turns.val ≤ b.total.val

instance (b : Body) : Decidable (Coupled b) := by unfold Coupled;infer_instance

-- In the tight budget the first reset is credited at departure. Any
-- subsequent reset is paid for by the preceding unaccelerated wait.
private def ceiling (x : Scalar) := -((-x.units)/(fine:Int))
private def floorCap (r : Int) := (r-1)*68719476736+6871947674
private def effective (tight : Bool) (steps : Nat) (b : Body) :=
  if 0 < steps then
    if tight then
      (if 30 < b.total.val then ceiling b.y else max (ceiling b.y) (floorCap b.pose.row))*fine
    else (max (ceiling b.y) (floorCap b.pose.row)-6871947674)*fine
  else b.y.units

variable {tight : Bool}

private theorem effective_upper (h : Active w b) (tight : Bool) (steps : Nat) :
    effective tight steps b ≤ b.y.units+fine ∨
      tight ∧ b.total.val ≤ 30 ∧ effective tight steps b ≤ floorCap b.pose.row*fine := by
  have lower := h.good.1
  cases tight <;> simp only [effective,ceiling,floorCap,fine,scale,Nat.reducePow,if_true,if_false,
    Bool.false_eq_true,true_and,false_and,or_false] at lower ⊢ <;>
    split <;> first | omega | split <;> omega

private theorem effective_lower (tight : Bool) (steps : Nat) (b : Body) :
    b.y.units ≤ effective tight steps b + (if tight then 0 else 6871947674)*(fine:Int) := by
  cases tight <;> simp only [effective,ceiling,fine,Nat.reducePow,if_true,if_false,Bool.false_eq_true] <;>
    split <;> first | omega | split <;> omega

private theorem shift (x : Scalar) (r i : Int) (bound : x.units.natAbs ≤ 64*scale)
    (range : -300 ≤ i ∧ i ≤ 300) (upper : x.units ≤ r*fine) :
    ceiling (x+int i) ≤ r+i*68719476736 := by
  change ceiling (round (x.units+(int i).units) 1) ≤ _
  rw [integral _ (by omega) (by omega)]
  have fit := round_lattice 1038 (by decide) (x.units+i*scale) 1 (-400*68719476736)
    (r+i*68719476736) (by decide)
  simp only [ceiling,fine,scale,Nat.reducePow] at upper fit bound ⊢;omega

private def credit (tight : Bool) (b : Body) := effective tight 1 b - (b.pose.row-1)*scale

private theorem turn (h : Active w s.body) (r : Rotation) (mode : tight → Coupled s.body) :
    credit tight (rotate w s r).body ≤ credit tight s.body ∧
      (tight → Coupled (rotate w s r).body) := by
  simp only [rotate,h.good.kick];split
  · exact ⟨Int.le_refl _,mode⟩
  · rename_i p n ok
    let dy := signed s.body.pose.y - signed p.y
    let raw := if n > 1 && s.body.total.val ≤ 30 then int s.body.y.floor+frac 1 10 else s.body.y
    have pos : (s.body.turn w p n).pose = p := (after_delay _).1
    have y : (s.body.turn w p n).y = raw+int dy := by
      simp only [Body.turn,(after_delay _).2.2,(Dominance.Window.cell h.good).2.2,
        Bool.and_false,Bool.false_eq_true,if_false]
    have kind := kind_turn _ _ _ _ _ ok
    have total (b : Body) : b.resetDelay.total = b.total := by unfold Body.resetDelay;split <;> rfl
    have turns (b : Body) : b.resetDelay.turns = b.turns := by unfold Body.resetDelay;split <;> rfl
    have range : -300 ≤ dy ∧ dy ≤ 300 := by
      simp only [dy,show ∀ i : Coord, signed i = (i.val:Int)-128 from fun _ => rfl];omega
    have order : p.row = s.body.pose.row+dy := by simp only [dy,Pose.row,kind];omega
    have bound : ceiling (raw+int dy) ≤ max (ceiling s.body.y) (floorCap s.body.pose.row) + dy*68719476736 := by
      dsimp only [raw];split
      · rw [(Dominance.Window.cell h.good).1]
        let a := s.body.pose.row-1
        have aRange : -100 ≤ a ∧ a ≤ 100 := by
          have := clear_y _ _ h.1
          dsimp only [a,Pose.row,Kind.origin];split <;> omega
        have e : int a+frac 1 10 = frac 1 10+int a := by
          change round (_+_) 1 = round (_+_) 1;rw [Int.add_comm]
        have start := shift (frac 1 10) 6871947674 a (by decide) (by omega) (by decide)
        rw [← e] at start
        have tight : (int a+frac 1 10).units ≤ floorCap s.body.pose.row*fine := by
          simp only [a,ceiling,floorCap,fine,Nat.reducePow] at start ⊢;omega
        have room : (int a+frac 1 10).units.natAbs ≤ 64*scale := by
          have span := clear_y _ _ h.1
          have rows : -2 ≤ s.body.pose.row ∧ s.body.pose.row ≤ 41 := by
            dsimp only [Pose.row,Kind.origin];split <;> omega
          have fit := kick_inside s.body.pose.row (by omega) (by omega)
          have lo := fit.lo
          have hi := fit.hi
          simp only [a,scale,Nat.reducePow] at lo hi ⊢;omega
        have moved := shift (int a+frac 1 10) _ dy room range tight
        dsimp only [a] at moved;omega
      · have moved := shift s.body.y (ceiling s.body.y) dy (size h) range
          (by simp only [ceiling,fine,Nat.reducePow];omega)
        omega
    constructor
    · cases tight with
      | false =>
        simp only [credit,effective,pos,y,if_pos (by decide : 0 < 1),scale,Nat.reducePow,
          Bool.false_eq_true,if_false]
        simp only [floorCap,order,fine,Nat.reducePow] at bound ⊢;omega
      | true =>
        by_cases spent : 30 < s.body.total.val
        · have kept : raw = s.body.y := by simp [raw,decide_eq_false (Nat.not_le.mpr spent)]
          have moved := shift s.body.y (ceiling s.body.y) dy (size h) range
            (by simp only [ceiling,fine,Nat.reducePow];omega)
          have paid : 30 < (s.body.turn w p n).total.val := by
            simp only [Body.turn,total,cap];omega
          simp only [credit,effective,pos,y,kept,order,if_pos (by decide : 0 < 1),
            if_pos paid,if_pos spent,if_true,fine,scale,Nat.reducePow];omega
        · simp only [credit,effective,pos,y,if_pos (by decide : 0 < 1),if_neg spent,
            if_true,order,floorCap,fine,scale,Nat.reducePow] at bound ⊢
          split <;> omega
    · intro yes
      have eq := mode yes
      unfold Coupled at eq ⊢
      simp only [Body.turn,total,turns,cap];omega

private theorem side (dx : Int) (still : w.instant s = false) (mode : tight → Coupled s.body) :
    credit tight (FirstLock.shift w s dx).body ≤ credit tight s.body ∧
      (tight → Coupled (FirstLock.shift w s dx).body) := by
  simp only [FirstLock.shift,still,Bool.false_eq_true,if_false];split
  · exact ⟨Int.le_refl _,mode⟩
  · constructor
    · unfold Body.resetDelay
      split <;> simp only [credit,effective,Body.moved,row_side,Int.le_refl]
    · unfold Body.resetDelay;split <;> exact mode

private theorem kind_step (hit : fallStep w b d = some c) :
    c.pose.piece = b.pose.piece ∧ c.total = b.total ∧ c.turns.val ≤ b.turns.val := by
  simp only [fallStep,fallMotion] at hit
  generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = probe at hit
  generalize advanceY b.y d = y at hit
  split at hit
  · cases hit
  · have eq : b.recordFall (b.pose.project y) y = c := Option.some.inj hit
    rw [← eq];unfold Body.recordFall;split
    · exact ⟨rfl,rfl,Nat.zero_le _⟩
    · exact ⟨rfl,rfl,Nat.le_refl _⟩

private theorem kind_slam (w : World) (n : Nat) (b : Body) :
    (slam w n b).pose.piece = b.pose.piece ∧ (slam w n b).total = b.total ∧
    (slam w n b).turns.val ≤ b.turns.val := by
  induction n generalizing b with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [slam];cases hit : fallStep w b 1 with
    | none => exact ⟨rfl,rfl,Nat.le_refl _⟩
    | some c =>
      obtain ⟨piece,total,turns⟩ := kind_step hit
      exact ⟨(ih c).1.trans piece,(ih c).2.1.trans total,Nat.le_trans (ih c).2.2 turns⟩

private theorem kind_descend (w : World) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) (s : State) :
    (descend w dt force n d s).body.pose.piece = s.body.pose.piece ∧
    (descend w dt force n d s).body.total = s.body.total ∧
    (descend w dt force n d s).body.turns.val ≤ s.body.turns.val := by
  induction n generalizing d s with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [descend];split
    · exact ⟨rfl,rfl,Nat.le_refl _⟩
    · dsimp only
      cases hit : fallStep w s.body (if d < 1 then d else 1) with
      | none =>
        dsimp only;split
        · exact kind_slam w 41 {s.body with locking:=s.body.locking+dt}
        · exact ⟨rfl,rfl,Nat.le_refl _⟩
      | some c =>
        dsimp only
        obtain ⟨piece,total,turns⟩ := kind_step hit
        rw [(ih ..).1,(ih ..).2.1]
        refine ⟨?_,?_,Nat.le_trans (ih ..).2.2 ?_⟩
        all_goals split <;> assumption

-- An independently checkable per-segment bound. It uses the real
-- fallDistance and retains 2.8 of the profile's 3 spare microcells.
-- A forced fall on support needs no distance bound. 128 covers all
-- ten beats at ten cells each plus the maximum 16.5 cells of boost.
def Fits (soft n boost : Nat) (d : Scalar) :=
  d.units ≤ 128*(scale:Int) ∧
  10000000*max 0 d.units + 28*scale ≤ 10*((n:Int)*(soft+(boost:Int)*50000))*scale

theorem Fits.mono {soft n x y : Nat} (h : Fits soft n x d) (le : x ≤ y) : Fits soft n y d := by
  refine ⟨h.1,Int.le_trans h.2 ?_⟩
  apply Int.mul_le_mul_of_nonneg_right _ (by decide)
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  omega

def bonus (tight : Bool) : Nat := if tight then 1650000 else 1750000

def price (soft : Nat) (tight : Bool) : Int := (soft+(bonus tight:Int))*(scale:Int)

structure Reach (w : World) (inside : State → Bool) (soft : Nat) : Prop where
  travel : ∀ s, inside s → grounded w.board s.body.pose = false → ∀ d, legalCut s d →
    Fits soft (d.val+1) (TurnTravel.boost s) (fallDistance w s (duration s d) false)

variable {inside : State → Bool} {one : Bool} {soft : Nat} {u : Agenda.Window} {g : Suffix.Stage}

private theorem wait_height (ctx : Reach w inside soft) (v : Active w s.body)
    (mem : inside s) (d : Fin 10) (live : s.done = false) (legal : legalCut s d)
    (i j : Nat) (mode : tight → Coupled s.body) :
    let q := gravity w s d
    1000000*effective tight j q.body ≤ 1000000*effective tight i s.body + ((d.val:Int)+1)*price soft tight ∧
      q.body.pose.piece = s.body.pose.piece ∧ (tight → Coupled q.body) := by
  let dt := duration s d
  let force := s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let next := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let q := gravity w s d
  have pos : q.body = (descend w dt force 41 (fallDistance w s dt force) next).body := by
    simp only [q,gravity,live,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> rfl
  have data : q.body.pose.piece = s.body.pose.piece ∧ q.body.total = s.body.total ∧
      q.body.turns.val ≤ s.body.turns.val := by rw [pos];exact kind_descend ..
  have after (ok : tight) : Coupled q.body := by
    have before := mode ok
    unfold Coupled at before ⊢;omega
  refine ⟨?_,data.1,after⟩
  have active : Active w q.body := (path w s [.wait d] v).1
  have final := effective_upper active tight j
  have start := effective_lower tight i s.body
  have floor : floorCap q.body.pose.row*fine ≤ q.body.y.units+6871947674*(fine:Int) := by
    have lower := active.good.1
    simp only [floorCap,scale,fine,Nat.reducePow] at lower ⊢;omega
  change 1000000*effective tight j q.body ≤ _
  cases ground : grounded w.board s.body.pose with
  | true =>
    have eq : q.body.y = s.body.y := by rw [pos];exact rest (s:=next) v ground _ _ _ _
    rw [eq] at final floor
    have nonneg : (d.val:Int)*price soft tight ≥ 0 := Int.mul_nonneg (Int.ofNat_nonneg _)
      (by unfold price;exact Int.mul_nonneg (by omega) (by decide))
    rw [Int.add_mul,Int.one_mul]
    cases tight <;> simp only [price,bonus,scale,fine,Nat.reducePow,if_true,if_false,Bool.false_eq_true]
      at final start nonneg floor ⊢ <;> omega
  | false =>
    have off : force = false := by simp [force,ground]
    obtain ⟨upper,budget⟩ := (ctx.travel s mem ground d legal).mono
      (show TurnTravel.boost s ≤ 33 by unfold TurnTravel.boost;omega)
    have height : q.body.y.units ≤ s.body.y.units+max 0 (fallDistance w s dt false).units+
        (176000+3*(41:Int))*fine := by
      rw [pos,off];exact segment_height (s:=next) v dt false 41 _ upper 176000 (.inl rfl)
    rcases final with kept|⟨fresh,unspent,reset⟩
    · cases tight <;> simp only [dt,price,bonus,if_true,if_false,Bool.false_eq_true,
        Int.ofNat_add,Int.ofNat_one,Int.mul_add,Int.add_mul,← Int.mul_assoc,
        scale,fine,Nat.reducePow] at budget kept start height ⊢ <;>
        rw [Int.mul_assoc 10 (d.val:Int) (soft:Int)] at budget <;> omega
    · -- A segment ending with kick privilege never used rotation boost.
      have eligible := mode fresh
      have zero : TurnTravel.boost s = 0 := by
        unfold TurnTravel.boost;unfold Coupled at eligible;omega
      have base := (ctx.travel s mem ground d legal).2
      rw [zero] at base
      simp only [dt,price,bonus,fresh,if_true,Int.ofNat_add,Int.ofNat_one,Int.mul_add,
        Int.add_mul,← Int.mul_assoc,scale,fine,Nat.reducePow] at base reset floor start height ⊢
      rw [Int.mul_assoc 10 (d.val:Int) (soft:Int)] at base
      omega

private theorem press_height (v : Active w s.body) (live : s.done = false) (safe : 0 < s.safe.val)
    (still : w.instant s = false) (key : Key) (same : (press w s key).held = s.held) :
    (tight → Coupled s.body) →
    credit tight (press w s key).body ≤ credit tight s.body ∧
      (tight → Coupled (press w s key).body) := by
  intro mode
  simp only [press,live,Bool.false_eq_true,if_false] at same ⊢
  cases key with
  | left | right => exact side _ still mode
  | cw | ccw | half => exact turn v _ mode
  | soft => exact ⟨Int.le_refl _,mode⟩
  | drop => simp only [if_pos safe];exact ⟨Int.le_refl _,mode⟩
  | hold =>
    change (swap w s).held = s.held at same
    simp only [swap] at same ⊢;split
    · exact ⟨Int.le_refl _,mode⟩
    · rename_i unused;split
      · exact ⟨Int.le_refl _,mode⟩
      · rename_i p e;simp [unused,e] at same

private def owing (g : Suffix.Stage) (tight : Bool) (s : State) (rows : Int) :=
  rows*1000000*scale -
  1000000*(effective tight (g.steps s.target) s.body - (s.body.pose.row-1)*scale)

def debt (g : Suffix.Stage) (tight : Bool) (s : State) := owing g tight s (g.steps s.target)

-- The step-count label and an absolute height difference obey the same
-- accounting rule until a button can move the pose down for free.
private theorem credit_step (ctx : Reach u.world inside soft)
    (corridor : Corridor u inside one g) {a : Action} (mem : inside s) (v : Active u.world s.body)
    (high : 0 < g.steps s.target) (live : s.done = false) (safe : 0 < s.safe.val)
    (same : ((motion u.world).step s a).held = s.held) (mode : tight → Coupled s.body)
    {i j : Int} (cost : i ≤ j + fee s ((motion u.world).step s a) a) :
    let q := (motion u.world).step s a
    owing g tight s i ≤ owing g tight q j + ((here q:Int)-here s)*price soft tight ∧
      (tight → Coupled q.body) := by
  let q := (motion u.world).step s a
  have tag := (corridor.arc s mem v high live safe a same).steps
  change i ≤ j + fee s q a at cost
  have noop (eq : q = s) : owing g tight s i ≤ owing g tight q j + ((here q:Int)-here s)*price soft tight ∧
      (tight → Coupled q.body) := by
    rw [eq] at cost ⊢
    have le : i ≤ j := by cases a <;> simpa [fee] using cost
    exact ⟨by simp [owing,scale];omega,mode⟩
  cases a with
  | press key =>
    obtain ⟨fall,next⟩ := press_height v live safe (corridor.still s mem) key same mode
    refine ⟨?_,next⟩
    change credit tight q.body ≤ credit tight s.body at fall
    have stamp : here q = here s := by simp [q,here,motion,Motion.step,press_clock]
    change (g.steps s.target:Int) ≤ g.steps q.target + 0 at tag
    have positive : 0 < g.steps q.target := by omega
    change i ≤ j + 0 at cost
    change owing g tight s i ≤ owing g tight q j + ((here q:Int)-here s)*price soft tight
    rw [stamp,Int.sub_self,Int.zero_mul,Int.add_zero]
    simp only [owing,credit,effective,high,positive,if_pos (by decide : 0 < 1),if_true,
      scale,Nat.reducePow] at fall ⊢;omega
  | release key =>
    cases key <;> try exact noop rfl
    change i ≤ j + 0 at cost
    refine ⟨?_,by simpa [motion,Motion.step,live] using mode⟩
    simp [motion,Motion.step,live,here,owing,State.target,scale];omega
  | wait d =>
    cases legal : legalCut s d with
    | false => exact noop (by simp [q,motion,Motion.step,gravity,legal])
    | true =>
      have stamp : (here q:Int)-here s = (d.val:Int)+1 := by
        simp only [q,here,motion,Motion.step,gravity_clock _ _ _ live legal,endTick];omega
      obtain ⟨step,kind,next⟩ := wait_height ctx v mem d live legal (g.steps s.target) (g.steps q.target) mode
      refine ⟨?_,next⟩
      change 1000000*effective tight (g.steps q.target) q.body ≤
        1000000*effective tight (g.steps s.target) s.body + ((d.val:Int)+1)*price soft tight at step
      change q.body.pose.piece = s.body.pose.piece at kind
      change i ≤ j + (signed s.body.pose.y-signed q.body.pose.y) at cost
      change owing g tight s i ≤ owing g tight q j + ((here q:Int)-here s)*price soft tight
      simp only [owing,Pose.row,stamp,kind,scale,Nat.reducePow];omega

theorem road_height (ctx : Reach u.world inside soft)
    (corridor : Corridor u inside one g) {l : List Action}
    (road : Road u.world inside g s l) (mode : tight → Coupled s.body) :
    debt g tight s ≤ ((here (play u.world s l):Int)-here s)*price soft tight := by
  induction road with
  | @hit s v near =>
    have low := v.good.1
    simp only [debt,owing,effective,near,if_neg (by decide : ¬0 < (0:Nat)),play,List.foldl_nil,Int.sub_self,
      Int.zero_mul,scale,Nat.reducePow] at low ⊢;omega
  | @more s a l mem v high live safe same _ ih =>
    let q := (motion u.world).step s a
    obtain ⟨step,next⟩ := credit_step ctx corridor mem v high live safe same mode
      (corridor.arc s mem v high live safe a same).steps
    specialize ih next
    change debt g tight q ≤ ((here (play u.world q l):Int)-here q)*price soft tight at ih
    change debt g tight s ≤ debt g tight q + ((here q:Int)-here s)*price soft tight at step
    change _ ≤ ((here (play u.world q l):Int)-here s)*price soft tight
    rw [Int.sub_mul] at step ih ⊢;omega

def budget (soft k : Nat) (tight : Bool := false) := k*(soft+bonus tight)

-- Only the approach bound gets the initial kick credit. The ordinary
-- reverse threshold is checked independently against the real fraction.
def allows (s : State) (tight : Bool) (need : Nat) :=
  Suffix.threshold s need || (tight && s.body.total.val ≤ 30 && need ≤ 100002)

theorem merged (s : State) (tight : Bool) (need cap : Nat) :
    allows s tight (max need cap) = (allows s tight need && allows s tight cap) := by
  apply Bool.eq_iff_iff.mpr
  cases tight <;> simp only [allows,Suffix.threshold,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,scale,Nat.reducePow,Suffix.impossible,Bool.false_eq_true,true_and,false_and,or_false] <;> omega

private theorem phase (v : Active w b) (tight : Bool) (steps : Nat) :
    1000000*effective tight steps b ≤
      1000000*(b.pose.row-1)*scale + ((b.y-int b.y.floor)*1000000+2).units ∨
    tight ∧ b.total.val ≤ 30 ∧ 1000000*effective tight steps b ≤
      1000000*(b.pose.row-1)*scale + 100002*scale := by
  let x := b.y-int b.y.floor
  have bound := size v
  have floor := (Dominance.Window.cell v.good).1
  have row := row_range b.pose
  have sub := accurate (b.y.units-(int b.y.floor).units) 1 (by decide)
    (by rw [integral _ (by omega) (by omega)];simp only [scale,Nat.reducePow] at bound ⊢;omega)
  change _ ≤ x.units*1 ∧ x.units*1 ≤ _ at sub
  rw [integral _ (by omega) (by omega),floor] at sub
  have mul := precision (x.units*(1000000:Scalar).units) scale (by decide)
    (by rw [million];simp only [scale,fine,Nat.reducePow] at bound sub ⊢;omega)
  change _ ≤ (x*1000000).units*scale ∧ (x*1000000).units*scale ≤ _ at mul
  rw [million] at mul
  have plus := precision ((x*1000000).units+(2:Scalar).units) 1 (by decide)
    (by rw [show (2:Scalar).units = 2*(scale:Int) by decide]
        simp only [scale,quantum,fine,Nat.reducePow] at bound sub mul ⊢;omega)
  change _ ≤ (x*1000000+2).units*1 ∧ (x*1000000+2).units*1 ≤ _ at plus
  have cap := effective_upper v tight steps
  rcases cap with actual|⟨flag,fresh,limit⟩
  · left
    simp only [x,show (2:Scalar).units = 2*(scale:Int) by decide,scale,quantum,fine,Nat.reducePow]
      at sub mul plus actual ⊢;omega
  · right;refine ⟨flag,fresh,?_⟩
    simp only [floorCap,scale,fine,Nat.reducePow] at limit ⊢;omega

theorem enough (v : Active u.world s.body) (word : g.steps s.target ≤ 255)
    {paid : Nat} (bound : debt g tight s ≤ (paid:Int)*scale) :
    allows s tight (g.steps s.target*1000000-paid) := by
  have cap := phase v tight (g.steps s.target)
  cases tight <;> simp only [debt,owing,allows,Suffix.threshold,Bool.or_eq_true,Bool.and_eq_true,
    Bool.false_eq_true,true_and,false_and,or_false,decide_eq_true_eq,beq_iff_eq,Suffix.impossible,
    scale,Nat.reducePow] at cap bound ⊢ <;> omega

theorem birth (v : Active w s.body) {paid : Nat} (bound : debt g tight s ≤ (paid:Int)*scale) :
    g.steps s.target*1000000-1000000 ≤ paid := by
  have hi : s.body.y.units ≤ s.body.pose.row*scale-↑(2^1053:Nat) := v.good.2
  have actual := effective_upper v tight (g.steps s.target)
  simp only [debt,owing,scale,fine,floorCap,Nat.reducePow] at bound hi actual;omega

-- A fixed pair of ceilings for each Hold branch. The first includes all
-- zero-step vertices, not just goals. The second counts *sources* of
-- downward rotations, including tests that do not reset a counter.
structure Heights where
  zero : Bool → Int
  down : Bool → Int

structure Covers (h : Heights) (w : World) (g : Suffix.Stage) (vs : List Target) : Prop where
  floor : ∀ held, -128 ≤ h.zero held ∧ -128 ≤ h.down held
  zero : ∀ x ∈ vs, g.steps x = 0 → signed x.pose.y ≤ h.zero x.held
  down : ∀ x ∈ vs, ∀ r ∈ ([1,2,3] : List Rotation), ∀ p t, FirstLock.turn w.board x.pose r = some (p,t) →
    signed p.y < signed x.pose.y → signed x.pose.y ≤ h.down x.held

variable {h : Heights} {vs : List Target} {l : List Action}

private theorem above (caps : Covers h w g vs) (member : s.target ∈ vs) (valid : Active w s.body)
    (high : h.down s.held < signed s.body.pose.y)
    (live : s.done = false) (safe : 0 < s.safe.val) (still : w.instant s = false)
    (a : Action) (same : ((motion w).step s a).held = s.held) :
    let q := (motion w).step s a
    signed s.body.pose.y - signed q.body.pose.y ≤ fee s q a := by
  cases a with
  | wait => exact Int.le_refl _
  | release k => cases k <;> simp [motion,Motion.step,live,fee]
  | press k =>
    have spin (r : Rotation) (key : r ∈ ([1,2,3] : List Rotation)) :
        signed s.body.pose.y ≤ signed (rotate w s r).body.pose.y := by
      simp only [rotate,valid.good.kick];split
      · exact Int.le_refl _
      · rename_i p t hit
        rw [show (s.body.turn w p t).pose = p from (after_delay _).1]
        exact Int.not_lt.mp fun lt => Int.not_le_of_gt high (caps.down _ member r key p t hit lt)
    have side (dx : Int) : (FirstLock.shift w s dx).body.pose.y = s.body.pose.y := by
      simp only [FirstLock.shift,still,Bool.false_eq_true,if_false];split
      · rfl
      · rw [(after_delay _).1];simp [Pose.move,Pose.make,restore_coord]
    simp only [motion,Motion.step,press,live,Bool.false_eq_true,if_false,fee] at same ⊢
    cases k with
    | cw | ccw | half => exact Int.sub_nonpos_of_le (spin _ (by decide))
    | left | right => simp [side]
    | soft => simp
    | drop => simp [safe]
    | hold =>
      simp only [swap] at same ⊢;split
      · simp
      · rename_i unused;split
        · simp
        · rename_i p e;simp [unused,e] at same

-- An immediate action cannot take a positive label to zero. Even when
-- the road ends in a natural lock, its final edge is a real wait.
private theorem last_wait (rows : Rows u.world u.goals inside g vs)
    (corridor : Corridor u inside one g) {a : Action}
    (mem : inside s) (v : Active u.world s.body) (high : 0 < g.steps s.target)
    (live : s.done = false) (safe : 0 < s.safe.val)
    (same : ((motion u.world).step s a).held = s.held)
    (near : g.steps ((motion u.world).step s a).target = 0) :
    let q := (motion u.world).step s a
    here s < here q ∧ q.target ∈ vs := by
  have tag := (corridor.arc s mem v high live safe a same).steps
  rw [near] at tag
  cases a with
  | press | release => simp [fee] at tag;omega
  | wait d =>
    cases legal : legalCut s d with
    | false => simp [motion,Motion.step,gravity,legal] at near;omega
    | true =>
      refine ⟨?_,rows.wait_member mem v high live d legal⟩
      simp only [motion,Motion.step,here,gravity_clock _ _ _ live legal,endTick];omega

private theorem spends (rows : Rows u.world u.goals inside g vs) (corridor : Corridor u inside one g)
    (road : Road u.world inside g s l) (pos : 0 < g.steps s.target) :
    here s < here (play u.world s l) := by
  induction road with
  | hit _ near => omega
  | @more s a l mem v high live safe same _ ih =>
    let q := (motion u.world).step s a
    change here s < here (play u.world q l)
    by_cases near : g.steps q.target = 0
    · exact Nat.lt_of_lt_of_le (last_wait rows corridor mem v high live safe same near).1 (Agenda.lower ..)
    · exact Nat.lt_of_le_of_lt (Agenda.lower u.world s [a]) (ih (Nat.pos_of_ne_zero near))

private theorem reached_height (v : Active w s.body) {r : Int} (le : signed s.body.pose.y ≤ r) :
    owing g tight s (signed s.body.pose.y-r) ≤ 0 := by
  have low := v.good.1
  cases tight <;> simp only [owing,effective,ceiling,floorCap,if_true,Bool.false_eq_true,if_false,
    fine,scale,Nat.reducePow] at low ⊢ <;> split <;> first | omega | split <;> omega

-- Telescope up to the first possible downward kick or the first zero
-- label. In the kick case reserve one beat for the final wait.
private theorem entry (ctx : Reach u.world inside soft) (rows : Rows u.world u.goals inside g vs)
    (corridor : Corridor u inside one g) (caps : Covers h u.world g vs)
    (road : Road u.world inside g s l) (indexed : g.steps s.target = 0 → s.target ∈ vs)
    (mode : tight → Coupled s.body) :
    let n := (here (play u.world s l):Int)-here s
    owing g tight s (signed s.body.pose.y-h.zero s.held) ≤ n*price soft tight ∨
    owing g tight s (signed s.body.pose.y-h.down s.held) ≤ (n-1)*price soft tight := by
  induction road with
  | @hit s v near =>
    left;rw [show play u.world s [] = s from rfl,Int.sub_self,Int.zero_mul]
    exact reached_height v (caps.zero _ (indexed near) near)
  | @more s a l mem v high live safe same tail ih =>
    let q := (motion u.world).step s a
    by_cases down : signed s.body.pose.y ≤ h.down s.held
    · have later := spends rows corridor (.more mem v high live safe same tail) high
      right
      apply Int.le_trans (reached_height v down)
      exact Int.mul_nonneg (by omega) (by unfold price;exact Int.mul_nonneg (by omega) (by decide))
    · have paid := above caps (rows.indexed s mem high) v (Int.lt_of_not_ge down) live safe
        (corridor.still s mem) a same
      change signed s.body.pose.y - signed q.body.pose.y ≤ fee s q a at paid
      have step (r : Int) := credit_step ctx corridor mem v high live safe same mode
        (i:=signed s.body.pose.y-r) (j:=signed q.body.pose.y-r)
        (by change _ ≤ _ + fee s q a;omega)
      have next := ih (fun near => (last_wait rows corridor mem v high live safe same near).2) (step 0).2
      change q.held = s.held at same
      change owing g tight q (signed q.body.pose.y-h.zero q.held) ≤
        ((here (play u.world q l):Int)-here q)*price soft tight ∨
        owing g tight q (signed q.body.pose.y-h.down q.held) ≤
        ((here (play u.world q l):Int)-here q-1)*price soft tight at next
      rw [same] at next
      rcases next with zero|kick
      · left;apply Int.le_trans (step (h.zero s.held)).1
        change owing g tight q _ + ((here q:Int)-here s)*price soft tight ≤
          ((here (play u.world q l):Int)-here s)*price soft tight
        rw [Int.sub_mul] at zero;rw [Int.sub_mul,Int.sub_mul];omega
      · right;apply Int.le_trans (step (h.down s.held)).1
        change owing g tight q _ + ((here q:Int)-here s)*price soft tight ≤
          ((here (play u.world q l):Int)-here s-1)*price soft tight
        simp only [Int.sub_mul] at kick ⊢;omega

def entryNeed (h : Heights) (s : State) (soft n : Nat) (tight : Bool) :=
  let gap := fun y k => (signed s.body.pose.y-y).toNat*1000000-budget soft k tight
  min (gap (h.zero s.held) n) (gap (h.down s.held) (n-1))

theorem road_entry (ctx : Reach u.world inside soft) (rows : Rows u.world u.goals inside g vs)
    (corridor : Corridor u inside one g) (caps : Covers h u.world g vs)
    (v : Active u.world s.body) (road : Road u.world inside g s l) (indexed : s.target ∈ vs)
    (mode : tight → Coupled s.body) {n : Nat} (time : here (play u.world s l) ≤ here s+n) :
    allows s tight (entryNeed h s soft n tight) := by
  have pass (r : Int) (k : Nat) (floor : -128 ≤ r)
      (le : entryNeed h s soft n tight ≤ (signed s.body.pose.y-r).toNat*1000000-budget soft k tight)
      (bound : owing g tight s (signed s.body.pose.y-r) ≤ (k:Int)*price soft tight) :
      allows s tight (entryNeed h s soft n tight) := by
    have height : signed s.body.pose.y ≤ 127 := by change (s.body.pose.y.val:Int)-128 ≤ 127;omega
    have diff := Int.toNat_eq_max (signed s.body.pose.y-r)
    have cap := phase v tight (g.steps s.target)
    rw [show (k:Int)*price soft tight = (budget soft k tight:Int)*scale by
      rw [price,budget,Int.ofNat_mul,Int.ofNat_add,Int.mul_assoc]] at bound
    cases tight <;> simp only [owing,allows,Suffix.threshold,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      Bool.false_eq_true,true_and,false_and,or_false,decide_eq_true_eq,Suffix.impossible,scale,Nat.reducePow]
      at bound cap ⊢ <;> omega
  have pos : 0 ≤ price soft tight := by unfold price;exact Int.mul_nonneg (by omega) (by decide)
  rcases entry ctx rows corridor caps road (fun _ => indexed) mode with zero|kick
  · apply pass _ n (caps.floor s.held).1 (Nat.min_le_left ..)
    exact Int.le_trans zero (Int.mul_le_mul_of_nonneg_right (by omega) pos)
  · apply pass _ (n-1) (caps.floor s.held).2 (Nat.min_le_right ..)
    exact Int.le_trans kick (Int.mul_le_mul_of_nonneg_right (by omega) pos)

end FirstLock.Approach
