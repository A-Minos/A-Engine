import Buttons

/- The exact pass retains the live node with fewer resets. This is a
   simulation, not equality of successors: one delay can be cleared while
   the other survives, even across a later record low. -/
namespace FirstLock.Dominance
open Scalar

-- Round-to-nearest is monotone, including ties and binade boundaries.
-- Needed for the two different lock timers after an asymmetric reset.
private def nearest (m d : Nat) :=
  m/d + if 2*(m%d) > d || (2*(m%d) == d && m/d%2 == 1) then 1 else 0

private theorem div_le {m n d : Nat} (h : m ≤ n) (hd : 0 < d) : m/d ≤ n/d :=
  (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self m d) h)

private theorem nearest_le {m n d : Nat} (h : m ≤ n) (hd : 0 < d) :
    nearest m d ≤ nearest n d := by
  rcases Nat.lt_or_eq_of_le (div_le h hd) with lt | eq
  · unfold nearest; split <;> split <;> omega
  · have rem : m%d ≤ n%d := by
      have a := Nat.mod_add_div m d
      rw [eq] at a
      have b := Nat.mod_add_div n d
      omega
    unfold nearest
    rw [eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split <;> split <;> omega

private def code (n d : Nat) :=
  let e := (n/d).log2 - 52
  e * hidden + nearest n (d * 2^e)

private theorem code_range (n d : Nat) :
    let e := (n/d).log2 - 52
    code n d ≤ (e+2)*hidden ∧ (0 < e → (e+1)*hidden ≤ code n d) := by
  let e := (n/d).log2 - 52
  have up : n/(d*2^e) < 2*hidden := by
    rw [← Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)),
      show 2*hidden = 2^53 by decide, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by dsimp only [e];omega))
  have lo (pos : 0 < e) : hidden ≤ n/(d*2^e) := by
    rw [← Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2)),
      hidden, ← Nat.pow_add, show 52+e = (n/d).log2 by dsimp only [e] at pos ⊢;omega]
    apply Nat.log2_self_le
    intro z
    dsimp only [e] at pos
    rw [z] at pos;exact (by decide : ¬0 < (0:Nat).log2 - 52) pos
  change e*hidden+nearest n (d*2^e) ≤ (e+2)*hidden ∧ _
  constructor
  · rw [Nat.add_mul];unfold nearest;split <;> omega
  · intro pos
    change (e+1)*hidden ≤ e*hidden+nearest n (d*2^e)
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans (lo pos) (Nat.le_add_right ..)) _

private theorem code_le {m n d : Nat} (h : m ≤ n) (hd : 0 < d) : code m d ≤ code n d := by
  have le := div_le h hd
  have logs : (m/d).log2 ≤ (n/d).log2 := by
    by_cases zero : m/d = 0
    · rw [zero];exact Nat.zero_le _
    exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero zero) le))).mpr
      (Nat.le_trans (Nat.log2_self_le zero) le)
  by_cases eq : (m/d).log2 - 52 = (n/d).log2 - 52
  · unfold code;dsimp only;rw [eq]
    exact Nat.add_le_add_left (nearest_le h (Nat.mul_pos hd (Nat.pow_pos (by decide)))) _
  · exact Nat.le_trans (code_range m d).1 (Nat.le_trans
      (Nat.mul_le_mul_right hidden (by omega)) ((code_range n d).2 (by omega)))

private def decode (m : Nat) :=
  if m / hidden == 0 then m % hidden else (hidden + m % hidden) * 2^(m/hidden-1)

private theorem decode_le {m n : Nat} (h : m ≤ n) : decode m ≤ decode n := by
  have rem := Nat.mod_lt m (by decide : 0 < hidden)
  rcases Nat.lt_or_eq_of_le (div_le h (by decide : 0 < hidden)) with lt | eq
  · have nz : n/hidden ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    unfold decode
    simp only [(beq_eq_false_iff_ne ..).mpr nz,Bool.false_eq_true,if_false]
    split
    · exact Nat.le_trans (by omega : m%hidden ≤ hidden + n%hidden)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    · rename_i pos
      have ne : m/hidden ≠ 0 := by simpa using pos
      have pow : 2*2^(m/hidden-1) ≤ 2^(n/hidden-1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        have := Nat.pos_of_ne_zero ne
        exact Nat.pow_le_pow_right (by decide) (by omega)
      apply Nat.le_trans _ (Nat.mul_le_mul_left (hidden+n%hidden) pow)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  · have ml : m%hidden ≤ n%hidden := by
      have a := Nat.mod_add_div m hidden
      rw [eq] at a
      have b := Nat.mod_add_div n hidden
      omega
    unfold decode;rw [eq];split
    · exact ml
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ml _)

theorem round_value (n : Int) (d : Nat) :
    let k := decode (min (2047*hidden) (code n.natAbs d))
    (round n d).units = if n < 0 then -(k:Int) else (k:Int) := by
  let m := min (2047*hidden) (code n.natAbs d)
  have small : m < sign := Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)
  have top : m+sign < 2^64 := by simp only [sign,Nat.reducePow] at small ⊢;omega
  simp only [round,floorLog_eq,Nat.shiftLeft_eq,Nat.add_assoc]
  change units ⟨Fin.ofNat' (m + if n < 0 && m != 0 then sign else 0) _⟩ =
    if n < 0 then -(decode m:Int) else (decode m:Int)
  by_cases neg : n < 0 ∧ m ≠ 0
  · have hm : (m+sign)%hidden = m%hidden := by
      rw [show sign = 2048*hidden by decide,Nat.add_mul_mod_self_right]
    have signBit : (n < 0 && m != 0) = true := by simp [neg.1,neg.2]
    rw [if_pos signBit,if_pos neg.1]
    simp only [if_true,
      units,Fin.ofNat',Nat.mod_eq_of_lt top,Nat.add_mod_right,Nat.mod_eq_of_lt small,hm,
      Nat.not_lt.mpr (Nat.le_add_left sign m),if_false,Nat.shiftLeft_eq];rfl
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,neg,if_false,Nat.add_zero,units,
      Fin.ofNat',Nat.mod_eq_of_lt (show m<2^64 by omega),small,if_true,Nat.mod_eq_of_lt small,
      Nat.shiftLeft_eq]
    by_cases l : n < 0
    · have z : m = 0 := by omega
      rw [z,if_pos l];decide
    · rw [if_neg l];rfl

theorem round_le {m n : Int} {d : Nat} (pos : 0 ≤ m) (h : m ≤ n) (hd : 0 < d) :
    (round m d).units ≤ (round n d).units := by
  rw [round_value,round_value,if_neg (by omega),if_neg (by omega)]
  apply Int.ofNat_le.mpr
  apply decode_le
  have := code_le (show m.natAbs ≤ n.natAbs by omega) hd
  omega

private theorem nonneg {m : Int} (pos : 0 ≤ m) (d : Nat) : 0 ≤ (round m d).units := by
  rw [round_value,if_neg (by omega)];omega

theorem elapsed (s : State) (d : Fin 10) : 0 ≤ (duration s d).units := by
  apply nonneg
  apply Int.sub_nonneg_of_le
  apply round_le (Int.ofNat_nonneg _) _ (by decide)
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem forced_positive (w : World) (s : State) (d : Fin 10) :
    ¬ fallDistance w s (duration s d) true ≤ 0 := by
  have product {x y : Scalar} (a : 0 ≤ x.units) (b : 0 ≤ y.units) : 0 ≤ (x*y).units :=
    nonneg (Int.mul_nonneg a b) _
  let extra := frac 1 2 * duration s d * int (Int.ofNat (s.body.turns.val-30))
  have ok : 0 ≤ extra.units := product (product (by decide) (elapsed s d))
    (nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (by decide)) _)
  have lower : (20:Scalar).units ≤ (round ((20:Scalar).units+extra.units) 1).units := by
    apply round_le (by decide) _ (by decide)
    rw [show (20:Scalar).units = 20*(scale:Int) by decide]
    exact Int.le_add_of_nonneg_right ok
  change ¬ (round ((20:Scalar).units+extra.units) 1).units ≤ (0:Scalar).units
  have : (0:Scalar).units < (20:Scalar).units := by decide
  omega

-- Only the upper end can round into the next row. At the lower end
-- preserve a nonzero fraction even under integer translations.
def lowerMargin := frac 1024 (2^52)
-- The first multiple of the board's coarsest spacing strictly above
-- half a microcell. TurnRows checks all translated endpoints.
def margin := frac 70368745 (2^47)

def Regular (b : Body) :=
  let phase := b.y - int (b.pose.row-1)
  lowerMargin ≤ phase ∧ phase ≤ 1-margin

-- The endpoints at 2^-43 and 1-2^-21 are exact even after a signed
-- coordinate translation: |r+i| < 512 in Window.translate.
def lowPad : Nat := 2^1031
private def pad : Nat := 2^1053

def Window (y : Scalar) (r : Int) :=
  (r-1)*scale + lowPad ≤ y.units ∧ y.units ≤ r*scale - pad

theorem interior_regular (b : Body) (h : Interior b) : Regular b := by
  have range := row_range b.pose
  let n := b.y.units - (int (b.pose.row-1)).units
  have bounds : (quantum:Int) ≤ n ∧ n ≤ 1048575*(quantum:Int) := by
    obtain ⟨l,u⟩ := h
    dsimp only [n]
    rw [integral _ (by omega) (by omega)]
    simp only [scale,quantum,Nat.reducePow] at l u ⊢;omega
  have band := round_interval n 1 1 1048575 (by decide)
    (by simp only [quantum,Nat.reducePow] at bounds;omega) (by simpa using bounds.1)
    (by simpa using bounds.2)
  change lowerMargin.units ≤ (round n 1).units ∧ (round n 1).units ≤ (1-margin).units
  exact ⟨Int.le_trans (by decide) band.1,Int.le_trans band.2 (by decide)⟩

theorem regular_window (b : Body) (h : Regular b) : Window b.y b.pose.row := by
  let n := b.y.units - (int (b.pose.row-1)).units
  change lowerMargin.units ≤ (round n 1).units ∧ (round n 1).units ≤ (1-margin).units at h
  have pos : 0 ≤ n := by
    apply Int.not_lt.mp
    intro neg
    have low := h.1
    rw [round_value, if_pos neg] at low
    have : 0 < lowerMargin.units := by decide
    omega
  have left : (lowPad:Int) ≤ n := by
    apply Int.not_lt.mp
    intro small
    have := round_le pos (Int.le_of_lt small) (by decide : 0 < 1)
    have : (round (lowPad:Int) 1).units < lowerMargin.units := by decide
    omega
  have right : n ≤ (scale:Int) - pad := by
    apply Int.not_lt.mp
    intro large
    have := round_le (by decide : 0 ≤ (scale:Int) - pad) (Int.le_of_lt large) (by decide : 0 < 1)
    have : (1-margin).units < (round ((scale:Int)-pad) 1).units := by decide
    omega
  have range := row_range b.pose
  dsimp only [n] at left right
  rw [integral _ (by omega) (by omega)] at left right
  unfold Window
  simp only [scale,Nat.reducePow] at left right ⊢;omega

private theorem window_of_inside {y : Scalar} {r : Int} (h : Inside y r) : Window y r := by
  have : pad ≤ quantum := by decide
  have : lowPad ≤ quantum := by decide
  exact ⟨by have := h.lo;omega,by have := h.hi;omega⟩

theorem Window.cell {y : Scalar} {r : Int} (h : Window y r) :
    y.floor = r-1 ∧ y.ceil = r ∧ y.isInt = false := by
  change y.units/(scale:Int)=r-1 ∧ -((-y.units)/(scale:Int)) = r ∧
    (y.units%(scale:Int) == (0:Int)) = false
  simp only [Window,beq_eq_false_iff_ne,scale,lowPad,pad,Nat.reducePow] at *;omega

theorem Window.translate {y : Scalar} {r : Int} (h : Window y r)
    (range : -199 ≤ r ∧ r < 200) (i : Int) (lo : -300 ≤ i) (hi : i ≤ 300) :
    Window (y+int i) (r+i) := by
  change Window (round (y.units+(int i).units) 1) _
  rw [integral _ (by omega) (by omega)]
  have z := round_lattice 1031 (by decide) (y.units+i*scale) 1
    ((r+i-1)*2^43+1) ((r+i)*2^43-2^22) (by decide)
  simp only [Window,lowPad,pad,scale,Nat.reducePow,Int.reducePow] at h z ⊢;omega

theorem supported (w : World) (b : Body) (h : Window b.y b.pose.row)
    (ground : grounded w.board b.pose) (d : Scalar) : fallStep w b d = none := by
  have check := (h.translate (row_range _) 1 (by decide) (by decide)).cell
  rw [show int 1 = (1:Scalar) from rfl] at check
  have pos : b.pose.project (b.y+1) = b.pose.move 0 (-1) := by
    have e : b.pose.piece.origin - (b.pose.row+1) = signed b.pose.y + (-1) := by
      unfold Pose.row;omega
    simp only [Pose.project,check.2.1,e,Pose.move,Pose.make,Int.add_zero,restore_coord]
  unfold grounded at ground
  simp only [fallStep,fallMotion,check.2.2,Bool.false_eq_true,if_false,pos,ground,
    Bool.or_true,if_true,Option.map]

-- On a successful probe the projected origin cannot wrap the signed
-- coordinate. An out-of-range origin would put a cell outside the field.
theorem clear_y (board : Board) (p : Pose) (h : blocked board p = false) :
    -3 ≤ signed p.y ∧ signed p.y < 39 := by
  have cell (k : Kind) : ∀ r : Rotation, k.shape.any fun c =>
      decide (0 ≤ (orient k r c.1 c.2).2 ∧ (orient k r c.1 c.2).2 ≤ 3) := by
    cases k <;> decide
  obtain ⟨⟨x,y⟩,mem,bound⟩ := List.any_eq_true.mp (cell p.piece p.rot)
  let v := (orient p.piece p.rot x y).2
  have range : 0 ≤ v ∧ v ≤ 3 := of_decide_eq_true bound
  have ok : ¬(signed p.y + v ≥ 39 ∨ signed p.y + v < 0) := by
    intro outside
    have bad : blocked board p := by
      apply List.any_eq_true.mpr
      refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
      simp only [occupied,Bool.or_eq_true,decide_eq_true_eq]
      exact outside.imp_right fun lt => .inl (.inr lt)
    rw [h] at bad;cases bad
  omega

theorem fall_window (w : World) (p q : Pose) (y d z : Scalar)
    (h : Window y p.row) (pos : 0 < d) (small : d ≤ 1)
    (ok : fallMotion w p y d = some (q,z)) : Window z q.row := by
  have range := row_range p
  change (0:Scalar).units < d.units at pos
  change d.units ≤ (1:Scalar).units at small
  rw [unit_zero] at pos
  rw [unit_one] at small
  -- A loose band is enough. Recompute the row from the actual rounded
  -- result; we do not assume a particular number of cells crossed.
  have sum := round_interval (y.units+d.units) 1 ((p.row-2)*1048576+1)
    ((p.row+2)*1048576-1) (by decide)
  have bounds : (p.row-2)*scale+quantum ≤ (y+d).units ∧
      (y+d).units ≤ (p.row+2)*scale-quantum := by
    change _ ≤ (round (y.units+d.units) 1).units ∧ (round (y.units+d.units) 1).units ≤ _
    simp only [Window,scale,quantum,pad,Nat.reducePow] at h small sum ⊢;omega
  have cast (c : Coord) : signed c = (c.val:Int)-128 := rfl
  obtain ⟨k,l,u,inside⟩ := step_range (y+d) (p.row-1) (p.row+2) (by omega)
    (by simp only [Pose.row,Kind.origin,cast];split <;> omega)
    (by rw [show p.row-1-1=p.row-2 by omega];exact bounds.1) bounds.2
  change Inside (advanceY y d) k at inside
  simp only [fallMotion] at ok
  generalize (if (y+1).isInt then y+1-frac 2 1000000 else y+1) = probe at ok
  split at ok
  · cases ok
  · rename_i free
    cases ok
    have valid : blocked w.board (p.project (advanceY y d)) = false := by
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at free
      exact free.1
    have within := clear_y w.board _ valid
    have proj : (p.project (advanceY y d)).row = k := by
      simp only [Pose.project,inside.cell.2.1,Pose.row,coord,cast,Fin.ofNat] at within l u ⊢
      have conv := Int.toNat_of_nonneg (Int.emod_nonneg (p.piece.origin-k+128) (by decide : (256:Int) ≠ 0))
      change (↑((p.piece.origin-k+128)%256).toNat : Int) = _ at conv
      omega
    rw [proj];exact window_of_inside inside

-- Only the two counters can diverge. A fresh low clears resets and
-- acceleration, but does not clear the accumulated delay.
structure Better (a b : Body) : Prop where
  pose : a.pose = b.pose
  y : a.y = b.y
  low : a.low = b.low
  spin : a.spin = b.spin
  turns : a.turns = b.turns
  total : a.total = b.total
  resets : a.resets.val ≤ b.resets.val
  nonneg : 0 ≤ a.locking.units
  delay : a.locking.units ≤ b.locking.units
  window : Window b.y b.pose.row

namespace Better
variable {a b : Body}

private theorem moved (h : Better a b) : Better a.moved b.moved :=
  ⟨h.pose,h.y,h.low,h.spin,h.turns,h.total,
    by have := h.resets;simp only [Body.moved,cap];omega,h.nonneg,h.delay,h.window⟩

private theorem reset (h : Better a b) : Better a.resetDelay b.resetDelay := by
  unfold Body.resetDelay
  have le := h.resets
  split <;> split
  · exact ⟨h.pose,h.y,h.low,h.spin,h.turns,h.total,le,by dsimp only;decide,Int.le_refl _,h.window⟩
  · exact ⟨h.pose,h.y,h.low,h.spin,h.turns,h.total,le,by dsimp only;decide,
      by rw [unit_zero];exact Int.le_trans h.nonneg h.delay,h.window⟩
  · omega
  · exact h

private theorem turned (h : Better a b) (w : World) (r : Rotation) (q : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (q,n)) :
    Better (a.turn w q n) (b.turn w q n) := by
  let raw := if n > 1 && b.total.val ≤ 30 then int b.y.floor + frac 1 10 else b.y
  have old : Window raw b.pose.row := by
    dsimp only [raw];split
    · rw [h.window.cell.1]
      have bounds := row_range b.pose
      exact window_of_inside (kick_inside _ (by omega) (by omega))
    · exact h.window
  let dy := signed b.pose.y - signed q.y
  have change : b.pose.row+dy = q.row := by
    simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok];omega
  have range : -300 ≤ dy ∧ dy ≤ 300 := by
    change -300 ≤ ((b.pose.y.val:Int)-128) - ((q.y.val:Int)-128) ∧
      ((b.pose.y.val:Int)-128) - ((q.y.val:Int)-128) ≤ 300
    omega
  have kept := old.translate (row_range _) dy range.1 range.2
  rw [change] at kept
  simp only [Body.turn,h.total,h.pose,h.turns,h.y,h.window.cell.2.2,Bool.and_false,Bool.false_eq_true,if_false]
  exact reset ⟨rfl,rfl,h.low,rfl,rfl,rfl,h.moved.resets,h.nonneg,h.delay,kept⟩

private theorem step (h : Better a b) (w : World) (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    match fallStep w a d, fallStep w b d with
    | none, none => True
    | some x, some y => Better x y
    | _, _ => False := by
  simp only [fallStep,h.y,h.pose]
  cases ok : fallMotion w b.pose b.y d with
  | none => trivial
  | some pair =>
    obtain ⟨p,y⟩ := pair
    have band := fall_window _ _ _ _ _ _ h.window pos small ok
    change Better (a.recordFall p y) (b.recordFall p y)
    simp only [Body.recordFall,h.low]
    split
    · exact ⟨rfl,rfl,rfl,h.spin,rfl,h.total,Nat.le_refl _,h.nonneg,h.delay,band⟩
    · exact ⟨rfl,rfl,rfl,h.spin,h.turns,h.total,h.resets,h.nonneg,h.delay,band⟩

private theorem slammed (h : Better a b) (w : World) (n : Nat) :
    Better (slam w n a) (slam w n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    have next := h.step w 1 (by decide) (by decide)
    rw [slam,slam]
    cases e : fallStep w a 1 <;> cases f : fallStep w b 1 <;>
      simp only [e,f] at next ⊢
    all_goals first | exact h | exact ih next | contradiction

private theorem instant (h : Better a b) (w : World) (on : Bool) :
    Better (if on then slam w 41 a else a) (if on then slam w 41 b else b) := by
  split
  · exact h.slammed w 41
  · exact h

private theorem timed (h : Better a b) (dt : Scalar) (pos : 0 ≤ dt.units) :
    Better {a with locking:=a.locking+dt} {b with locking:=b.locking+dt} :=
  ⟨h.pose,h.y,h.low,h.spin,h.turns,h.total,h.resets,
    Dominance.nonneg (Int.add_nonneg h.nonneg pos) _,
    round_le (Int.add_nonneg h.nonneg pos) (Int.add_le_add_right h.delay _) (by decide),h.window⟩

end Better

structure Ahead (a b : State) : Prop where
  body : Better a.body b.body
  now : a.now = b.now
  gravity : a.gravity = b.gravity
  soft : a.soft = b.soft
  held : a.held = b.held
  locked : a.locked = b.locked
  dead : a.dead = b.dead
  safe : a.safe.val ≤ 1

namespace Ahead
variable {a b : State}

theorem done (h : Ahead a b) : a.done = b.done := by
  simp only [State.done,h.locked,h.dead]

private theorem instant (h : Ahead a b) (w : World) : w.instant a = w.instant b := by
  simp only [World.instant,h.soft,h.gravity]

private theorem replace (h : Ahead a b) {u v : Body} (body : Better u v) :
    Ahead {a with body:=u} {b with body:=v} :=
  ⟨body,h.now,h.gravity,h.soft,h.held,h.locked,h.dead,h.safe⟩

private theorem shifted (h : Ahead a b) (w : World) (dx : Int) :
    Ahead (shift w a dx) (shift w b dx) := by
  simp only [shift,h.body.pose,h.instant w]
  split
  · exact h
  · apply h.replace
    apply Better.reset
    apply Better.instant
    have moved := h.body.moved
    exact ⟨rfl,moved.y,moved.low,rfl,moved.turns,moved.total,moved.resets,
      moved.nonneg,moved.delay,by dsimp only [Body.moved];rw [row_side];exact h.body.window⟩

private theorem rotated (h : Ahead a b) (w : World) (r : Rotation) :
    Ahead (rotate w a r) (rotate w b r) := by
  simp only [rotate,h.body.pose,Body.lowerKick,h.body.y,h.body.window.cell.2.2,Bool.false_and]
  cases e : turn w.board b.body.pose r with
  | none => exact h
  | some pair =>
    obtain ⟨p,n⟩ := pair
    exact h.replace (h.body.turned w r p n e)

private theorem swapped (h : Ahead a b) (w : World) : Ahead (swap w a) (swap w b) := by
  simp only [swap,h.held,h.instant w]
  split
  · exact h
  · split
    · exact ⟨h.body,h.now,h.gravity,h.soft,rfl,h.locked,rfl,h.safe⟩
    · rename_i p _
      refine ⟨?_,h.now,h.gravity,h.soft,rfl,h.locked,h.dead,h.safe⟩
      apply Better.instant
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,by dsimp only;decide,Int.le_refl _,
        window_of_inside (interior_spawn p)⟩

theorem pressed (h : Ahead a b) (w : World) (k : Key) (notDrop : k ≠ .drop) :
    Ahead (press w a k) (press w b k) := by
  simp only [press,h.done]
  split
  · exact h
  · cases k with
    | left | right => exact h.shifted w _
    | cw | ccw | half => exact h.rotated w _
    | soft => exact ⟨h.body,h.now,h.gravity,rfl,h.held,h.locked,h.dead,h.safe⟩
    | hold => exact h.swapped w
    | drop => contradiction

theorem released (h : Ahead a b) (w : World) (k : Key) :
    Ahead ((motion w).step a (.release k)) ((motion w).step b (.release k)) := by
  cases k <;> try exact h
  simp only [Motion.step,motion,h.done]
  split
  · exact h
  · exact ⟨h.body,h.now,h.gravity,rfl,h.held,h.locked,h.dead,h.safe⟩

theorem lockedBoth (h : Ahead a b) (w : World) : Ahead (lock w a) (lock w b) :=
  ⟨h.body.slammed w 41,h.now,h.gravity,h.soft,h.held,rfl,h.dead,h.safe⟩

theorem target (h : Ahead a b) : a.target = b.target := by
  simp only [State.target,h.body.pose,h.body.spin,h.held]

end Ahead

-- A positive cut consumes the last safety step. In the second branch a
-- is still live, so a manual hard drop at this cut replaces b's lock.
def Arrival (w : World) (a b : State) :=
  a.safe.val = 0 ∧ (Ahead a b ∨
    (a.done = false ∧ b.locked = true ∧ a.now = b.now ∧ (lock w a).target = b.target))

variable {w : World} {a b : State}

private theorem Arrival.rise (h : Arrival w a b) (g : Scalar) :
    Arrival w {a with gravity:=g} {b with gravity:=g} := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h|h
  · exact .inl ⟨h.body,h.now,rfl,h.soft,h.held,h.locked,h.dead,h.safe⟩
  · exact .inr h

private def contact (w : World) (s : State) (dt : Scalar) (force : Bool) :=
  let t := s.body.locking+dt
  let after := {s with body:={s.body with locking:=t}}
  if t > 30 || force || s.body.resets.val ≥ 15 then lock w after else after

private theorem blocked_pair (h : Ahead a b) (on : a.done = false) (ready : a.safe.val = 0)
    (w : World) (dt : Scalar) (pos : 0 ≤ dt.units) (u v : Bool) (force : u → v) :
    Arrival w (contact w a dt u) (contact w b dt v) := by
  have timed := h.body.timed dt pos
  have next := h.replace timed
  have earlier : (a.body.locking+dt > 30 || u || a.body.resets.val ≥ 15) = true →
      (b.body.locking+dt > 30 || v || b.body.resets.val ≥ 15) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact Or.imp (Or.imp (fun lt => Int.lt_of_lt_of_le lt timed.delay) force)
      (fun cap => Nat.le_trans cap h.body.resets)
  unfold contact;dsimp only
  split <;> split
  · exact ⟨ready,.inl (next.lockedBoth w)⟩
  · rename_i min max;exact False.elim (max (earlier min))
  · exact ⟨ready,.inr ⟨on,rfl,h.now,(next.lockedBoth w).target⟩⟩
  · exact ⟨ready,.inl next⟩

-- While neither start is forced, both pieces take exactly the same
-- steps. This includes a fractional final step, the row-sensitive spin
-- clear and a lock on a *later* obstruction in the same gravity segment.
private theorem descent (h : Ahead a b) (on : a.done = false) (ready : a.safe.val = 0)
    (w : World) (dt : Scalar) (pos : 0 ≤ dt.units) (force : Bool) (n : Nat) (d : Scalar) :
    Arrival w (descend w dt force n d a) (descend w dt force n d b) := by
  induction n generalizing a b d with
  | zero => exact ⟨ready,.inl h⟩
  | succ n ih =>
    by_cases z : d ≤ 0
    · rw [descend,if_pos z,descend,if_pos z];exact ⟨ready,.inl h⟩
    let step := if d < 1 then d else 1
    have low : 0 < step := by
      dsimp only [step];split
      · exact Int.lt_of_not_ge z
      · decide
    have high : step ≤ 1 := by
      dsimp only [step];split
      · rename_i lt;exact Int.le_of_lt lt
      · exact Int.le_refl _
    have next := h.body.step w step low high
    rw [descend,if_neg z,descend,if_neg z]
    dsimp only
    cases x : fallStep w a.body step <;> cases y : fallStep w b.body step <;>
      simp only [x,y] at next
    · exact blocked_pair h on ready w dt pos force force id
    · rename_i p q
      have kept : Better (if p.pose.y == a.body.pose.y then p else {p with spin:=.plain})
          (if q.pose.y == b.body.pose.y then q else {q with spin:=.plain}) := by
        rw [next.pose,h.body.pose];split
        · exact next
        · exact ⟨rfl,next.y,next.low,rfl,next.turns,next.total,next.resets,
            next.nonneg,next.delay,next.window⟩
      exact ih (h.replace kept) on ready (d-step)

-- The high-reset node can start a forced 20-row fall while the retained
-- node is even allowed zero gravity. Support blocks every step length.
private theorem forced (h : Ahead a b) (on : a.done = false) (ready : a.safe.val = 0)
    (w : World) (dt : Scalar) (pos : 0 ≤ dt.units) (ground : grounded w.board b.body.pose)
    (u : Bool) (x y : Scalar) (positive : ¬ y ≤ 0) :
    Arrival w (descend w dt u 41 x a) (descend w dt true 41 y b) := by
  conv => arg 3;rw [descend,if_neg positive]
  rw [descend]
  dsimp only
  rw [supported w b.body h.body.window ground]
  by_cases z : x ≤ 0
  · simp only [z,if_true,Bool.or_true,Bool.true_or]
    let post := {b.body with locking:=b.body.locking+dt}
    have same : slam w 41 post = post := by
      rw [slam,supported w post h.body.window ground 1]
    have stop : slam w 41 b.body = b.body := by
      rw [slam,supported w b.body h.body.window ground 1]
    have target := (h.lockedBoth w).target
    simp only [State.target,lock,stop] at target
    refine ⟨ready,.inr ⟨on,rfl,h.now,?_⟩⟩
    change (lock w a).target = (lock w {b with body:=post}).target
    simp only [State.target,lock,same]
    exact target
  · have window : Window a.body.y a.body.pose.row := by
      rw [h.body.pose,h.body.y];exact h.body.window
    have floor : grounded w.board a.body.pose := by rwa [h.body.pose]
    rw [if_neg z,supported w a.body window floor]
    exact blocked_pair h on ready w dt pos u true (fun _ => rfl)

theorem waited (h : Ahead a b) (w : World) (d : Fin 10) (live : b.done = false)
    (legal : legalCut b d) : Arrival w (gravity w a d) (gravity w b d) := by
  let advance (s : State) :=
    {s with now:=Fin.ofNat' (endTick b d) (by decide),safe:=cap 7 (s.safe.val-1)}
  have ready : (advance a).safe.val = 0 := by
    have := h.safe;simp only [advance,cap];omega
  have on : (advance a).done = false := h.done.trans live
  have next : Ahead (advance a) (advance b) :=
    ⟨h.body,rfl,h.gravity,h.soft,h.held,h.locked,h.dead,by omega⟩
  let force (s : State) := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
  let travel (s : State) := fallDistance w s (duration b d) (force s)
  have result : Arrival w (descend w (duration b d) (force a) 41 (travel a) (advance a))
      (descend w (duration b d) (force b) 41 (travel b) (advance b)) := by
    by_cases equal : force a = force b
    · have dist : travel a = travel b := by
        simp only [travel,fallDistance,equal,h.soft,h.gravity,h.body.turns]
      rw [dist,equal]
      exact descent next on ready w _ (elapsed b d) _ _ _
    · have high : force b = true := by
        cases e : force b
        · have failed : force a = true := by
            cases f : force a
            · exact False.elim (equal (f.trans e.symm))
            · rfl
          simp only [force,Bool.and_eq_true,decide_eq_true_eq,h.body.pose] at failed
          have cap := Nat.le_trans failed.1 h.body.resets
          simp only [force,decide_eq_true cap,failed.2,Bool.and_self] at e
        · rfl
      have floor := ((Bool.and_eq_true ..).mp high).2
      dsimp only [travel];rw [high]
      exact forced next on ready w _ (elapsed b d) floor _ _ _ (forced_positive w b d)
  have tick : endTick a d = endTick b d := by simp only [endTick,h.now]
  have same : legalCut a d = legalCut b d := by simp only [legalCut,tick,h.now]
  have time : duration a d = duration b d := by simp only [duration,tick,h.now]
  simp only [gravity,h.done,live,same,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,
    if_false,tick,time]
  split
  · rw [show a.gravity+increment = b.gravity+increment by rw [h.gravity]]
    exact result.rise _
  · exact result

theorem stopped (w : World) (s : State) (l : List Action) (done : s.done = true) :
    l.foldl (motion w).step s = s := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    rw [List.foldl_cons]
    rcases (Bool.or_eq_true ..).mp done with locked|dead
    · rwa [first_lock_absorbs w s locked]
    · rwa [dead_absorbs w s dead]

private theorem Ahead.score_eq (h : Ahead a b) (z : Target) : score z a = score z b := by
  simp only [score,h.locked,h.target,h.now]

private theorem simulate (w : World) (z : Target) (t : Nat) (l : List Action)
    (h : Ahead a b) (gate : b.now.val < t ∨ a.safe.val = 0)
    (run : score z (l.foldl (motion w).step b) = some t) :
    ∃ k : List Action, score z (k.foldl (motion w).step a) = some t := by
  induction l generalizing a b with
  | nil => exact ⟨[],(h.score_eq z).trans run⟩
  | cons action tail ih =>
    cases live : b.done with
    | true =>
      rw [stopped _ _ _ live] at run
      exact ⟨[],(h.score_eq z).trans run⟩
    | false =>
      rw [List.foldl_cons] at run
      cases action with
      | release k =>
        have step := h.released w k
        have next : ((motion w).step b (.release k)).now.val < t ∨
            ((motion w).step a (.release k)).safe.val = 0 := by
          cases k <;> try exact gate
          simp only [Motion.step,motion,h.done,live,Bool.false_eq_true,if_false]
          exact gate
        obtain ⟨path,ok⟩ := ih step next run
        exact ⟨.release k :: path,ok⟩
      | press k =>
        change score z (tail.foldl (motion w).step (press w b k)) = some t at run
        by_cases drop : k = .drop
        · subst k
          by_cases disabled : b.safe.val > 0
          · rw [show press w b .drop = b by simp [press,live,disabled]] at run
            exact ih h gate run
          · rw [show press w b .drop = lock w b by simp [press,live,disabled],
              stopped w (lock w b) tail rfl] at run
            have ready : a.safe.val = 0 := by
              rcases gate with later|ready
              · unfold score at run
                split at run
                · have now : b.now.val = t := Option.some.inj run
                  omega
                · cases run
              · exact ready
            refine ⟨[.press .drop],?_⟩
            change score z (press w a .drop) = some t
            rw [show press w a .drop = lock w a by simp [press,h.done,live,ready]]
            exact ((h.lockedBoth w).score_eq z).trans run
        · have safe := (Timed.press_safety w a (h.done.trans live) k).1
          obtain ⟨path,ok⟩ := ih (h.pressed w k drop) (by rw [press_clock,safe];exact gate) run
          exact ⟨.press k :: path,ok⟩
      | wait d =>
        change score z (tail.foldl (motion w).step (gravity w b d)) = some t at run
        cases ok : legalCut b d with
        | false =>
          rw [show gravity w b d = b by simp [gravity,ok]] at run
          exact ih h gate run
        | true =>
          obtain ⟨ready,same|⟨on,locked,clock,target⟩⟩ := waited h w d live ok
          · obtain ⟨path,finish⟩ := ih same (.inr ready) run
            exact ⟨.wait d :: path,finish⟩
          · rw [stopped _ _ _ (by simp [State.done,locked])] at run
            refine ⟨[.wait d,.press .drop],?_⟩
            change score z (press w (gravity w a d) .drop) = some t
            rw [show press w (gravity w a d) .drop = lock w (gravity w a d)
              by simp [press,on,ready]]
            simp only [score,locked,target,show (lock w (gravity w a d)).locked = true from rfl,
              show (lock w (gravity w a d)).now = (gravity w b d).now from clock] at run ⊢
            exact run

-- The hash table lives inside one layer, so clock and gravity are part
-- of the mathematical key. Soft drop is chosen anew for every edge.
def mergeable (s : State) := s.safe.val ≤ 1 ∧ Regular s.body

instance (s : State) : Decidable (mergeable s) := by
  unfold mergeable Regular;dsimp only;infer_instance

def visitKey (s : State) : State :=
  let q := {s.square with soft:=false}
  if mergeable s then {q with safe:=0,body:={q.body with resets:=0}} else q

-- Exhibit the entire compressed class, not just identical entries.
theorem reset_key (s : State) (r : Fin 16) (safe : Fin 8)
    (regular : Regular s.body) (old : s.safe.val ≤ 1) (new : safe.val ≤ 1) :
    visitKey {s with body:={s.body with resets:=r},safe} = visitKey s := by
  have first : mergeable {s with body:={s.body with resets:=r},safe} := ⟨new,regular⟩
  have second : mergeable s := ⟨old,regular⟩
  simp only [visitKey,first,second,if_true];rfl

-- An uncompressed entry cannot collide with a compressed entry.
private theorem eligibility (s : State) : mergeable (visitKey s) ↔ mergeable s := by
  unfold visitKey;dsimp only
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => ⟨by dsimp only;decide,h.2⟩⟩
  · rfl

private theorem square_score (s : State) (z : Target) : score z s.square = score z s := by
  simp only [score,square_key];rfl

private theorem square_trace (w : World) (s : State) (z : Target) (l : List Action) :
    score z (l.foldl (motion w).step s.square) = score z (l.foldl (motion w).step s) := by
  rw [← square_score,square_run,square_score]

private theorem visit_trace (w : World) (z : Target) (l : List Action) (t : Nat)
    (key : visitKey a = visitKey b) (fewer : a.body.resets.val ≤ b.body.resets.val)
    (timer : 0 ≤ b.body.locking.units) (gate : b.now.val < t ∨ a.safe.val = 0)
    (run : score z (l.foldl (motion w).step b.square) = some t) :
    ∃ k : List Action, score z (k.foldl (motion w).step {a.square with soft:=b.soft}) = some t := by
  have iff : mergeable a ↔ mergeable b := by rw [← eligibility a,key,eligibility]
  by_cases ok : mergeable a
  · have active := iff.mp ok
    simp only [visitKey,ok,active,if_true] at key
    have timerEq : a.body.locking = b.body.locking := congrArg (fun s => s.body.locking) key
    have body : Better a.square.body b.square.body :=
      ⟨congrArg (fun s => s.body.pose) key,congrArg (fun s => s.body.y) key,
        congrArg (fun s => s.body.low) key,congrArg (fun s => s.body.spin) key,
        congrArg (fun s => s.body.turns) key,congrArg (fun s => s.body.total) key,
        fewer,by change 0 ≤ a.body.locking.units;rwa [timerEq],
        by change a.body.locking.units ≤ b.body.locking.units;rw [timerEq];exact Int.le_refl _,
        regular_window _ active.2⟩
    have ahead : Ahead {a.square with soft:=b.soft} b.square :=
      ⟨body,congrArg (fun s => s.now) key,congrArg (fun s => s.gravity) key,rfl,
        congrArg (fun s => s.held) key,congrArg (fun s => s.locked) key,
        congrArg (fun s => s.dead) key,ok.1⟩
    exact simulate w z t l ahead gate run
  · have off : ¬mergeable b := fun h => ok (iff.mpr h)
    simp only [visitKey,ok,off,if_false] at key
    have same : ({a.square with soft:=b.soft} : State) = b.square :=
      congrArg (fun s : State => {s with soft:=b.soft}) key
    exact ⟨l,by rwa [same]⟩

-- Any first lock strictly after this timestamp survives the replacement,
-- with the very same time, four cells, piece, Spin and Hold flag. At the
-- current timestamp it also survives if the retained node can hard drop.
-- The two repeat controllers need not agree: normalize, then realize.
theorem exact_visit (w : World) (p q : Game) (z : Target) (l : List Action) (t : Nat)
    (live : p.1.done = false) (key : visitKey p.1 = visitKey q.1)
    (fewer : p.1.body.resets.val ≤ q.1.body.resets.val)
    (timer : 0 ≤ q.1.body.locking.units) (gate : q.1.now.val < t ∨ p.1.safe.val = 0)
    (run : Run w q z l t) : ∃ k, Run w p z k t := by
  let trace := normalize (motion w) (repeatController w) q l
  have original : score z (trace.foldl (motion w).step q.1.square) = some t := by
    rw [square_trace];dsimp only [trace];rw [normalize_exact];exact run
  obtain ⟨k,ok⟩ := visit_trace w z trace t key fewer timer gate original
  let sync := if q.1.soft then Action.press .soft else .release .soft
  have same : (motion w).step p.1.square sync = {p.1.square with soft:=q.1.soft} := by
    have on : p.1.square.done = false := live
    dsimp only [sync]
    cases q.1.soft <;> simp [motion,Motion.step,press,on]
  refine ⟨realize (sync::k),?_⟩
  unfold Run Executes
  rw [realize_exact,← square_trace,List.foldl_cons,same]
  exact ok

-- The aligned first-lock search can therefore only improve the date.
theorem exact_optimal (w : World) (p q : Game) (z : Target) (l : List Action) (t : Nat)
    (aligned : p.1.now.val % 5 = 0) (live : p.1.done = false)
    (key : visitKey p.1 = visitKey q.1) (fewer : p.1.body.resets.val ≤ q.1.body.resets.val)
    (timer : 0 ≤ q.1.body.locking.units) (later : q.1.now.val < t)
    (found : search w q z = some (t,l)) : ∃ u k, search w p z = some (u,k) ∧ u ≤ t := by
  have run := allowed_run w q z l t (search_sound w q z t l found)
  obtain ⟨k,ok⟩ := exact_visit w p q z l t live key fewer timer (.inl later) run
  exact search_complete w p z t k ⟨[],by simp [openings,aligned],k,rfl,ok⟩

end FirstLock.Dominance
