import Physics
import Blocks

/- Restoring a snapshot does not synchronize its counters. Before the
   first record, both turn counters advance from their own offsets.
   After a record, pack a separate block for each possible turn count. -/
namespace FirstLock.CounterRange
open Space

variable {s q r : State}

def Old (s q : State) : Prop :=
  q.body.low = s.body.low ∧ ∃ n : Nat,
    q.body.turns.val = min 63 (s.body.turns.val+n) ∧
    q.body.total.val = min 31 (s.body.total.val+n) ∧ min 15 n ≤ q.body.resets.val

def Fresh (q : State) : Prop :=
  -2 ≤ signed q.body.low ∧ signed q.body.low ≤ 37 ∧
  min 15 q.body.turns.val ≤ q.body.resets.val ∧ min 31 q.body.turns.val ≤ q.body.total.val ∧
  signed q.body.pose.y - signed q.body.low ≤ 2*(q.body.turns.val:Int) ∧
  signed q.body.low - signed q.body.pose.y ≤ 2*(q.body.turns.val:Int)

def Same (q r : State) := q.body.low = r.body.low ∧ q.body.turns = r.body.turns ∧
  q.body.total = r.body.total ∧ q.body.resets = r.body.resets

-- The larger observed increment is a canonical witness even when both
-- counters saturated. It also lower-bounds the number of resets spent.
def delta (a b : Body) := max (b.turns.val-a.turns.val) (b.total.val-a.total.val)

private theorem Old.original (h : Old s q) :
    let d := delta s.body q.body
    q.body.turns.val = min 63 (s.body.turns.val+d) ∧
    q.body.total.val = min 31 (s.body.total.val+d) ∧ min 15 d ≤ q.body.resets.val := by
  obtain ⟨_,n,t,u,r⟩ := h
  dsimp only [delta];omega

private def resets (t : Nat) := 16 - min 15 t

def oldCode (s q : State) :=
  let d := delta s.body q.body
  offset resets d + (q.body.resets.val-min 15 d)

private theorem room (b : Body) (d : Nat) : b.resets.val-min 15 d < resets d := by
  unfold resets;omega

theorem old_lt (s q : State) : oldCode s q < 184 := by
  change oldCode s q < offset resets 64
  exact before (by unfold delta;omega) (room q.body _)

theorem old_inj (a : Old s q) (b : Old s r) (eq : oldCode s q = oldCode s r) : Same q r := by
  obtain ⟨t,u,x⟩ := a.original
  obtain ⟨v,w,y⟩ := b.original
  obtain ⟨d,z⟩ := same_block (room q.body _) (room r.body _) eq
  rw [d] at t u x z
  exact ⟨a.1.trans b.1.symm,Fin.ext (t.trans v.symm),Fin.ext (u.trans w.symm),Fin.ext (by omega)⟩

-- An unshifted decimal from the last fall cannot be below the record.
-- Saturated turns allow motion on either side, but fix total at 31.
inductive Phase where
  | any | decimal | saturated
  deriving DecidableEq

-- The two endpoints are the only reset counts that can carry a hot
-- timer into the air after the record was refreshed.
inductive Reset where
  | any | edge | middle

def Phase.accepts : Phase → State → Prop
  | .any, _ => True
  | .decimal, q => q.body.total.val < 31 ∧ signed q.body.low ≤ signed q.body.pose.y
  | .saturated, q => q.body.total.val = 31

def Reset.accepts : Reset → State → Prop
  | .any, _ => True
  | .edge, q => q.body.resets.val = 0 ∨ q.body.resets.val = 15
  | .middle, q => 0 < q.body.resets.val ∧ q.body.resets.val < 15

def Fits (p : Phase) (z : Reset) (q : State) := Fresh q ∧ p.accepts q ∧ z.accepts q

private def positions (p : Phase) (t : Nat) :=
  min 40 (match p with | .decimal => 2*t+1 | _ => 4*t+1)

private def totals (p : Phase) (t : Nat) := match p with
  | .any => 32 - min 31 t
  | .decimal => 31 - min 31 t
  | .saturated => 1

private def levels (z : Reset) (t : Nat) := match z with
  | .any => resets t
  | .edge => if t = 0 then 2 else 1
  | .middle => 15 - max 1 (min 15 t)

private def block (p : Phase) (z : Reset) (count : Nat → Nat) (t : Nat) :=
  count t * totals p t * levels z t

def width (p : Phase) (z : Reset) := offset (block p z (positions p)) 64

-- Intersect the turn envelope with the physical record range. In the
-- decimal phase the last fall already recorded any new low.
private def span (p : Phase) (y : Int) (t : Nat) :=
  let i := (y + 128).toNat
  let high := match p with | .decimal => i | _ => i + 2*t
  min 165 high + 1 - max 126 (i - 2*t)

-- Sum min(d,2*t) by subtracting the shortfall of turns t < ceil(d/2)
-- from a full d slots per turn. On this prefix totals = a - b*t.
-- The three moments sum (d-2*t) times 1, t and t² respectively.
private def shortfall (a b : Nat) (z : Reset) (d : Nat) :=
  let moments := fun n =>
    let s := n*(n-1)/2
    let q := s*(2*n-1)/3
    (d*n-2*s,d*s-2*q,d*q-2*s*s)
  let n := (d+1)/2
  let edge :=
    let (x,y,_) := moments n
    a*(x+d)-b*y
  let middle :=
    let (x,y,w) := moments (min 15 n)
    a*(15*x-y-d)-b*(15*y-w)
  match z with | .edge => edge | .middle => middle | .any => edge+middle

-- Share the same per-turn weight across all geometry bins. Verify the
-- closed form against the actual variable-width encoding on all 40 rows.
private def clipped (p : Phase) (z : Reset) (i : Nat) :=
  let weight := offset (block p z (fun _ => 1)) 64
  match p with
  | .decimal => (i+1)*weight - shortfall 31 1 z i
  | .saturated => 40*weight - shortfall 1 0 z i - shortfall 1 0 z (39-i)
  | .any => 40*weight - shortfall 32 1 z i - shortfall 32 1 z (39-i)

def rowWidth (p : Phase) (z : Reset) (y : Int) := clipped p z (y+2).toNat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
private theorem clipped_exact (p : Phase) (z : Reset) : ∀ i : Fin 40,
    clipped p z i.val = offset (block p z (span p (i.val-2 : Int))) 64 := by
  cases p <;> cases z <;> decide

private def low (q : State) :=
  q.body.low.val - max 126 (q.body.pose.y.val - 2*q.body.turns.val)

private def total (p : Phase) (q : State) := match p with
  | .saturated => 0
  | _ => q.body.total.val - min 31 q.body.turns.val

private def level (z : Reset) (q : State) := match z with
  | .any => q.body.resets.val - min 15 q.body.turns.val
  | .edge => if q.body.resets.val = 0 then 1 else 0
  | .middle => q.body.resets.val - max 1 (min 15 q.body.turns.val)

private def slot (p : Phase) (z : Reset) (q : State) :=
  let t := q.body.turns.val
  (low q * totals p t + total p q) * levels z t + level z q

def code (p : Phase) (z : Reset) (q : State) :=
  offset (block p z (positions p)) q.body.turns.val + slot p z q

def rowCode (p : Phase) (z : Reset) (q : State) :=
  offset (block p z (span p (signed q.body.pose.y))) q.body.turns.val + slot p z q

variable {p : Phase} {z : Reset}

private theorem Fits.level_lt (h : Fits p z q) : level z q < levels z q.body.turns.val := by
  have a := h.1.2.2.1
  have b := h.2.2
  cases z <;> simp only [level,levels,resets,Reset.accepts] at b ⊢
  all_goals repeat' first | omega | split

private theorem Fits.total_lt (h : Fits p z q) : total p q < totals p q.body.turns.val := by
  have a := h.1.2.2.2.1
  have b := h.2.1
  cases p <;> simp only [total,totals,Phase.accepts] at b ⊢ <;> omega

private theorem signed_val (y : Coord) : signed y = (y.val:Int)-128 := rfl

private theorem Fits.low_lt (h : Fits p z q) : low q < positions p q.body.turns.val := by
  obtain ⟨⟨a,b,_,_,c,d⟩,e,_⟩ := h
  cases p <;> simp only [low,positions,Phase.accepts,signed_val] at a b c d e ⊢ <;> omega

private theorem Fits.row_lt (h : Fits p z q) : low q < span p (signed q.body.pose.y) q.body.turns.val := by
  obtain ⟨⟨a,b,_,_,c,d⟩,e,_⟩ := h
  cases p <;> simp only [low,span,Phase.accepts,signed_val,Int.sub_add_cancel,Int.toNat_ofNat]
    at a b c d e ⊢ <;> omega

private theorem Fits.slot_lt (h : Fits p z q) {count : Nat → Nat} (lt : low q < count q.body.turns.val) :
    slot p z q < block p z count q.body.turns.val :=
  pair_lt (pair_lt lt h.total_lt) h.level_lt

theorem code_lt (h : Fits p z q) : code p z q < width p z :=
  before q.body.turns.isLt (h.slot_lt h.low_lt)

theorem rowCode_lt (h : Fits p z q) (bounds : -2 ≤ signed q.body.pose.y ∧ signed q.body.pose.y ≤ 37) :
    rowCode p z q < rowWidth p z (signed q.body.pose.y) := by
  let i : Fin 40 := ⟨(signed q.body.pose.y + 2).toNat, by
    have := Int.toNat_of_nonneg (show 0 ≤ signed q.body.pose.y + 2 by omega)
    omega⟩
  have eq : (i.val : Int) - 2 = signed q.body.pose.y := by
    simp only [i,Int.toNat_of_nonneg (show 0 ≤ signed q.body.pose.y + 2 by omega)];omega
  change rowCode p z q < clipped p z i.val
  rw [clipped_exact,eq]
  exact before q.body.turns.isLt (h.slot_lt h.row_lt)

private theorem restore (a : Fits p z q) (b : Fits p z r) (pose : q.body.pose = r.body.pose)
    (same : q.body.turns.val = r.body.turns.val ∧ slot p z q = slot p z r) : Same q r := by
  obtain ⟨turns,slots⟩ := same
  have lv := a.level_lt
  have tt := a.total_lt
  simp only [slot,turns] at lv tt slots
  obtain ⟨pair,resets⟩ := pair_inj lv b.level_lt slots
  obtain ⟨height,totals⟩ := pair_inj tt b.total_lt pair
  refine ⟨Fin.ext ?_,Fin.ext turns,Fin.ext ?_,Fin.ext ?_⟩
  · have x := a.1
    have y := b.1
    simp only [Fresh,low,pose,turns,signed_val] at x y height;omega
  · have u := a.1.2.2.2.1
    have v := b.1.2.2.2.1
    have x := a.2.1
    have y := b.2.1
    cases p <;> simp only [total,Phase.accepts,turns] at totals u x y <;> omega
  · have u := a.1.2.2.1
    have v := b.1.2.2.1
    have x := a.2.2
    have y := b.2.2
    cases z <;> simp only [level,Reset.accepts,turns] at resets u x y
    all_goals repeat' first | contradiction | omega | split at resets

theorem code_inj (a : Fits p z q) (b : Fits p z r) (pose : q.body.pose = r.body.pose)
    (eq : code p z q = code p z r) : Same q r :=
  restore a b pose (same_block (a.slot_lt a.low_lt) (b.slot_lt b.low_lt) eq)

theorem rowCode_inj (a : Fits p z q) (b : Fits p z r) (pose : q.body.pose = r.body.pose)
    (eq : rowCode p z q = rowCode p z r) : Same q r := by
  have left := a.slot_lt a.row_lt
  simp only [rowCode,pose] at left eq
  exact restore a b pose (same_block left (b.slot_lt b.row_lt) eq)

end FirstLock.CounterRange
