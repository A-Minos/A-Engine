import Lifetime
import HeightRange
import CounterRange

/- The restored record is arbitrary. Hold and a successful probe setting
   a new record both start at zero displacement, with a regular phase.
   From there only turns can increase the distance to the record. -/
namespace FirstLock.Altitude
open Scalar Dominance TurnTravel Agenda CounterRange

-- Keep the integer nudge: a zero remainder need not mean an integral y.
def decimalY (k : Int) :=
  let y := int k / 1000000
  if y.isInt then y + frac 1 1000000 else y

def Decimal (q : State) : Prop :=
  signed q.body.low ≤ signed q.body.pose.y ∧
  ∃ k : Int, k/1000000 + 1 = q.body.pose.row ∧ q.body.y = decimalY k

-- A kick rounds twice. Recover the old floor before adding the displacement.
private def seedAt (row : Int) (i : Nat) : Scalar :=
  if i = 5 then int row - frac 4 100 else
  let dy := (i:Int)-2
  int (row-1-dy) + frac 1 10 + int dy

def Seed (q : State) : Prop := ∃ i < 6, q.body.y = seedAt q.body.pose.row i

private def Young (q : State) : Prop := q.body.total.val < 31 → Decimal q ∨ Seed q

private def Within (g : World) (s : State) (b : Body) : Prop :=
  let q := {s with body:=b}
  Old s q ∨ Fresh q ∧ Active g b ∧ Interior b ∧ Young q

variable {g : World} {s q : State} {b c : Body}

-- The decoded values need not be distinct. Choose one valid index per y.
private noncomputable def index (f : Int → Nat → Scalar) (n : Nat) (q : State) : Nat := by
  let _ := Classical.propDecidable (∃ i < n, q.body.y = f q.body.pose.row i)
  exact if h : ∃ i < n, q.body.y = f q.body.pose.row i then Classical.choose h else n

private theorem indexed {f : Int → Nat → Scalar} {n : Nat}
    (h : ∃ i < n, q.body.y = f q.body.pose.row i) :
    index f n q < n ∧ q.body.y = f q.body.pose.row (index f n q) := by
  rw [index,dif_pos h];exact Classical.choose_spec h

private def decimalAt (row : Int) (i : Nat) := decimalY ((row-1)*1000000 + i)

noncomputable def decimalCode : State → Nat := index decimalAt 1000000
noncomputable def seedCode : State → Nat := index seedAt 6

private theorem Decimal.indexed (h : Decimal q) :
    decimalCode q < 1000000 ∧ q.body.y = decimalAt q.body.pose.row (decimalCode q) := by
  obtain ⟨_,k,row,y⟩ := h
  apply Altitude.indexed
  have digit := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide : (1000000:Int) ≠ 0))
  refine ⟨(k%1000000).toNat,by omega,?_⟩
  rw [y,decimalAt];congr 1;omega

theorem decimal_lt (h : Decimal q) : decimalCode q < 1000000 := h.indexed.1
theorem seed_lt (h : Seed q) : seedCode q < 6 := (indexed h).1

theorem decimal_inj {q r : State} (a : Decimal q) (b : Decimal r) (pose : q.body.pose = r.body.pose)
    (code : decimalCode q = decimalCode r) : q.body.y = r.body.y := by
  rw [a.indexed.2,pose,code,b.indexed.2]

theorem seed_inj {q r : State} (a : Seed q) (b : Seed r) (pose : q.body.pose = r.body.pose)
    (code : seedCode q = seedCode r) : q.body.y = r.body.y := by
  unfold seedCode at code
  rw [(indexed a).2,pose,code,(indexed b).2]

theorem Seed.kicked (height : ∃ dy : Int, -2 ≤ dy ∧ dy ≤ 2 ∧
    q.body.y = int (q.body.pose.row-1-dy) + frac 1 10 + int dy) : Seed q := by
  obtain ⟨dy,lo,hi,y⟩ := height
  have shift := Int.toNat_of_nonneg (show 0 ≤ dy+2 by omega)
  refine ⟨(dy+2).toNat,by omega,?_⟩
  simp only [seedAt,if_neg (show (dy+2).toNat ≠ 5 by omega),shift,Int.add_sub_cancel,y]

private theorem start (h : Active g b) (inside : Interior b) (low : b.low = b.pose.y) (zero : b.turns = 0)
    (young : Young {s with body:=b}) : Within g s b := by
  have range := PoseRange.clear_y (w:=g) h.1
  refine Or.inr ⟨?_,h,inside,young⟩
  simp only [Fresh,low,zero];omega

-- A successful step without a record cannot end below the old low,
-- even when a preceding downward kick put the pose below it.
private theorem Within.fall (h : Within g s b) (valid : Reach.Valid g b) {d : Scalar}
    (pos : 0 < d) (small : d ≤ 1) (ok : fallStep g b d = some c) :
    Within g s c ∧ Reach.Valid g c := by
  obtain ⟨⟨lo,hi⟩,height,inside,free,_⟩ := Reach.normalized valid.band pos small ok
  have active := regular_active (b:=c) (w:=g) free (interior_regular c inside)
  have decimal (above : signed c.low ≤ signed c.pose.y) : Young {s with body:=c} := by
    let k := ((b.y+d)*1000000 + frac 1 2).floor
    have out : Inside c.y (k/1000000+1) := by rw [height];exact unscale k lo hi
    exact fun _ => .inl ⟨above,k,out.cell.2.1.symm.trans (Inside.cell inside).2.1,height⟩
  refine ⟨?_,Reach.restored active.1 (Window.cell active.good).2.1⟩
  rcases (Natural.Power.record active ok).2 with ⟨_,low,t,_⟩|⟨above,low,t,r⟩
  · exact start active inside low t (decimal (by rw [low];exact Int.le_refl _))
  have u : c.total = b.total := by
    unfold fallStep at ok
    cases e : fallMotion g b.pose b.y d with
    | none => rw [e] at ok;cases ok
    | some pair =>
      obtain ⟨p,y⟩ := pair
      rw [e] at ok
      rw [← (show b.recordFall p y = c from Option.some.inj ok)]
      unfold Body.recordFall;split <;> rfl
  rcases h with old|⟨fresh,prev,_⟩
  · left;simpa only [Old,low,t,r,u] using old
  have down : signed c.pose.y ≤ signed b.pose.y := by
    cases floor : grounded g.board b.pose with
    | true => rw [supported g b prev.good floor d] at ok;cases ok
    | false =>
      obtain ⟨a,e,_,_,whereTo⟩ := clear_step prev floor d pos small
      rw [ok] at e;cases e
      rcases whereTo with ⟨_,stay⟩|⟨move,_⟩
      · rw [stay];exact Int.le_refl _
      · have range := PoseRange.clear_y (w:=g) prev.1
        rw [move,show signed (b.pose.move 0 (-1)).y = signed b.pose.y + (-1) from
          signed_coord _ (by omega) (by omega)]
        omega
  refine Or.inr ⟨?_,active,inside,decimal (by rwa [low])⟩
  simp only [Fresh,low,t,r,u] at fresh ⊢;omega

private theorem Within.slammed (h : Within g s b) (valid : Reach.Valid g b) (n : Nat) :
    Within g s (slam g n b) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    rw [slam];split
    · exact h
    · obtain ⟨next,legal⟩ := h.fall (d:=1) valid (by decide) (by decide) ‹_›
      exact ih next legal

private theorem Within.instant (h : Within g s b) (valid : Reach.Valid g b) (q : State) :
    Within g s (if g.instant q then slam g 41 b else b) := by
  split
  · exact h.slammed valid 41
  · exact h

private theorem Within.delay (h : Within g s b) : Within g s b.resetDelay := by
  unfold Body.resetDelay;split <;> exact h

private theorem Within.shifted (h : Within g s q.body) (valid : Reach.Valid g q.body) (dx : Int) :
    Within g s (shift g q dx).body := by
  simp only [shift];split
  · exact h
  · rename_i free
    let a := {q.body.moved with pose:=q.body.pose.move dx 0,spin:=Spin.plain}
    have legal : Reach.Valid g a := by
      refine ⟨Bool.eq_false_iff.mpr free,?_,?_⟩ <;>
        simp only [Reach.Band,a,Body.moved,row_side] <;> first | exact valid.band | exact valid.fresh
    refine Within.delay (Within.instant ?_ legal q)
    rcases h with ⟨low,n,t,u,r⟩|⟨fresh,active,inside,young⟩
    · exact .inl ⟨low,n,t,u,by dsimp only at r;simp only [a,Body.moved,cap];omega⟩
    · refine .inr ⟨?_,⟨legal.free,?_⟩,?_,?_⟩
      · simp only [Fresh,a,Body.moved,cap,Pose.move,Pose.make,Int.add_zero,restore_coord] at fresh ⊢
        omega
      · simp only [a,Body.moved,row_side];exact active.2
      · simp only [Interior,a,Body.moved,row_side];exact inside
      · simpa only [Young,Decimal,Seed,a,Body.moved,row_side,Pose.move,Pose.make,Int.add_zero,
          restore_coord,Pose.row] using young

-- Nonintegral active heights cannot carry either sign of zero.
private theorem in_place (h : Active g b) : b.y + int 0 = b.y := by
  have cell := Window.cell h.good
  have band := (Reach.restored (w:=g) h.1 cell.2.1).band
  have range := row_range b.pose
  have small : b.y.units.natAbs < 2^1106 := by
    simp only [Reach.Band,scale,Nat.reducePow] at band ⊢;omega
  have same := zero_translation b.y small
  apply HeightRange.raw_eq same
  intro z
  have whole := cell.2.2
  simp [isInt,← same,z] at whole

private theorem turn_young (h : Active g b) {r : Rotation} {p : Pose} {n : Nat}
    (ok : turn g.board b.pose r = some (p,n))
    (same : n ≤ 1 → p.y = b.pose.y)
    (young : Young {s with body:=b}) : Young {s with body:=b.turn g p n} := by
  intro age
  have early : b.total.val < 31 := by
    simp only [Body.turn,Body.resetDelay,cap] at age
    split at age <;> dsimp only at age <;> omega
  have cell := Window.cell h.good
  have kind := kind_turn _ _ _ _ _ ok
  by_cases first : n ≤ 1
  · have low : (b.turn g p n).low = b.low := by
      simp only [Body.turn,Body.resetDelay];split <;> rfl
    have height : (b.turn g p n).y = b.y := by
      simp only [Body.turn,(after_delay _).2.2,decide_eq_false (show ¬n>1 by omega),
        Bool.false_and,Bool.false_eq_true,if_false,same first,Int.sub_self,in_place h]
    have pose : (b.turn g p n).pose = p := (after_delay _).1
    simpa only [Decimal,Seed,low,height,pose,Pose.row,kind,same first] using young early
  · have valid := Reach.restored (w:=g) h.1 cell.2.1
    have real : turn g.board b.pose r b.lowerKick = some (p,n) := by rwa [h.good.kick]
    have pose : (b.turn g p n).pose = p := (after_delay _).1
    right;apply Seed.kicked;dsimp only;rw [pose]
    exact (Reach.reset_height valid real (by simp;omega)).2

private theorem Within.rotated (h : Within g s q.body) (r : Rotation) :
    Within g s (rotate g q r).body := by
  simp only [rotate];split
  · exact h
  · rename_i p n ok
    rcases h with ⟨low,k,t,u,resets⟩|⟨fresh,active,inside,young⟩
    · unfold Body.turn;apply Within.delay
      left;refine ⟨low,k+1,?_⟩
      dsimp only at t u resets
      simp only [Body.moved,cap];omega
    · rw [active.good.kick] at ok
      obtain ⟨_,_,same,delta⟩ := Reach.tests active.1 ok
      simp only [Bool.false_eq_true,if_false,Int.sub_zero] at delta
      have next := turned active r p n ok
      have range := PoseRange.clear_y (w:=g) next.1
      simp only [Body.turn,(after_delay _).1] at range
      refine Or.inr ⟨?_,next,(interior_turn g _ inside r p n ok).1,turn_young active ok same young⟩
      simp only [Fresh,Body.turn,Body.resetDelay,Body.moved,cap] at fresh ⊢
      split <;> dsimp only <;> omega

private theorem Within.swapped (h : Within g s q.body) : Within g s (swap g q).body := by
  unfold swap;split
  · exact h
  · split
    · exact h
    · rename_i p hit
      have free : blocked g.board p = false := by
        cases e : g.replacement with
        | none => simp [e] at hit
        | some k =>
          rw [e] at hit
          change spawn g.board k g.lastClear = some p at hit
          unfold spawn at hit
          simpa using (Reach.found hit).2
      let a : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
      have active : Active g a := regular_active free (interior_regular a (interior_spawn p))
      have young : Young {s with body:=a} := fun _ => .inr ⟨5,by decide,rfl⟩
      exact Within.instant (start active (interior_spawn p) rfl rfl young)
        (Reach.restored free (interior_spawn p).cell.2.1) q

private theorem Within.pressed (h : Within g s q.body) (valid : Reach.Valid g q.body) (k : Key) :
    Within g s (press g q k).body := by
  unfold press;split
  · exact h
  · cases k with
    | left | right => exact h.shifted valid _
    | cw | half | ccw => exact h.rotated _
    | hold => exact h.swapped
    | soft => exact h
    | drop =>
      dsimp only;split
      · exact h
      · exact h.slammed valid 41

private theorem Within.descended (h : Within g s q.body) (valid : Reach.Valid g q.body)
    (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Within g s (descend g dt force n d q).body := by
  induction n generalizing q d with
  | zero => exact h
  | succ n ih =>
    rw [descend];split
    · exact h
    · rename_i pos
      dsimp only
      let step := if d < 1 then d else 1
      have range : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
        · decide
      cases e : fallStep g q.body step with
      | none =>
        dsimp only;split
        · let a := {q.body with locking:=q.body.locking+dt}
          exact Within.slammed (b:=a) h ⟨valid.free,valid.band,valid.fresh⟩ 41
        · exact h
      | some b =>
        obtain ⟨next,legal⟩ := h.fall valid range.1 range.2 e
        dsimp only;apply ih
        · split <;> exact next
        · split <;> exact ⟨legal.free,legal.band,legal.fresh⟩

private theorem Within.step (h : Within g s q.body) (valid : Reach.Valid g q.body) (a : Action) :
    Within g s ((motion g).step q a).body := by
  cases a with
  | press k => exact h.pressed valid k
  | release k => cases k <;> simp only [motion,Motion.step] <;> first | exact h | split <;> exact h
  | wait d =>
    change Within g s (gravity g q d).body
    unfold gravity;split
    · exact h
    · let r := {q with now:=Fin.ofNat' (endTick q d) (by decide),safe:=cap 7 (q.safe.val-1)}
      dsimp only;split <;> exact Within.descended (q:=r) h valid _ _ _ _

private theorem physical (h : Reach.Valid g s.body) (l : List Action) :
    Old s (play g s l) ∨ Fresh (play g s l) ∧ Active g (play g s l).body ∧
      Interior (play g s l).body ∧ Young (play g s l) := by
  have run (q : State) (valid : Reach.Valid g q.body) (known : Within g s q.body) :
      Within g s (play g q l).body := by
    induction l generalizing q with
    | nil => exact known
    | cons a _ ih => exact ih _ (Reach.step valid a).valid (known.step valid a)
  exact run s h (Or.inl ⟨rfl,0,by dsimp only;omega⟩)

theorem reaches (h : Lifetime.Source g s) (l : List Action) :
    Old s (play g s l) ∨ Fresh (play g s l) :=
  (physical h.valid l).imp_right And.left

theorem active (h : Lifetime.Source g s) (l : List Action) (new : ¬Old s (play g s l)) :
    Active g (play g s l).body :=
  ((physical h.valid l).resolve_left new).2.1

-- The weaker Active window alone need not pass the runtime regularity test.
theorem regular (h : Lifetime.Source g s) (l : List Action) (new : ¬Old s (play g s l)) :
    Regular (play g s l).body :=
  interior_regular _ ((physical h.valid l).resolve_left new).2.2.1

theorem phase (h : Lifetime.Source g s) (l : List Action) (new : ¬Old s (play g s l))
    (young : (play g s l).body.total.val < 31) :
    Decimal (play g s l) ∨ Seed (play g s l) :=
  ((physical h.valid l).resolve_left new).2.2.2 young

end FirstLock.Altitude
