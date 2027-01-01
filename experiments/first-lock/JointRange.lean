import ContactHistory
import Inherited
import MaskedVisit

/- Count alternatives by addition, and multiply only within a single
   alternative. The maps are proof witnesses; the search stores raw keys.
   They need only distinguish live paths from the same root at one cut. -/
namespace FirstLock.Capacity
open Agenda CounterRange Lifetime Space

variable {w : World} {s q r : State}

def Reachable (w : World) (s q : State) := q.done = false ∧ ∃ l, play w s l = q

private def Packed (w : World) (s : State) (D : State → Prop)
    (R : State → State → Prop) (n : Nat) :=
  ∃ f : State → Nat,
    (∀ {q}, Reachable w s q → D q → f q < n) ∧
    (∀ {q r}, Reachable w s q → Reachable w s r → q.now = r.now → D q → D r → f q = f r → R q r)

variable {D E : State → Prop} {R : State → State → Prop} {n m : Nat}

-- Assign overlaps to the first block. This also handles a restored
-- snapshot whose counters happen to agree with those of a new record.
private theorem Packed.sum (a : Packed w s D R n) (b : Packed w s E R m) :
    Packed w s (fun q => D q ∨ E q) R (n+m) := by
  let _ : DecidablePred D := fun q => Classical.propDecidable (D q)
  obtain ⟨f,bf,rf⟩ := a
  obtain ⟨g,bg,rg⟩ := b
  refine ⟨fun q => if D q then f q else n+g q,?_,?_⟩
  · intro q live h;dsimp only;split
    · exact Nat.lt_of_lt_of_le (bf live ‹_›) (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (bg live (h.resolve_left ‹_›)) _
  · intro q r l k time x y eq
    dsimp only at eq;split at eq <;> split at eq
    · exact rf l k time ‹_› ‹_› eq
    · have := bf l ‹_›;omega
    · have := bf k ‹_›;omega
    · exact rg l k time (x.resolve_left ‹_›) (y.resolve_left ‹_›) (Nat.add_left_cancel eq)

variable {mask : Bool}

-- Even a fresh-looking snapshot may have inherited counters. Only a
-- trace outside Old is known to pass both regularity guards in Exact.
private def Height (mask : Bool) (s q r : State) :=
  q.body.y = r.body.y ∨
    mask ∧ ¬Old s q ∧ ¬Old s r ∧ FirstLock.Phase.masked q.body.y = FirstLock.Phase.masked r.body.y

private def Spatial (mask : Bool) (s q r : State) :=
  q.body.pose = r.body.pose ∧ Height mask s q r ∧ q.body.spin = r.body.spin ∧
  q.held = r.held ∧ Same q r

private def PerPiece (mask : Bool) (s q r : State) := q.held = r.held → Spatial mask s q r

-- Apply the Hold factor once for a whole group of alternatives. Only
-- pieces that can be T need the extra Full-spin branch.
private def enabled (w : World) (s : State) (onlyT held : Bool) :=
  (if held then s.held || w.replacement.isSome else !s.held) &&
  (!onlyT || Reach.owner w s held == .t)

def copies (w : World) (s : State) (onlyT : Bool) :=
  (enabled w s onlyT false).toNat + (enabled w s onlyT true).toNat

private theorem Packed.sides (a : Packed w s D (PerPiece mask s) n) (h : Source w s)
    (onlyT : Bool) (kind : ∀ {q}, D q → onlyT → q.body.pose.piece = .t) :
    Packed w s D (Spatial mask s) (n * copies w s onlyT) := by
  let use := enabled w s onlyT
  have allowed {q} (l : Reachable w s q) (d : D q) : use q.held := by
    obtain ⟨_,path,rfl⟩ := l
    have t := Reach.trace h.valid path
    have first := t.held
    have next := t.kind
    apply (Bool.and_eq_true ..).mpr
    constructor
    · cases u : s.held <;> cases v : (play w s path).held <;>
        simp [u,v] at first next ⊢ <;> simp [next]
    · cases on : onlyT
      · rfl
      · simp only [Bool.not_true,Bool.false_or,beq_iff_eq]
        exact t.owned.symm.trans (kind d on)
  let tag := fun q : State => if q.held then (use false).toNat else 0
  have bound {q} (e : use q.held) : tag q < copies w s onlyT := by
    change tag q < (use false).toNat + (use true).toNat
    cases held : q.held <;> rw [held] at e <;> simp [tag,held,e] <;> omega
  obtain ⟨f,bf,rf⟩ := a
  refine ⟨fun q => f q * copies w s onlyT + tag q,?_,?_⟩
  · intro q l d;exact pair_lt (bf l d) (bound (allowed l d))
  · intro q r l k time x y eq
    have u := allowed l x
    have v := allowed k y
    obtain ⟨pos,bits⟩ := pair_inj (bound u) (bound v) eq
    apply rf l k time x y pos
    cases left : q.held <;> cases right : r.held <;> try rfl
    · rw [left] at u;simp [tag,left,right,u] at bits
    · rw [right] at v;simp [tag,left,right,v] at bits

private def On (k : Kind) (D : State → Prop) (q : State) := D q ∧ q.body.pose.piece = k

-- Held fixes the piece. Sum the tracks for that piece before taking a
-- maximum: the widest edge and the most supported poses need not coexist.
private theorem Packed.kinds (h : Source w s) (cost : Kind → Nat)
    (le : ∀ k, cost k ≤ n) (group : ∀ k, Packed w s (On k D) (PerPiece mask s) (cost k)) :
    Packed w s D (PerPiece mask s) n := by
  let f := fun k => Classical.choose (group k)
  refine ⟨fun q => f q.body.pose.piece q,?_,?_⟩
  · intro q l a
    exact Nat.lt_of_lt_of_le ((Classical.choose_spec (group _)).1 l ⟨a,rfl⟩) (le _)
  · intro q r l m time a b eq held
    have kind : q.body.pose.piece = r.body.pose.piece := by
      obtain ⟨_,i,rfl⟩ := l
      obtain ⟨_,j,rfl⟩ := m
      rw [(Reach.trace h.valid i).owned,(Reach.trace h.valid j).owned,held]
    dsimp only at eq
    rw [kind] at eq
    exact (Classical.choose_spec (group _)).2 l m time ⟨a,kind⟩ ⟨b,rfl⟩ eq held

-- Restored and inherited states do not have a fresh record to clip.
private theorem positions (h : Source w s) :
    Packed w s (fun _ => True)
      (fun q r => q.held = r.held → q.body.pose = r.body.pose ∧ q.body.y = r.body.y)
      (PoseRange.weightedWidth false) := by
  refine ⟨fun q => PoseRange.weighted false q.body.pose (HeightRange.code s q),?_,?_⟩
  · rintro _ ⟨_,l,rfl⟩ _
    exact PoseRange.weighted_lt false (Reach.trace h.valid l).valid.free (HeightRange.bound w s l h.valid)
  · rintro _ _ ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ _ _ _ eq held
    have left := Reach.trace h.valid i
    have right := Reach.trace h.valid j
    obtain ⟨pose,y⟩ := PoseRange.weighted_inj false (by rw [left.owned,right.owned,held])
      left.valid.free right.valid.free (by simp) (by simp) (HeightRange.bound w s i h.valid)
      (HeightRange.bound w s j h.valid) eq
    exact ⟨pose,HeightRange.injective w s i j h.valid pose y⟩

private def Shape (w : World) (p : CounterRange.Phase) (ground : Bool) (q : State) :=
  (ground → grounded w.board q.body.pose) ∧ (p = .decimal → Altitude.Decimal q)

-- On these branches the board and pose determine the spin. For an
-- unsaturated kick that changes the verdict, use the seed branch instead.
private def Family (w : World) (p : CounterRange.Phase) (z : Reset) (ground : Bool)
    (spin : Pose → Spin) (q : State) :=
  Shape w p ground q ∧ Fits p z q ∧ q.body.spin = spin q.body.pose

private def New (s : State) (D : State → Prop) (q : State) := D q ∧ ¬Old s q

private def price (mask : Bool) (p : CounterRange.Phase) (z : Reset) (k : Kind) (y : Int) :=
  let row := (k.origin-y).toNat
  (if p = .decimal then 1000000 else if mask then MaskedHeight.width row else PoseRange.heightWidth row) *
    rowWidth p z y

private def size (mask : Bool) (p : CounterRange.Phase) (z : Reset) (a : PoseRange.Layout) :=
  PoseRange.rowTotal a (price mask p z)

-- Decode the exclusive pose first; only then do we know the radix of
-- the joint height/record word.
private theorem profile (h : Source w s) (p : CounterRange.Phase) (z : Reset)
    (a : PoseRange.Layout) (k : Kind)
    (facts : ∀ {q}, D q → Fits p z q ∧ (p = .decimal → Altitude.Decimal q) ∧ a.support w.board q.target)
    (spin : ∀ {q r}, D q → D r → q.body.pose = r.body.pose →
      (a = .edge → (q.body.spin = .plain ↔ r.body.spin = .plain)) → q.body.spin = r.body.spin) :
    Packed w s (On k (New s D)) (PerPiece mask s) (size mask p z a k) := by
  let height := fun q => if p = .decimal then Altitude.decimalCode q
    else if mask then MaskedHeight.code s q else HeightRange.code s q
  let word := fun q => height q * rowWidth p z (signed q.body.pose.y) + rowCode p z q
  have small {q} (l : Reachable w s q) (d : D q) :
      word q < price mask p z q.body.pose.piece (signed q.body.pose.y) := by
    obtain ⟨_,i,rfl⟩ := l
    apply pair_lt _ (rowCode_lt (facts d).1 (PoseRange.clear_y (Reach.trace h.valid i).valid.free))
    by_cases dec : p = .decimal
    · simpa only [height,if_pos dec] using Altitude.decimal_lt ((facts d).2.1 dec)
    · simp only [height,if_neg dec]
      split
      · exact MaskedHeight.bound w s i h.valid
      · exact HeightRange.bound w s i h.valid
  refine ⟨fun q => PoseRange.rowIndex a (price mask p z) q.target (word q),?_,?_⟩
  · intro q l d
    have room := small l d.1.1
    obtain ⟨_,i,rfl⟩ := l
    rw [← d.2]
    exact PoseRange.rowIndex_lt (t:=(play w s i).target) a (price mask p z) (Reach.trace h.valid i).valid.free room
  · intro q r l m _ x y eq held
    have bx := small l x.1.1
    have by' := small m y.1.1
    obtain ⟨_,i,rfl⟩ := l
    obtain ⟨_,j,rfl⟩ := m
    obtain ⟨fx,dx,gx⟩ := facts x.1.1
    obtain ⟨fy,dy,gy⟩ := facts y.1.1
    obtain ⟨pose,plain,pair⟩ := PoseRange.rowIndex_inj (t:=(play w s i).target) (u:=(play w s j).target)
      a (price mask p z) (x.2.trans y.2.symm)
      (Reach.trace h.valid i).valid.free (Reach.trace h.valid j).valid.free gx gy bx by' eq
    have hx := rowCode_lt fx (PoseRange.clear_y (Reach.trace h.valid i).valid.free)
    dsimp only [State.target] at pose
    simp only [word,pose] at hx pair
    obtain ⟨raw,hist⟩ := pair_inj hx (rowCode_lt fy (PoseRange.clear_y (Reach.trace h.valid j).valid.free)) pair
    refine ⟨pose,?_,spin x.1.1 y.1.1 pose plain,held,rowCode_inj fx fy pose hist⟩
    dsimp only [height] at raw;split at raw
    · exact .inl (Altitude.decimal_inj (dx ‹_›) (dy ‹_›) pose raw)
    split at raw
    · exact .inr ⟨‹_›,x.1.2,y.1.2,MaskedHeight.injective w s i j h.valid pose raw⟩
    · exact .inl (HeightRange.injective w s i j h.valid pose raw)

private theorem family (h : Source w s) (p : CounterRange.Phase) (z : Reset) (ground : Bool)
    (spin : Pose → Spin) (k : Kind) :
    Packed w s (On k (New s (Family w p z ground spin))) (PerPiece mask s) (size mask p z (.single ground) k) :=
  profile h p z (.single ground) k (fun a => ⟨a.2.1,a.1.2,a.1.1⟩)
    (fun a b pose _ => by rw [a.2.2,b.2.2,pose])

-- Restoration and kicks are exceptions to the usual post-fall product.
private def Fixed (s q : State) := q.target = s.target ∧ Fresh q
private def Seed (q : State) := Altitude.Seed q ∧ Fresh q

private def oldSize := PoseRange.weightedWidth false * 3 * 184
private def fixedSize := PoseRange.heightWidth 0 * CounterRange.width .any .any
private def seedSize := PoseRange.placements false * 3 * 6 * CounterRange.width .any .any

private theorem original (h : Source w s) : Packed w s (Old s) (PerPiece mask s) oldSize := by
  obtain ⟨f,bound,restore⟩ := positions h
  refine ⟨fun q => (f q*3+PoseRange.spinId q.body.spin)*184+oldCode s q,?_,?_⟩
  · intro q l _
    exact pair_lt (pair_lt (bound l trivial) (PoseRange.spinId_lt _)) (old_lt s q)
  · intro q r l k time a b eq held
    obtain ⟨both,hist⟩ := pair_inj (old_lt s q) (old_lt s r) eq
    obtain ⟨pos,spin⟩ := pair_inj (PoseRange.spinId_lt _) (PoseRange.spinId_lt _) both
    obtain ⟨pose,y⟩ := restore l k time trivial trivial pos held
    exact ⟨pose,.inl y,PoseRange.spinId_inj spin,held,old_inj a b hist⟩

private theorem anyHistory (a : Fresh q) : Fits .any .any q := ⟨a,trivial,trivial⟩

private theorem fixed (h : Source w s) : Packed w s (Fixed s) (Spatial mask s) fixedSize := by
  refine ⟨fun q => HeightRange.code s q*CounterRange.width .any .any + CounterRange.code .any .any q,?_,?_⟩
  · rintro _ ⟨_,l,rfl⟩ a
    exact pair_lt (Nat.lt_of_lt_of_le (HeightRange.bound w s l h.valid) (PoseRange.heightWidth_anti (Nat.zero_le _)))
      (code_lt (anyHistory a.2))
  · rintro _ _ ⟨_,l,rfl⟩ ⟨_,k,rfl⟩ _ a b eq
    obtain ⟨y,hist⟩ := pair_inj (code_lt (anyHistory a.2)) (code_lt (anyHistory b.2)) eq
    obtain ⟨pose,spin,held⟩ := Target.mk.inj (a.1.trans b.1.symm)
    exact ⟨pose,.inl (HeightRange.injective w s l k h.valid pose y),spin,held,
      code_inj (anyHistory a.2) (anyHistory b.2) pose hist⟩

private theorem seeds (h : Source w s) : Packed w s Seed (PerPiece mask s) seedSize := by
  refine ⟨fun q => ((PoseRange.index false q.body.pose*3 + PoseRange.spinId q.body.spin)*6 +
    Altitude.seedCode q)*CounterRange.width .any .any + CounterRange.code .any .any q,?_,?_⟩
  · rintro _ ⟨_,l,rfl⟩ a
    exact pair_lt (pair_lt (pair_lt (PoseRange.index_lt false (Reach.trace h.valid l).valid.free)
      (PoseRange.spinId_lt _)) (Altitude.seed_lt a.1)) (code_lt (anyHistory a.2))
  · rintro _ _ ⟨_,l,rfl⟩ ⟨_,k,rfl⟩ _ a b eq held
    obtain ⟨xy,hist⟩ := pair_inj (code_lt (anyHistory a.2)) (code_lt (anyHistory b.2)) eq
    obtain ⟨target,y⟩ := pair_inj (Altitude.seed_lt a.1) (Altitude.seed_lt b.1) xy
    obtain ⟨pos,spin⟩ := pair_inj (PoseRange.spinId_lt _) (PoseRange.spinId_lt _) target
    have left := Reach.trace h.valid l
    have right := Reach.trace h.valid k
    have pose := PoseRange.index_inj false (by rw [left.owned,right.owned,held])
      left.valid.free right.valid.free (by simp) (by simp) pos
    exact ⟨pose,.inl (Altitude.seed_inj a.1 b.1 pose y),PoseRange.spinId_inj spin,held,
      code_inj (anyHistory a.2) (anyHistory b.2) pose hist⟩

-- If the snapshot timer has never been cleared, Hold is known and
-- only 97 combinations of record and counters remain.
private def Kept (w : World) (s q : State) :=
  ∃ l, play w s l = q ∧ Inherited.Unbroken w s l

private def keptSize := PoseRange.weightedWidth false * 3 * Inherited.width

private theorem inherited (h : Source w s) :
    Packed w s (Kept w s) (Spatial mask s) (if s.body.locking = 0 then 0 else keptSize) := by
  split
  · rename_i zero
    have none {q} (a : Kept w s q) : False := by
      obtain ⟨l,_,unbroken⟩ := a
      exact unbroken ⟨[],l,rfl,zero⟩
    exact ⟨fun _ => 0, fun _ a => False.elim (none a), fun _ _ _ a => False.elim (none a)⟩
  obtain ⟨f,bound,restore⟩ := positions h
  refine ⟨fun q => (f q*3+PoseRange.spinId q.body.spin)*Inherited.width + Inherited.code s q,?_,?_⟩
  · intro q l _
    exact pair_lt (pair_lt (bound l trivial) (PoseRange.spinId_lt _)) (Inherited.bound s q)
  · intro q r l k time a b eq
    obtain ⟨both,hist⟩ := pair_inj (Inherited.bound s q) (Inherited.bound s r) eq
    obtain ⟨pos,spin⟩ := pair_inj (PoseRange.spinId_lt _) (PoseRange.spinId_lt _) both
    have atPose := restore l k time trivial trivial pos
    obtain ⟨i,rfl,first⟩ := a
    obtain ⟨j,rfl,second⟩ := b
    have held := (Inherited.held h l.1 first).trans (Inherited.held h k.1 second).symm
    obtain ⟨pose,y⟩ := atPose held
    exact ⟨pose,.inl y,PoseRange.spinId_inj spin,held,Inherited.injective h l.1 first k.1 second pose hist⟩

-- At either reset endpoint a plain pose can be anywhere. Fold a second
-- verdict into the slots immediately below supported poses.
private def Edge (w : World) (p : CounterRange.Phase) (spin : Pose → Spin) (q : State) :=
  Fits p .edge q ∧ (p = .decimal → Altitude.Decimal q) ∧
  (q.body.spin ≠ .plain → grounded w.board q.body.pose ∧ q.body.spin = spin q.body.pose)

private theorem edge (h : Source w s) (p : CounterRange.Phase) (spin : Pose → Spin) (k : Kind) :
    Packed w s (On k (New s (Edge w p spin))) (PerPiece mask s) (size mask p .edge .edge k) := by
  apply profile h p .edge .edge k (fun a => ⟨a.1,a.2.1,fun e => (a.2.2 e).1⟩)
  intro q r a b pose same
  have plain := same rfl
  by_cases quiet : q.body.spin = .plain
  · exact quiet.trans (plain.mp quiet).symm
  · have other := fun x => quiet (plain.mpr x)
    exact (a.2.2 quiet).2.trans ((congrArg spin pose).trans (b.2.2 other).2.symm)

private def Tracks (w : World) (p : CounterRange.Phase) (spin : Pose → Spin) (q : State) :=
  Edge w p spin q ∨ Family w p .middle true (fun _ => .plain) q ∨ Family w p .middle true spin q

private def trackSize (mask : Bool) (p : CounterRange.Phase) (k : Kind) :=
  let mid := size mask p .middle (.single true) k
  size mask p .edge .edge k + (mid + mid)

private theorem tracks (h : Source w s) (p : CounterRange.Phase) (spin : Pose → Spin)
    (le : ∀ k, trackSize mask p k ≤ n) : Packed w s (New s (Tracks w p spin)) (PerPiece mask s) n := by
  apply Packed.kinds h (trackSize mask p) le
  intro k
  have group := (edge (mask:=mask) h p spin k).sum
    ((family h p .middle true (fun _ => .plain) k).sum (family h p .middle true spin k))
  unfold On New Tracks
  simpa only [On,New,or_and_right] using group

-- Sum the finite profiles only here. The remainder of the search
-- budget reduces using four scalars, not 40 rows × 64 turn counts.
private def decimalSize := 42131654000000
private def saturatedSize (mask : Bool) := if mask then 5562042205172 else 20014299190910
private def fullSize (mask : Bool) := if mask then 2763508937640 else 9928850784890
private def coldSize (mask : Bool) := if mask then 66786149485440 else 230286936986064

section
set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

private theorem decimal_le (k : Kind) : trackSize mask .decimal k ≤ decimalSize := by
  change trackSize false .decimal k ≤ decimalSize
  cases k <;> decide

private theorem saturated_le (k : Kind) : trackSize mask .saturated k ≤ saturatedSize mask := by
  cases mask <;> cases k <;> decide

private theorem full_eq : size mask .saturated .any (.single true) .t = fullSize mask := by
  cases mask <;> decide

private theorem cold_le (k : Kind) : size mask .any .middle (.single false) k ≤ coldSize mask := by
  cases mask <;> cases k <;> decide

end

-- In the air with reset credit still available, a new record leaves
-- just the safe counter to store: the timer is exactly positive zero.
private def Cold (w : World) (s q : State) :=
  New s (Family w .any .middle false (fun _ => .plain)) q ∧ q.body.locking = 0

private def General (w : World) (s q : State) :=
  (Old s q ∨ Seed q) ∨ New s (Tracks w .decimal (fun pose => verdict w.board pose 1)) q ∨
  New s (Tracks w .saturated (fun _ => .mini)) q

private def Full (w : World) (s q : State) :=
  New s (Family w .saturated .any true (fun _ => .full)) q ∧ q.body.pose.piece = .t

private def Restarted (w : World) (s q : State) :=
  Fixed s q ∨ General w s q ∨ Full w s q

private def generalSize (mask : Bool) := (oldSize + seedSize) + (decimalSize + saturatedSize mask)

private def restartedSize (mask : Bool) (pieces tees : Nat) :=
  fixedSize + (generalSize mask * pieces + fullSize mask * tees)

private theorem restarted (h : Source w s) :
    Packed w s (Restarted w s) (Spatial mask s) (restartedSize mask (copies w s false) (copies w s true)) := by
  have general : Packed w s (General w s) (PerPiece mask s) (generalSize mask) :=
    ((original h).sum (seeds h)).sum ((tracks h .decimal _ decimal_le).sum (tracks h .saturated _ saturated_le))
  have full : Packed w s (Full w s) (PerPiece mask s) (fullSize mask) := by
    rw [← full_eq]
    exact family h .saturated .any true (fun _ => .full) .t
  exact (fixed h).sum ((general.sides h false (by simp)).sum (full.sides h true (fun a _ => a.2)))

private theorem track_cases {p : CounterRange.Phase} {spin : Pose → Spin}
    (contact : ContactHistory.Facts w s q) (new : ¬Old s q) (fresh : Fresh q) (phase : p.accepts q)
    (dec : p = .decimal → Altitude.Decimal q)
    (marked : q.body.spin ≠ .plain → grounded w.board q.body.pose ∧ q.body.spin = spin q.body.pose) :
    Cold w s q ∨ New s (Tracks w p spin) q := by
  by_cases endpoint : q.body.resets.val = 0 ∨ q.body.resets.val = 15
  · exact .inr ⟨.inl ⟨⟨fresh,phase,endpoint⟩,dec,marked⟩,new⟩
  have mid : 0 < q.body.resets.val ∧ q.body.resets.val < 15 := by omega
  by_cases quiet : q.body.spin = .plain
  · cases floor : grounded w.board q.body.pose
    · have zero := (contact.airDelay floor mid.1 mid.2).resolve_right new
      exact .inl ⟨⟨⟨by simp [Shape],⟨fresh,trivial,mid⟩,quiet⟩,new⟩,zero⟩
    · exact .inr ⟨.inr (.inl ⟨⟨fun _ => floor,dec⟩,⟨fresh,phase,mid⟩,quiet⟩),new⟩
  · obtain ⟨floor,verdict⟩ := marked quiet
    exact .inr ⟨.inr (.inr ⟨⟨fun _ => floor,dec⟩,⟨fresh,phase,mid⟩,verdict⟩),new⟩

-- Classify a physical trace, including arbitrary restored counters,
-- inherited spin and off-grid height.
private theorem classify (h : Source w s) (l : List Action) (live : (play w s l).done = false) :
    Cold w s (play w s l) ∨ Restarted w s (play w s l) := by
  let q := play w s l
  have contact := ContactHistory.trace h l live
  by_cases old : Old s q
  · exact .inr (.inr (.inl (.inl (.inl old))))
  have fresh := (Altitude.reaches h l).resolve_left old
  by_cases fixed : q.target = s.target
  · exact .inr (.inl ⟨fixed,fresh⟩)
  by_cases seed : Altitude.Seed q
  · exact .inr (.inr (.inl (.inl (.inr ⟨seed,fresh⟩))))
  have support (marked : q.body.spin ≠ .plain) : grounded w.board q.body.pose = true := by
    cases air : grounded w.board q.body.pose
    · exact False.elim (fixed ((contact.airSpin air).resolve_left marked))
    · rfl
  by_cases young : q.body.total.val < 31
  · have decimal := (Altitude.phase h l old young).resolve_right seed
    have phase : CounterRange.Phase.decimal.accepts q := ⟨young,decimal.1⟩
    have marked (nonplain : q.body.spin ≠ .plain) :
        grounded w.board q.body.pose ∧ q.body.spin = verdict w.board q.body.pose 1 :=
      ⟨support nonplain,((contact.young young).resolve_left nonplain).resolve_right (fun e => e.elim fixed seed)⟩
    exact (track_cases (spin:=fun pose => verdict w.board pose 1) contact old fresh phase
      (fun _ => decimal) marked).imp_right fun a => .inr (.inl (.inr (.inl a)))
  · have phase : CounterRange.Phase.saturated.accepts q := by unfold Phase.accepts;omega
    by_cases full : q.body.spin = .full
    · have floor := support (by rw [full];decide)
      have tee := Classical.byContradiction fun other => fixed (contact.full other full)
      exact .inr (.inr (.inr ⟨⟨⟨⟨fun _ => floor,by simp⟩,⟨fresh,phase,trivial⟩,full⟩,old⟩,tee⟩))
    have marked (nonplain : q.body.spin ≠ .plain) :
        grounded w.board q.body.pose ∧ q.body.spin = .mini := by
      refine ⟨support nonplain,?_⟩
      cases e : q.body.spin <;> first | rfl | contradiction
    exact (track_cases (spin:=fun _ => .mini) contact old fresh phase (by simp) marked).imp_right
      fun a => .inr (.inl (.inr (.inr a)))

private def Match (mask : Bool) (s q r : State) :=
  Spatial mask s q r ∧ q.safe = r.safe ∧ q.body.locking = r.body.locking

private theorem timed (h : Source w s) (aligned : s.now.val%5 = 0) (age : Nat)
    (zero : Bool) (group : Packed w s D (Spatial mask s) n) :
    Packed w s (fun q => here q-here s = age ∧ TimerRange.restarted s q = zero ∧ D q)
      (Match mask s) (n * TimerRange.ageWidth zero age) := by
  have bound {q} (l : Reachable w s q) (atAge : here q-here s = age)
      (tag : TimerRange.restarted s q = zero) :
      TimerRange.code s q < TimerRange.ageWidth zero age := by
    obtain ⟨alive,path,rfl⟩ := l
    rw [← tag,← atAge];exact TimerRange.code_lt_age w s path aligned h.start h.stop alive
  obtain ⟨f,small,restore⟩ := group
  refine ⟨fun q => f q*TimerRange.ageWidth zero age+TimerRange.code s q,?_,?_⟩
  · intro q l a;exact pair_lt (small l a.2.2) (bound l a.1 a.2.1)
  · intro q r l k time a b eq
    obtain ⟨pos,timer⟩ := pair_inj (bound l a.1 a.2.1) (bound k b.1 b.2.1) eq
    refine ⟨restore l k time a.2.2 b.2.2 pos,?_⟩
    obtain ⟨live,i,rfl⟩ := l
    obtain ⟨on,j,rfl⟩ := k
    exact TimerRange.injective w s i j aligned h.start h.stop live on time (a.2.1.trans b.2.1.symm) timer

private theorem cold (h : Source w s) (age : Nat) :
    Packed w s (fun q => here q-here s = age ∧ Cold w s q)
      (Match mask s) (coldSize mask * copies w s false * TimerRange.safeWidth age) := by
  have group := Packed.kinds (mask:=mask) h _ cold_le (family h .any .middle false (fun _ => .plain))
  obtain ⟨f,small,restore⟩ := group.sides h false (by simp)
  have bound {q} (l : Reachable w s q) (atAge : here q-here s = age) :
      TimerRange.safeCode s q < TimerRange.safeWidth age := by
    obtain ⟨_,path,rfl⟩ := l
    rw [← atAge];exact TimerRange.safe_lt w s path
  refine ⟨fun q => f q*TimerRange.safeWidth age+TimerRange.safeCode s q,?_,?_⟩
  · intro q l a;exact pair_lt (small l a.2.1) (bound l a.1)
  · intro q r l k time a b eq
    obtain ⟨pos,safe⟩ := pair_inj (bound l a.1) (bound k b.1) eq
    refine ⟨restore l k time a.2.1 b.2.1 pos,?_,a.2.2.trans b.2.2.symm⟩
    obtain ⟨_,i,rfl⟩ := l
    obtain ⟨_,j,rfl⟩ := k
    exact TimerRange.safe_inj w s i j time safe

private def total (mask : Bool) (kept pieces tees safe inherited zero : Nat) :=
  kept * inherited + (coldSize mask * pieces * safe + restartedSize mask pieces tees * zero)

private def lanes (mask : Bool) (w : World) (s : State) (safe inherited zero : Nat) :=
  total mask (if s.body.locking = 0 then 0 else keptSize) (copies w s false) (copies w s true) safe inherited zero

-- At age zero only the root countdown is possible. At every later
-- age a positive wait has already spent at least one of its seven steps.
def atLanes (w : World) (s : State) (inherited zero : Nat) := lanes false w s 7 inherited zero

def maxLanes (inherited zero : Nat) := total false keptSize 2 2 7 inherited zero

def atRoot (w : World) (s : State) :=
  atLanes w s (TimerRange.laneWidth false) (TimerRange.laneWidth true)

def width := maxLanes (TimerRange.laneWidth false) (TimerRange.laneWidth true)

private def pricedAge (mask : Bool) (w : World) (s : State) (age : Nat) :=
  lanes mask w s (TimerRange.safeWidth age) (TimerRange.ageWidth false age) (TimerRange.ageWidth true age)

private def window (mask : Bool) (w : World) (s : State) (last : Nat) :=
  lanes mask w s (min last 6 + 1) (TimerRange.windowWidth false last) (TimerRange.windowWidth true last)

def atAge := pricedAge false
def maskedAge := pricedAge true
def atWindow := window false
def maskedWindow := window true

private theorem lanes_mono (mask : Bool) (w : World) (s : State) {a b c x y z : Nat}
    (safe : a ≤ x) (kept : b ≤ y) (zero : c ≤ z) : lanes mask w s a b c ≤ lanes mask w s x y z :=
  Nat.add_le_add (Nat.mul_le_mul_left _ kept)
    (Nat.add_le_add (Nat.mul_le_mul_left _ safe) (Nat.mul_le_mul_left _ zero))

private theorem priced_window (mask : Bool) (w : World) (s : State) {age last : Nat} (le : age ≤ last) :
    pricedAge mask w s age ≤ window mask w s last :=
  lanes_mono mask w s (TimerRange.safe_window le) (TimerRange.age_window false le) (TimerRange.age_window true le)

theorem age_window (w : World) (s : State) {age last : Nat} (le : age ≤ last) :
    atAge w s age ≤ atWindow w s last := priced_window false w s le

theorem masked_age_window (w : World) (s : State) {age last : Nat} (le : age ≤ last) :
    maskedAge w s age ≤ maskedWindow w s last := priced_window true w s le

theorem window_root (w : World) (s : State) (last : Nat) : atWindow w s last ≤ atRoot w s :=
  lanes_mono false w s (by omega) (TimerRange.window_le false last) (TimerRange.window_le true last)

theorem masked_window_le (w : World) (s : State) (last : Nat) : maskedWindow w s last ≤ atWindow w s last := by
  unfold maskedWindow atWindow window lanes total restartedSize
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : coldSize true ≤ coldSize false))
  · apply Nat.mul_le_mul_right
    apply Nat.add_le_add_left
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : generalSize true ≤ generalSize false))
      (Nat.mul_le_mul_right _ (by decide : fullSize true ≤ fullSize false))

theorem masked_window_root (w : World) (s : State) (last : Nat) : maskedWindow w s last ≤ atRoot w s :=
  Nat.le_trans (masked_window_le w s last) (window_root w s last)

private theorem limit {n : Nat} (inherited zero : Nat) (maxCopies : ∀ t, copies w s t ≤ n) :
    atLanes w s inherited zero ≤ total false keptSize n n 7 inherited zero := by
  have a := maxCopies false
  have b := maxCopies true
  unfold atLanes lanes total restartedSize
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by split <;> omega))
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)) _)))

theorem lanes_bound (w : World) (s : State) (inherited zero : Nat) :
    atLanes w s inherited zero ≤ maxLanes inherited zero := by
  apply limit
  intro t;unfold copies;cases enabled w s t false <;> cases enabled w s t true <;> decide

theorem window_bound (w : World) (s : State) (last : Nat) :
    atWindow w s last ≤ maxLanes (TimerRange.windowWidth false last) (TimerRange.windowWidth true last) :=
  Nat.le_trans (lanes_mono false w s (by omega : min last 6 + 1 ≤ 7)
    (Nat.le_refl _) (Nat.le_refl _)) (lanes_bound w s _ _)

theorem root_bound (w : World) (s : State) : atRoot w s ≤ width := lanes_bound w s _ _

theorem word_bound : width = 1787831723041967526 ∧ width < 2^61 := by decide

-- The ordinary branch is present even for a single non-T piece with
-- a cleared timer. This gives a uniform comparison for sparse cones.
theorem root_floor (w : World) (s : State) : 760595552078127368 ≤ atRoot w s := by
  have live : 1 ≤ copies w s false := by
    cases held : s.held <;> simp [copies,enabled,held] <;> omega
  have floor : 760595552078127368 ≤
      total false 0 1 0 7 (TimerRange.laneWidth false) (TimerRange.laneWidth true) := by decide
  apply Nat.le_trans floor
  unfold atRoot atLanes lanes total restartedSize
  exact Nat.add_le_add (Nat.zero_le _)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ live))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ live)
        (Nat.mul_le_mul_left _ (Nat.zero_le _))) _)))

theorem single_piece (one : s.held ∨ w.replacement = none) : atRoot w s < 2^60 := by
  unfold atRoot
  apply Nat.lt_of_le_of_lt (limit (n:=1) _ _ ?_) (by decide)
  intro t
  have off : enabled w s t false = false ∨ enabled w s t true = false := by
    cases held : s.held
    · right;simp [enabled,held,one.resolve_left (by simp [held])]
    · left;simp [enabled,held]
  unfold copies
  rcases off with no|no
  · rw [no];cases enabled w s t true <;> decide
  · rw [no];cases enabled w s t false <;> decide

private theorem indexed (h : Source w s) (aligned : s.now.val%5 = 0) (age : Nat) (mask : Bool) :
    ∃ f : State → Nat, (∀ {q}, Reachable w s q → here q-here s = age → f q < pricedAge mask w s age) ∧
      (∀ {q r}, Reachable w s q → Reachable w s r → q.now = r.now → here q-here s = age →
        f q = f r → Match mask s q r) := by
  have all := (timed (mask:=mask) h aligned age false (inherited h)).sum
    ((cold h age).sum (timed h aligned age true (restarted h)))
  have covered {q} (a : Reachable w s q) (cut : here q-here s = age) :
      (here q-here s = age ∧ TimerRange.restarted s q = false ∧ Kept w s q) ∨
      (here q-here s = age ∧ Cold w s q) ∨
      (here q-here s = age ∧ TimerRange.restarted s q = true ∧ Restarted w s q) := by
    obtain ⟨live,l,rfl⟩ := a
    cases tag : TimerRange.restarted s (play w s l)
    · refine .inl ⟨cut,rfl,l,rfl,?_⟩
      rintro ⟨pre,post,rfl,zero⟩
      have yes := TimerRange.restarted_of_zero w s pre post aligned live zero
      rw [tag] at yes;cases yes
    · exact .inr ((classify h l live).imp (fun x => ⟨cut,x⟩) (fun x => ⟨cut,rfl,x⟩))
  obtain ⟨f,small,restore⟩ := all
  refine ⟨f,fun live cut => small live (covered live cut),?_⟩
  intro q r a b time cut
  have same : here r = here q := by simp only [here,time]
  exact restore a b time (covered a cut) (covered b (by rw [same,cut]))

theorem injective_at (h : Source w s) (aligned : s.now.val%5 = 0) (age : Nat) :
    ∃ f : State → Nat, (∀ {q}, Reachable w s q → here q-here s = age → f q < atAge w s age) ∧
      (∀ {q r}, Reachable w s q → Reachable w s r → q.now = r.now → here q-here s = age →
        f q = f r → q = {r with soft:=q.soft}) := by
  obtain ⟨f,small,restore⟩ := indexed h aligned age false
  refine ⟨f,small,?_⟩
  intro q r a b time cut eq
  obtain ⟨⟨pose,height,spin,held,low,turns,total,resets⟩,safe,locking⟩ := restore a b time cut eq
  have y := height.resolve_right (fun e => Bool.false_ne_true e.1)
  have rate : q.gravity = r.gravity := by
    obtain ⟨_,l,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact Ramp.same_time w s l k time
  have alive := a.1
  have on := b.1
  simp only [State.done,Bool.or_eq_false_iff] at alive on
  cases q;cases r
  simp only [State.mk.injEq]
  refine ⟨?_,time,rate,trivial,held,safe,alive.1.trans on.1.symm,alive.2.trans on.2.symm⟩
  exact Eq.mpr (Body.mk.injEq ..) ⟨pose,y,low,spin,resets,turns,total,locking⟩

-- Only an Exact pass whose two projections respect the height mask
-- may use the coarser code. Exceptions still recover the full input.
theorem masked_at (h : Source w s) (aligned : s.now.val%5 = 0) (age : Nat)
    {mode : VisitCost.Mode} (ok : MaskedVisit.Compatible mode) :
    ∃ f : State → Nat, (∀ {q}, Reachable w s q → here q-here s = age → f q < maskedAge w s age) ∧
      (∀ {q r}, Reachable w s q → Reachable w s r → q.now = r.now → here q-here s = age →
        f q = f r → mode.query (VisitCost.input q) = mode.query (VisitCost.input r)) := by
  obtain ⟨f,small,restore⟩ := indexed h aligned age true
  refine ⟨f,small,?_⟩
  intro q r a b time cut eq
  obtain ⟨⟨pose,height,spin,held,low,turns,total,resets⟩,safe,locking⟩ := restore a b time cut eq
  rcases height with y|⟨_,new,other,masked⟩
  · have body : q.body = r.body :=
      Eq.mpr (Body.mk.injEq ..) ⟨pose,y,low,spin,resets,turns,total,locking⟩
    simp only [VisitCost.input,body,held,safe]
  · obtain ⟨_,l,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact MaskedVisit.query ok h l k new other pose spin low resets turns total held safe locking masked

-- A global code can select the local injection by time: equal timestamps
-- always select the same function. Soft is chosen afresh at each edge.
theorem injective (h : Source w s) (aligned : s.now.val%5 = 0) :
    ∃ f : State → Nat, (∀ {q}, Reachable w s q → f q < atRoot w s) ∧
      (∀ {q r}, Reachable w s q → Reachable w s r → q.now = r.now → f q = f r → q = {r with soft:=q.soft}) := by
  let localCode := fun age => Classical.choose (injective_at h aligned age)
  refine ⟨fun q => localCode (here q-here s) q,?_,?_⟩
  · intro q live
    exact Nat.lt_of_lt_of_le ((Classical.choose_spec (injective_at h aligned _)).1 live rfl)
      (Nat.le_trans (age_window w s (Nat.le_refl _)) (window_root w s _))
  · intro q r a b time eq
    dsimp only at eq
    rw [show here r = here q by simp only [here,time]] at eq
    exact (Classical.choose_spec (injective_at h aligned _)).2 a b time rfl eq

end FirstLock.Capacity
