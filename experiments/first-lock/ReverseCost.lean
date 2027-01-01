import QueryCost

/- Queue accounting for reverse.rs. Erase failed offers; log every changed
   cell, including silent changes. An enqueue buys one pop and its entire
   adjacency scan. The log need not be FIFO, simple, or even complete. -/
namespace FirstLock.ReverseCost
open TurnQueue

abbrev Table (α : Type) := Target → α

def total (xs : List Target) (w : Target → Nat) := xs.foldr (fun i n => w i + n) 0

def Paid (vs xs : List Target) (p : Nat) := ∀ w, total xs w ≤ p * total vs w

variable {α : Type} {vs xs : List Target} {p : Nat}

private theorem ones (xs : List Target) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change 1 + total xs _ = _; rw [ih,List.length_cons,Nat.add_comm]

theorem Paid.count (h : Paid vs xs p) : xs.length ≤ p * vs.length := by
  simpa only [ones] using h (fun _ => 1)

-- The graph has at most 9 outgoing links per vertex, NOT 9 incoming.
-- Charge both ends of the queue operation and all visited incoming slots.
def work (xs : List Target) (degree : Target → Nat) := 2 * xs.length + total xs degree

theorem Paid.work (h : Paid vs xs p) (degree : Target → Nat) (d : Nat)
    (edges : total vs degree ≤ d * vs.length) : work xs degree ≤ p * ((2+d) * vs.length) := by
  have e := Nat.le_trans (h degree) (Nat.mul_le_mul_left p edges)
  unfold ReverseCost.work
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm p 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.count) e

def put (t : Table α) (i : Target) (x : α) : Table α := fun j => if j = i then x else t j

inductive Writes (vs : List Target) (offer : Table α → Target → α → Prop) :
    Table α → List Target → Prop where
  | stop (t) : Writes vs offer t []
  | change {t i x xs} : i ∈ vs → offer t i x → x ≠ t i → Writes vs offer (put t i x) xs →
      Writes vs offer t (i::xs)

private theorem burn (vs : List Target) (w : Target → Nat) (room : α → Nat)
    (t : Table α) (i : Target) (x : α) (less : room x < room (t i)) :
    let f := fun t : Table α => total vs (fun j => room (t j) * w j)
    f (put t i x) ≤ f t ∧ (i ∈ vs → w i + f (put t i x) ≤ f t) := by
  induction vs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons j vs ih =>
    have pay := Nat.mul_le_mul_right (w i) less
    rw [Nat.succ_mul] at pay
    simp only [total,List.foldr_cons,put,List.mem_cons] at ih ⊢
    by_cases eq : j = i
    · subst j; simp only [if_pos rfl,if_true]; exact ⟨by omega,fun _ => by omega⟩
    · simp only [if_neg eq]; exact ⟨by omega,fun mem => by
        have := ih.2 (mem.resolve_left (Ne.symm eq)); omega⟩

private theorem bound {offer : Table α → Target → α → Prop} {t : Table α}
    (trace : Writes vs offer t xs) (ok : Table α → Prop) (start : ok t)
    (room : α → Nat) (top : ∀ i ∈ vs, room (t i) ≤ p)
    (spend : ∀ a i x, ok a → i ∈ vs → offer a i x → x ≠ a i →
      ok (put a i x) ∧ room x < room (a i)) : Paid vs xs p := by
  intro w
  have budget : total vs (fun j => room (t j) * w j) ≤ p * total vs w := by
    clear trace spend
    induction vs with
    | nil => exact Nat.zero_le _
    | cons i vs ih =>
      simp only [total,List.foldr_cons,Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (top i (List.mem_cons_self ..)))
        (ih (fun j h => top j (List.mem_cons_of_mem _ h)))
  apply Nat.le_trans _ budget
  clear top budget
  induction trace with
  | stop => exact Nat.zero_le _
  | @change t i x xs mem op ne _ ih =>
    obtain ⟨next,less⟩ := spend t i x start mem op ne
    exact Nat.le_trans (Nat.add_le_add_left (ih next) _) ((burn vs w room t i x less).2 mem)

namespace Masks

-- Log one write from NONE for each nonempty seed (after folding all
-- exits), then every successful close_masks merge. These are postconditions
-- on the stored slot, not on the candidate passed to Turns::merge.
structure Slot where
  words : TurnQueue.Turns
  budget : Fin 17
  recharge : Int

def empty : Slot := ⟨TurnQueue.empty,0,127⟩

def Offer (vs : List Target) (t : Table Slot) (i : Target) (x : Slot) :=
  Sub (t i).words x.words ∧ (t i).budget.val ≤ x.budget.val ∧
  (x.budget.val = 16 → x.recharge = 127) ∧
  (x.budget.val < 16 → x.recharge ≤ (t i).recharge) ∧
  (x.recharge = 127 ∨ ∃ v ∈ vs, x.recharge = signed v.pose.y)

private def Valid (x : Slot) :=
  (x.budget.val = 16 → x.recharge = 127) ∧
  (x.recharge = 127 ∨ -2 ≤ x.recharge ∧ x.recharge ≤ 37)

-- The sentinel has 40 possible improvements. At ANY, canonicalizing
-- recharge back to i8::MAX discards that credit permanently.
private def room (x : Slot) :=
  TurnQueue.room x.words + (16 - x.budget.val) +
    if x.budget.val = 16 then 0 else min 40 (x.recharge+2).toNat

private theorem changed (a b : Slot) (old : Valid a) (next : Valid b)
    (bits : Sub a.words b.words) (budget : a.budget.val ≤ b.budget.val)
    (low : b.budget.val < 16 → b.recharge ≤ a.recharge) (ne : b ≠ a) :
    room b < room a := by
  have words : TurnQueue.room b.words ≤ TurnQueue.room a.words ∧
      (TurnQueue.room b.words = TurnQueue.room a.words → b.words = a.words) := by
    by_cases eq : b.words = a.words
    · rw [eq]; exact ⟨Nat.le_refl _,fun _ => rfl⟩
    have := TurnQueue.strict bits eq
    exact ⟨by omega,fun _ => by omega⟩
  apply Nat.lt_of_not_ge
  intro le
  have eq : TurnQueue.room b.words = TurnQueue.room a.words ∧
      b.budget.val = a.budget.val ∧ b.recharge = a.recharge := by
    unfold Valid at old next
    have := Int.toNat_of_nonneg (by omega : 0 ≤ a.recharge + 2)
    have := Int.toNat_of_nonneg (by omega : 0 ≤ b.recharge + 2)
    unfold room at le
    split at le <;> split at le <;> omega
  apply ne
  cases a; cases b
  simp only [Slot.mk.injEq,Fin.ext_iff]
  exact ⟨words.2 eq.1,eq.2⟩

-- Each pop spends one enqueue, including repeats with identical words.
theorem pops {g : World} (clear : ∀ v ∈ vs, blocked g.board v.pose = false)
    (trace : Writes vs (Offer vs) (fun _ => empty) xs) : Paid vs xs QueryCost.maskWrites := by
  apply bound trace (fun t => ∀ v ∈ vs, Valid (t v)) _ room
  · intro v _
    simp only [room,empty,TurnQueue.room_empty]; decide
  · rintro t i x ok mem ⟨bits,budget,full,low,src⟩ ne
    have next : Valid x := by
      refine ⟨full,?_⟩
      rcases src with top|⟨v,hv,eq⟩
      · exact .inl top
      · rw [eq]; exact .inr (PoseRange.clear_y (w:=g) (clear v hv))
    refine ⟨fun j hj => ?_,changed _ _ (ok i mem) next bits budget low ne⟩
    unfold put; split
    · exact next
    · exact ok j hj
  · intro v _; exact ⟨fun _ => rfl,.inl rfl⟩

-- Slice caches any/low. An Exact call can add the depth-two and
-- depth-three closures once each; its depth-one lookup uses cached any.
theorem bill {g : World} (clear : ∀ v ∈ vs, blocked g.board v.pose = false)
    {T K : Nat} (r : QueryCost.Run T K) (B calls : Nat) (last extra : List (List Target))
    (cached : last.length ≤ 2*(r.counts.slices+r.counts.refined))
    (exactCalls : calls ≤ 2*r.counts.checks) (layers : extra.length ≤ 2*calls)
    (logs : ∀ log ∈ last ++ extra, Writes vs (Offer vs) (fun _ => empty) log) :
    QueryCost.sum List.length (last ++ extra) ≤ r.bill B vs.length .maskPops := by
  apply Nat.le_trans (QueryCost.sum_bound _ _ (QueryCost.maskWrites * vs.length)
    (fun log h => (pops clear (logs log h)).count))
  apply Nat.mul_le_mul_right
  rw [List.length_append]; omega

end Masks

-- Count strictly smaller possible values, with repetitions. Even a
-- duplicate source cannot hide the strict decrease on a successful write.
private def below (values : List Int) (x : Int) :=
  values.foldr (fun a n => if a < x then n+1 else n) 0

private theorem size (vs : List Int) (x : Int) : below vs x ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons a vs ih => simp only [below,List.foldr_cons,List.length_cons] at *; split <;> omega

private theorem drop (vs : List Int) {x y : Int} (le : y ≤ x) :
    below vs y ≤ below vs x ∧ (y < x → y ∈ vs → below vs y < below vs x) := by
  induction vs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons a vs ih =>
    simp only [below,List.foldr_cons,List.mem_cons] at ih ⊢
    constructor
    · split <;> split <;> omega
    · rintro lt (rfl|mem)
      · split <;> omega
      · have := ih.2 lt mem; split <;> split <;> omega

namespace Close

-- Include the radius omitted by the two-lane feasibility projection.
structure Need extends Suffix.Need where
  radius : Nat
  deriving DecidableEq

def any : Need := ⟨Suffix.any,25000⟩
def never : Need := ⟨Suffix.never,0⟩

def relax (old alt : Need) : Need :=
  ⟨Suffix.MinElapsed.relax old.toNeed alt.toNeed,max old.radius alt.radius⟩

def before (m : Need) (must : Bool) : Edge → Need
  | .turn | .shift | .slam => m
  | .kick => if m.fresh ≤ 100002 then {m with fresh := 0} else if must then never else m
  | .hold | .holdSlam => if m.fresh ≤ 960002 then any else never

theorem projection (m : Need) (must : Bool) (e : Edge) :
    (before m must e).toNeed = m.toNeed.before must e := by
  cases e <;> simp only [before,Suffix.Need.before] <;> repeat' first | rfl | split

def Offer (vs : List Target) (t : Table Need) (i : Target) (x : Need) :=
  ∃ j ∈ vs, ∃ must e, x = relax (t i) (before (t j) must e)

-- Only the merged seed at each vertex can enter the closure. Fresh
-- imports min(fresh,immune), NOT either lane independently. Even a seed
-- with fresh > immune therefore contributes just one fresh candidate.
private def key (m : Need) : Int := min m.fresh m.immune
private def rad (m : Need) : Int := -(m.radius : Int)

private structure Palette where
  f : List Int
  i : List Int
  r : List Int

private def sources (vs : List Target) (seed : Table Need) : Palette :=
  ⟨0 :: Suffix.impossible :: vs.map (fun v => key (seed v)),
   0 :: Suffix.impossible :: vs.map (fun v => (seed v).immune),
   0 :: -25000 :: vs.map (fun v => rad (seed v))⟩

private def In (s : Palette) (m : Need) :=
  key m ∈ s.f ∧ (m.immune : Int) ∈ s.i ∧ rad m ∈ s.r

private def room (s : Palette) (m : Need) :=
  below s.f m.fresh + below s.i m.immune + below s.r (rad m)

private theorem passes (seed : Table Need) (m : Need) (h : In (sources vs seed) m)
    (must : Bool) (e : Edge) : In (sources vs seed) (before m must e) := by
  have low : In (sources vs seed) any := by
    simp [In,sources,key,rad,any,Suffix.any]; left; omega
  have high : In (sources vs seed) never := by
    simp [In,sources,key,rad,never,Suffix.never]; right; left; omega
  cases e <;> simp only [before] <;> repeat' first | exact h | exact low | exact high | split
  exact ⟨by simp [sources,key]; left; omega,h.2⟩

private theorem min_mem {x y : Int} {l : List Int} (a : x ∈ l) (b : y ∈ l) : min x y ∈ l := by
  rcases (show min x y = x ∨ min x y = y by omega) with h|h
  · rwa [h]
  · rwa [h]

private theorem same {x y : Need}
    (e : x.fresh = y.fresh ∧ x.immune = y.immune ∧ x.radius = y.radius) : x = y := by
  rcases x with ⟨⟨a,b⟩,c⟩
  rcases y with ⟨⟨d,f⟩,g⟩
  simp only [Need.mk.injEq,Suffix.Need.mk.injEq]
  exact ⟨⟨e.1,e.2.1⟩,e.2.2⟩

private theorem changed (s : Palette) (a b : Need) (ha : In s a) (hb : In s b)
    (ne : relax a b ≠ a) : In s (relax a b) ∧ room s (relax a b) < room s a := by
  let z := relax a b
  have f : (z.fresh : Int) = min (a.fresh : Int) (key b) := by
    simp only [z,relax,Suffix.MinElapsed.relax,key]; omega
  have k : key z = min (key a) (key b) := by
    simp only [z,relax,Suffix.MinElapsed.relax,key]; omega
  have i : (z.immune : Int) = min (a.immune : Int) (b.immune : Int) := by
    simp only [z,relax,Suffix.MinElapsed.relax]; omega
  have r : rad z = min (rad a) (rad b) := by simp only [z,relax,rad]; omega
  have kept : In s z := by
    rw [In,k,i,r]
    exact ⟨min_mem ha.1 hb.1,min_mem ha.2.1 hb.2.1,min_mem ha.2.2 hb.2.2⟩
  refine ⟨kept,?_⟩
  have df := drop s.f (show (z.fresh : Int) ≤ a.fresh by omega)
  have di := drop s.i (show (z.immune : Int) ≤ a.immune by omega)
  have dr := drop s.r (show rad z ≤ rad a by omega)
  change room s z < room s a
  unfold room
  by_cases hf : z.fresh < a.fresh
  · have := df.2 (by omega) (by rw [show (z.fresh:Int) = key b by omega];exact hb.1); omega
  by_cases hi : z.immune < a.immune
  · have := di.2 (by omega) kept.2.1; omega
  by_cases hr : rad z < rad a
  · have := dr.2 hr kept.2.2; omega
  have eq : z.fresh = a.fresh ∧ z.immune = a.immune ∧ z.radius = a.radius := by
    unfold rad at r hr; omega
  exact False.elim (ne (same eq))

-- There is at most one queue entry per vertex after folding all spans,
-- rows and plunges. The same argument covers carry and setup seeds.
theorem close (seed : Table Need) (queued : Target → Bool) (trace : Writes vs (Offer vs) seed xs) :
    Paid vs (vs.filter queued ++ xs) (3 * vs.length + 7) := by
  let s := sources vs seed
  have after : Paid vs xs (3 * vs.length + 6) := by
    apply bound trace (fun t => ∀ j ∈ vs, In s (t j)) _ (room s)
    · intro j _
      have f := size s.f (seed j).fresh
      have i := size s.i (seed j).immune
      have r := size s.r (rad (seed j))
      simp only [room,s,sources,List.length_cons,List.length_map] at *; omega
    · rintro t i x ok mem ⟨j,hj,m,e,rfl⟩ ne
      obtain ⟨next,less⟩ := changed s _ _ (ok i mem) (passes seed _ (ok j hj) m e) ne
      refine ⟨fun k hk => ?_,less⟩
      unfold put; split
      · exact next
      · exact ok k hk
    · intro j mem
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,mem,rfl⟩)),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,mem,rfl⟩)),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,mem,rfl⟩))⟩
  intro w
  have initial (ys : List Target) : total (ys.filter queued ++ xs) w ≤ total ys w + total xs w := by
    induction ys with
    | nil => simp [total]
    | cons j ys ih =>
      cases h : queued j <;> simp [List.filter_cons,h,total] at ih ⊢ <;> omega
  apply Nat.le_trans (initial vs)
  rw [show 3 * vs.length + 7 = 3 * vs.length + 6 + 1 by omega,Nat.succ_mul]
  have := after w; omega

end Close

private theorem direct {offer : Table α → Target → α → Prop} {t : Table α}
    (trace : Writes vs offer t xs) (room : α → Nat) (top : ∀ x, room x ≤ p)
    (less : ∀ a i x, offer a i x → x ≠ a i → room x < room (a i)) : Paid vs xs p :=
  bound trace (fun _ => True) trivial room (fun _ _ => top _)
    (fun a i x _ _ op ne => ⟨trivial,less a i x op ne⟩)

-- The first row is stored even with an empty queue. Each subsequent
-- stored row starts with a nonempty batch from the ray sweep. An empty
-- sweep breaks without storing a row, so at most `rows` sweeps run.
inductive Layers : List Target → Nat → Prop where
  | first (changes) : Layers changes 1
  | next {changes rows} (i more) : Layers changes rows → Layers (changes ++ i::more) (rows+1)

theorem Layers.limit {rows : Nat} (h : Layers xs rows) (pay : Paid vs xs p) :
    rows ≤ p * vs.length + 1 := by
  suffices rows ≤ xs.length + 1 from Nat.le_trans this (Nat.succ_le_succ pay.count)
  clear pay
  induction h with
  | first => omega
  | next i more _ ih => rw [List.length_append,List.length_cons]; omega

-- Index -1..63 by 0..64. A negative turn predecessor cannot improve
-- even -1. A fractional record may improve its own cap without pushing.
namespace Turns

abbrev Cap := Fin 65
def raise (old : Cap) (n : Nat) : Cap := cap 64 (max old.val n)

inductive Offer (t : Table Cap) (i : Target) : Cap → Prop where
  | seed : Offer t i 64
  | ray (prev limit : Cap) (keeps : Bool) :
      Offer t i (raise (t i) (min (if keeps then prev.val else 64) limit.val))
  | fractional (limit : Cap) : Offer t i (raise (t i) limit.val)
  | back (j : Target) (resets turn : Bool) : Offer t i (raise (t i)
      (if resets then 64 else if turn && (t j).val < 64 then (t j).val - 1 else (t j).val))

theorem turn_limits (trace : Writes vs Offer (fun _ => 0) xs) : Paid vs xs 64 := by
  apply direct trace (fun n => 64 - n.val) (fun _ => Nat.sub_le ..)
  intro a i x op ne
  have neq : x.val ≠ (a i).val := fun e => ne (Fin.ext e)
  have ge (n : Nat) : (a i).val ≤ (raise (a i) n).val := by
    simp only [raise,cap]; omega
  have le : (a i).val ≤ x.val := by
    cases op
    · change (a i).val ≤ 64; omega
    all_goals exact ge _
  omega

end Turns

-- 16 denotes u8::MAX. The copied row, same-row record, first seed and
-- edge relaxation all write the current table, never the frozen source.
namespace Floors

abbrev Count := Fin 17
def lower (old : Count) (n : Nat) : Count := cap 16 (min old.val n)

inductive Offer (t : Table Count) (i : Target) : Count → Prop where
  | seed (n : Nat) : Offer t i (lower (t i) (min n 15))
  | record : Offer t i 0
  | ray (prev : Fin 16) : Offer t i (lower (t i) prev.val)
  | tap (j : Target) : Offer t i (lower (t i) (min 15 ((t j).val+1)))

theorem reset_floor (trace : Writes vs Offer (fun _ => 16) xs) : Paid vs xs 16 := by
  apply direct trace Fin.val (by intro; omega)
  intro a i x op ne
  have neq : x.val ≠ (a i).val := fun e => ne (Fin.ext e)
  have le : x.val ≤ (a i).val := by
    cases op <;> simp [lower,cap] <;> omega
  omega

end Floors

-- Rank the 40 heights from PoseRange.clear_y between the i8 sentinels.
-- The same argument also works on raw i8 with top=255. Cloning a layer
-- starts from the preceding table, so the five budgets span ALL layers.
namespace Pressure

structure Records (top : Nat) where
  fresh : Fin (top+1)
  full : Fin (top+1)
  expires : Fin (top+1)
  retained : Fin (top+1)
  imminent : Fin (top+1)

variable {top : Nat}

private def join (a b : Fin (top+1)) := cap top (max a.val b.val)

def merge (a b : Records top) : Records top :=
  ⟨join a.fresh b.fresh,join a.full b.full,join a.expires b.expires,
    join a.retained b.retained,join a.imminent b.imminent⟩

-- A whole seed batch (goal, same-row and ray before_fall offers) makes
-- one comparison. Singleton batches cover before_tap, including Hold.
def Offer (t : Table (Records top)) (i : Target) (x : Records top) :=
  ∃ batch : List (Records top), x = batch.foldl merge (t i)

private def rank (x : Records top) :=
  x.fresh.val + x.full.val + x.expires.val + x.retained.val + x.imminent.val

private def room (x : Records top) := 5 * top - rank x

private theorem grows (a : Records top) (batch : List (Records top)) :
    let b := batch.foldl merge a
    a.fresh.val ≤ b.fresh.val ∧ a.full.val ≤ b.full.val ∧
    a.expires.val ≤ b.expires.val ∧ a.retained.val ≤ b.retained.val ∧
    a.imminent.val ≤ b.imminent.val := by
  induction batch generalizing a with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons b rest ih =>
    have le (x y : Fin (top+1)) : x.val ≤ (join x y).val := by
      simp only [join,cap]; omega
    obtain ⟨f,u,e,r,m⟩ := ih (merge a b)
    exact ⟨Nat.le_trans (le _ _) f,Nat.le_trans (le _ _) u,
      Nat.le_trans (le _ _) e,Nat.le_trans (le _ _) r,Nat.le_trans (le _ _) m⟩

theorem pressure (trace : Writes vs (@Offer top) (fun _ => ⟨0,0,0,0,0⟩) xs) :
    Paid vs xs (5*top) := by
  apply direct trace room (by intro; unfold room; omega)
  rintro t i b ⟨batch,eq⟩ ne
  have h := grows (t i) batch
  dsimp only at h
  rw [← eq] at h
  generalize t i = a at *
  have fit : rank b ≤ 5 * top := by unfold rank; omega
  have more : rank a < rank b := by
    apply Nat.lt_of_not_ge
    intro le
    apply ne
    cases a; cases b
    simp only [rank,Records.mk.injEq,Fin.ext_iff] at h le ⊢
    omega
  unfold room
  omega

-- pressure.rs scans 0..=H-left once per layer, outside the vertex
-- loop. Count all offsets, including those filtered out at a frame edge.
-- The successive ranges have H, H-1, ..., 1 elements.
def spanScans : Nat → Nat
  | 0 => 0
  | h+1 => spanScans h + (h+1)

private theorem spanScans_mono {h k : Nat} (le : h ≤ k) : spanScans h ≤ spanScans k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [spanScans]; exact Nat.le_trans ih (Nat.le_add_right ..)

end Pressure

-- ApproachRows: rank both height fields above i8::MIN and retain the
-- exact saturating u8 distance. Contact alone can seed the queue.
namespace Natural

structure Approach where
  highest : Fin 41
  rows : Fin 256
  tapped : Bool
  contact : Fin 41

def empty : Approach := ⟨0,255,false,0⟩

def relax (old next : Approach) (y : Nat) (fall goal : Bool) : Approach :=
  let highest := max old.highest.val next.highest.val
  let n := if y ≤ highest then 0 else min old.rows.val (next.rows.val + fall.toNat)
  ⟨cap 40 highest,cap 255 n,old.tapped || (!fall && (next.tapped || goal)),
   cap 40 (max old.contact.val (if fall then 0 else next.contact.val))⟩

inductive Offer (t : Table Approach) (i : Target) : Approach → Prop where
  | support (y : Fin 41) : t i = empty → Offer t i ⟨y,0,false,0⟩
  | contact (y : Fin 41) : t i = empty → Offer t i ⟨0,255,false,y⟩
  | via (next : Approach) (y : Nat) (fall goal : Bool) : Offer t i (relax (t i) next y fall goal)

private def room (x : Approach) :=
  (40 - x.highest.val) + x.rows.val + (if x.tapped then 0 else 1) + (40 - x.contact.val)

private theorem less (x y : Approach) (ne : y ≠ x)
    (h : x.highest.val ≤ y.highest.val ∧ y.rows.val ≤ x.rows.val ∧
      (x.tapped → y.tapped) ∧ x.contact.val ≤ y.contact.val) : room y < room x := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨e,f,g,k⟩
  cases c <;> cases g <;> simp [room,Fin.ext_iff] at ne h ⊢ <;> omega

theorem approach (trace : Writes vs Offer (fun _ => empty) xs) : Paid vs xs 336 := by
  apply direct trace room
  · intro x; unfold room; split <;> omega
  intro t i x op ne
  apply less _ _ ne
  cases op with
  | support y eq | contact y eq => rw [eq]; simp [empty]
  | via next y fall goal =>
    simp only [relax,cap]
    refine ⟨by omega,by split <;> omega,?_,by omega⟩
    intro h; simp [h]

end Natural

-- productive: an already discovered label never grows. Only discovering
-- a new vertex can increase the largest finite lead, by at most ten.
-- The charged pass has no plain shifts or Hold; all leads remain zero.
namespace Productive

abbrev Cost := Option Nat

def stride (charged : Bool) := if charged then 0 else 10

inductive Jump (charged : Bool) (due : Nat) : Nat → Prop where
  | same : Jump charged due due
  | plain : charged = false → Jump charged due (max due 1)
  | above (gap : Fin 41) (short : Bool) : Jump charged due
      (if due = 0 then 0 else if short then due+1 else due+(gap.val+3)/4)

inductive Offer (vs : List Target) (charged : Bool) (t : Table Cost) (i : Target) : Cost → Prop where
  | seed : t i = none → Offer vs charged t i (some 0)
  | via (j due n) : j ∈ vs → t j = some due → Jump charged due n →
      (∀ m, t i = some m → n < m) → Offer vs charged t i (some n)

private def missing (x : Cost) := if x.isSome then 0 else 1
private def unseen (vs : List Target) (t : Table Cost) :=
  total vs (fun i => missing (t i) * 1)
private def Good (vs : List Target) (d : Nat) (t : Table Cost) :=
  ∀ i ∈ vs, ∀ n, t i = some n → n + d * unseen vs t ≤ d * vs.length
private def room (limit : Nat) : Cost → Nat
  | none => limit+1
  | some n => n

private theorem unseen_le (vs : List Target) (t : Table Cost) : unseen vs t ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons i vs ih =>
    simp only [unseen,total,List.foldr_cons,List.length_cons,missing] at *
    split <;> omega

theorem productive (charged : Bool)
    (trace : Writes vs (Offer vs charged) (fun _ => none) xs) :
    Paid vs xs (stride charged * vs.length + 1) := by
  let d := stride charged
  apply bound trace (Good vs d) (by simp [Good]) (room (d * vs.length)) (by intros; exact Nat.le_refl _)
  intro t i x good mem op _
  have info : ∃ n, x = some n ∧ (∀ m, t i = some m → n < m) ∧
      n + d * unseen vs t ≤ d * vs.length + d := by
    cases op with
    | seed e =>
      have := Nat.mul_le_mul_left d (unseen_le vs t)
      exact ⟨0,rfl,by simp [e],by omega⟩
    | via j due n hj old jump lt =>
      have h := good j hj due old
      have delta : n ≤ due+d := by
        cases jump with
        | same => omega
        | plain no => simp only [d,stride,no,Bool.false_eq_true,if_false]; omega
        | above gap short =>
          cases charged <;> simp only [d,stride,Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
            split <;> first | omega | split <;> omega
      exact ⟨n,rfl,lt,by omega⟩
  obtain ⟨n,rfl,lt,reach⟩ := info
  have pair := burn vs (fun _ => 1) missing t i (some n)
  have update : unseen vs (put t i (some n)) ≤ unseen vs t ∧
      n + d * unseen vs (put t i (some n)) ≤ d * vs.length := by
    cases old : t i with
    | none =>
      have more : 1 + unseen vs (put t i (some n)) ≤ unseen vs t :=
        (pair (by rw [old]; exact Nat.lt_succ_self 0)).2 mem
      have save := Nat.mul_le_mul_left d more
      rw [Nat.mul_add,Nat.mul_one] at save
      omega
    | some m =>
      have same : unseen vs (put t i (some n)) = unseen vs t := by
        unfold unseen
        apply congrArg (total vs)
        funext j; unfold put; split
        · subst j; rw [old]; rfl
        · rfl
      have := lt m old; have := good i mem m old
      rw [same]; omega
  constructor
  · intro j hj m eq
    unfold put at eq; split at eq
    · cases eq; exact update.2
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left d update.1) m) (good j hj m eq)
  · cases old : t i with
    | none => exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right ..) update.2)
    | some m => exact lt m old

end Productive

-- The hard terminal has only two values. Log the initial assignment
-- to ANY as a write, just like a tap that imports it from a neighbour.
namespace Close

inductive Terminal (vs : List Target) (t : Table Need) (i : Target) : Need → Prop where
  | seed : Terminal vs t i any
  | tap {x} : Offer vs t i x → Terminal vs t i x

private def Bit (x : Need) := x = any ∨ x = never

private theorem next_bit (m : Need) (h : Bit m) (must : Bool) (e : Edge) :
    Bit (before m must e) := by
  unfold Bit
  rcases h with rfl|rfl <;> cases e <;> cases must <;> decide

theorem terminal (trace : Writes vs (Terminal vs) (fun _ => never) xs) : Paid vs xs 1 := by
  apply bound trace (fun t => ∀ i ∈ vs, Bit (t i)) (by intros; exact .inr rfl)
    (fun x => if x = any then 0 else 1) (by intros; decide)
  intro t i x ok mem op ne
  have dst : Bit x := by
    cases op with
    | seed => exact .inl rfl
    | tap h =>
      obtain ⟨j,hj,m,e,rfl⟩ := h
      have src := next_bit _ (ok j hj) m e
      unfold Bit
      rcases ok i mem with eq|eq <;> rcases src with he|he <;> rw [eq,he] <;> decide
  have top : t i ≠ any := by
    intro eq; apply ne
    cases op with
    | seed => exact eq.symm
    | tap h =>
      obtain ⟨j,hj,m,e,rfl⟩ := h
      rw [eq]
      rcases next_bit _ (ok j hj) m e with h|h <;> rw [h] <;> decide
  have hit := dst.resolve_right (by rw [← (ok i mem).resolve_left top]; exact ne)
  exact ⟨fun j hj => by unfold put; split; exact dst; exact ok j hj,by simp [hit,top]⟩

structure Run (vs : List Target) where
  seed : Table Need
  queued : Target → Bool
  changes : List Target
  trace : Writes vs (Offer vs) seed changes

def Run.cost (a : Run vs) (degree : Target → Nat) :=
  work (vs.filter a.queued ++ a.changes) degree

end Close

def closure (V : Nat) := (3*V+7) * (11*V)

theorem Close.Run.limit (a : Close.Run vs) (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length) :
    a.cost degree ≤ closure vs.length :=
  (Close.close a.seed a.queued a.trace).work degree 9 edges

-- Work in min_elapsed's inner while loop. The clipped floor index
-- stays fixed as the improving offers advance the shared cursor.
private theorem scan_limit (d : Suffix.Slice) (v : Target) (start fuel : Nat) :
    start ≤ Suffix.MinElapsed.scan d v start fuel ∧
    Suffix.MinElapsed.scan d v start fuel ≤ start+fuel := by
  induction fuel generalizing start with
  | zero => rw [Suffix.MinElapsed.scan]; omega
  | succ n ih => rw [Suffix.MinElapsed.scan]; have := ih (start+1); split <;> omega

def scans (d : Suffix.Slice) (i : Nat) : Nat → List Target → Nat
  | _,[] => 0
  | n,v::rest =>
    let m := Suffix.MinElapsed.scan d v n (i-n)
    m-n + scans d i m rest

theorem scan_cost (d : Suffix.Slice) (i start : Nat) (offers : List Target) :
    scans d i start offers ≤ i-start := by
  induction offers generalizing start with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have := scan_limit d v start (i-start)
    have := ih (Suffix.MinElapsed.scan d v start (i-start))
    rw [scans]; dsimp only; omega

-- The ray loop tries self, up to 40 lower poses and one separate
-- infinite-SDF plunge. A span itself also costs one visit.
def waits (V : Nat) := (11 + 1 + 1 + 10 * (1 + 1 + 40 + 1)) * V
def extend (V : Nat) := waits V + 16*V + closure V

-- Drift inspects the previous label plus ten history entries at each
-- vertex, then skips materialization, closure and the dependency scan.
theorem drift (V : Nat) : 11*V ≤ extend V := by unfold extend waits; omega

theorem extend_bound (a : Close.Run vs) (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length)
    (d : Suffix.Slice) (offers floors : List Target) (rows elapsed : Nat)
    (table : Writes vs Floors.Offer (fun _ => 16) floors) (layers : Layers floors rows) :
    waits vs.length + scans d (min elapsed (rows-1)) 1 offers + a.cost degree ≤ extend vs.length := by
  have := layers.limit (Floors.reset_floor table)
  have := scan_cost d (min elapsed (rows-1)) 1 offers
  have := a.limit degree edges
  unfold extend; omega

-- Graph::slice. Each fixed-point round charges a copy, the vertex
-- pass, its 40 ray cells and a stored row. The breaking sweep can use
-- the first row's unused sweep allowance. The reset_floor branches for
-- finite and infinite SDF are disjoint.
def fixed (V H p : Nat) := p * (11*V) + min (H+1) (p*V+1) * (43*V)

private theorem fixed_limit (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length)
    (H rows : Nat) (time : rows ≤ H+1) (layers : Layers xs rows) (pay : Paid vs xs p) :
    work xs degree + rows * (43*vs.length) ≤ fixed vs.length H p := by
  exact Nat.add_le_add (pay.work degree 9 edges)
    (Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨time,layers.limit pay⟩))

-- survives asks for the fixed point, independently of the current
-- deadline. Each saved row after the first improves at least one cap.
def survival (V : Nat) := 64*(11*V) + (64*V+1)*(43*V)

theorem survival_bound (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length)
    (rows : Nat) (layers : Layers xs rows) (log : Writes vs Turns.Offer (fun _ => 0) xs) :
    work xs degree + rows * (43*vs.length) ≤ survival vs.length := by
  have paid := Turns.turn_limits log
  exact Nat.add_le_add (paid.work degree 9 edges)
    (Nat.mul_le_mul_right _ (layers.limit paid))

-- Extra scans above a popped vertex: three spin slots for Approach;
-- productive also follows the plain link, at most 40 rows including
-- the last empty probe. Its uncharged zero-cost jump visits just one.
def extra (xs : List Target) (degree : Target → Nat) (n : Nat) :=
  work xs degree + n * xs.length

private theorem extra_limit (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length)
    (n : Nat) (pay : Paid vs xs p) : extra xs degree n ≤ p * ((11+n)*vs.length) := by
  have e := pay.work degree 9 edges
  have f := Nat.mul_le_mul_left n pay.count
  rw [Nat.mul_left_comm] at f
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add e f

-- Before hard drop opens, setup uses levels 1..H-1, while pressure
-- clones and seeds levels 1..H. Skipped tables use empty write logs.
def setupWork (degree : Target → Nat) (run : Nat → Close.Run vs) : Nat → Nat
  | 0 => 0
  | n+1 => setupWork degree run n + (44*vs.length + (run n).cost degree)

private theorem setup_limit (degree : Target → Nat) (edges : total vs degree ≤ 9*vs.length)
    (run : Nat → Close.Run vs) (n : Nat) :
    setupWork degree run n ≤ n * (44*vs.length + closure vs.length) := by
  induction n with
  | zero => simp [setupWork]
  | succ n ih =>
    rw [setupWork,Nat.succ_mul n]
    exact Nat.add_le_add ih (Nat.add_le_add_left ((run n).limit degree edges) _)

-- A trace for each core table. Use the same fields for bypasses: zero
-- changes and one row for a skipped fixed point, no active seeds or
-- changes for a skipped setup level. Productive has two possible passes
-- at the unique crossing into 20G. Edges count the same link once in
-- each index. No per-vertex incoming bound or queue uniqueness assumed.
structure Build (vs : List Target) (H : Nat) where
  incoming : Target → Nat
  outgoing : Target → Nat
  links : total vs incoming ≤ 9*vs.length
  back : total vs outgoing ≤ 9*vs.length
  safe : Fin 8
  turns : List Target
  turnRows : Nat
  turnLog : Writes vs Turns.Offer (fun _ => 0) turns
  turnLayers : Layers turns turnRows
  turnTime : turnRows ≤ H+1
  floors : List Target
  floorRows : Nat
  floorLog : Writes vs Floors.Offer (fun _ => 16) floors
  floorLayers : Layers floors floorRows
  floorTime : floorRows ≤ H+1
  plain : List Target
  charged : List Target
  lead : Writes vs (Productive.Offer vs false) (fun _ => none) plain
  fast : Writes vs (Productive.Offer vs true) (fun _ => none) charged
  approach : List Target
  natural : Writes vs Natural.Offer (fun _ => Natural.empty) approach
  terminal : List Target
  finalLog : Writes vs (Close.Terminal vs) (fun _ => Close.never) terminal
  pressure : List Target
  records : Writes vs (@Pressure.Offer 41) (fun _ => ⟨0,0,0,0,0⟩) pressure
  setup : Nat → Close.Run vs

-- Count core reverse table passes, not machine instructions. The
-- 20 vertex scans cover initialization/collection outside the repeated
-- rows: two productive passes twice, three cap/floor scans, four natural
-- passes, pressure initialization, and the goal, forced, terminal and
-- active vectors. Each pressure layer has a clone and a seed pass with up to
-- (h-1) attempts at a span, same-row exit and 40 lower cells.
-- Excludes last_turns, peak clock iteration and target-set queries.
def passes (V h : Nat) := 20*V + h*((2 + (h-1)*42)*V) + Pressure.spanScans h

private theorem passes_mono {V W h k : Nat} (v : V ≤ W) (le : h ≤ k) : passes V h ≤ passes W k := by
  unfold passes
  repeat' first | exact v | exact le | exact Nat.sub_le_sub_right le 1 |
    exact Pressure.spanScans_mono le | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

def Build.cost {H : Nat} (a : Build vs H) :=
  let h := if H < a.safe.val then H else 0
  let V := vs.length
  passes V h +
    (work a.turns a.incoming + a.turnRows*(43*V)) +
    (work a.floors a.outgoing + a.floorRows*(43*V)) +
    extra a.plain a.incoming 160 + extra a.charged a.incoming 160 +
    extra a.approach a.incoming 3 + work a.terminal a.incoming +
    work a.pressure a.incoming + setupWork a.incoming a.setup (h-1)

def slice (V H : Nat) :=
  let h := min H 6
  passes V h + fixed V H 64 + fixed V H 16 +
    (10*V+1)*(171*V) + 1*(171*V) + 336*(14*V) + 1*(11*V) +
    205*(11*V) + (h-1)*(44*V + closure V)

theorem slice_bound {H : Nat} (a : Build vs H) : a.cost ≤ slice vs.length H := by
  let h := if H < a.safe.val then H else 0
  let k := min H 6
  have le : h ≤ k := by dsimp only [h,k]; split <;> omega
  have sub := Nat.sub_le_sub_right le 1
  have start := passes_mono (Nat.le_refl vs.length) le
  have setup := Nat.le_trans (setup_limit _ a.links a.setup (h-1))
    (Nat.mul_le_mul_right _ sub)
  have turns := fixed_limit _ a.links H _ a.turnTime a.turnLayers (Turns.turn_limits a.turnLog)
  have floors := fixed_limit _ a.back H _ a.floorTime a.floorLayers (Floors.reset_floor a.floorLog)
  have plain := extra_limit _ a.links 160 (Productive.productive false a.lead)
  have charged := extra_limit _ a.links 160 (Productive.productive true a.fast)
  have natural := extra_limit _ a.links 3 (Natural.approach a.natural)
  have terminal := (Close.terminal a.finalLog).work _ 9 a.links
  have pressure := (Pressure.pressure a.records).work _ 9 a.links
  simp only [Productive.stride,if_true,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_add] at plain charged
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start turns) floors) plain) charged)
    natural) terminal) pressure) setup

theorem extend_mono {V W : Nat} (v : V ≤ W) : extend V ≤ extend W := by
  unfold extend waits closure
  repeat' first | exact v | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem slice_mono {V W H K : Nat} (v : V ≤ W) (h : H ≤ K) : slice V H ≤ slice W K := by
  have small : min H 6 ≤ min K 6 := by omega
  have pred := Nat.sub_le_sub_right small 1
  have rows (p : Nat) : min (H+1) (p*V+1) ≤ min (K+1) (p*W+1) := by
    have := Nat.mul_le_mul_left p v; omega
  simp only [slice,fixed,closure]
  repeat' first | exact v | exact passes_mono v small | exact pred | apply rows | exact Nat.le_refl _ |
    apply Nat.add_le_add | apply Nat.mul_le_mul

end FirstLock.ReverseCost
