import OrbitEntry

/- The orbit feeder is needed only for the length k whose full-charge
   excess lands at a half-microcell. Shorter uncut waits never gain a
   cell. Length k can gain at most one; k+1 always earns it at full
   charge, independent of the launch row and the frame subslot. -/
namespace FirstLock.OrbitFeeder
open Scalar OrbitEntry Aperture
open BoundaryFlight.Stride (cell cell_range rate sharp)

variable {g : Scalar} {m k n : Nat} {s : State} {w : World} {d : Fin 10} {b : Body}

structure Tie (g : Scalar) (m k : Nat) : Prop where
  range : 0 ≤ g ∧ g < 20
  whole : 1 ≤ m ∧ m ≤ 3
  width : 2 ≤ k ∧ k ≤ 10
  half : halfTie g m k

private theorem Tie.band (h : Tie g m k) (len : n ≤ k+1) :
    0 ≤ (n:Int)*excess g m ∧ (n:Int)*excess g m*5000000 ≤ 77*(scale:Int) ∧
    (n < k → (n:Int)*excess g m*5000000 ≤ 46*(scale:Int)) ∧
    (n = k+1 → 53*(scale:Int) ≤ (n:Int)*excess g m*5000000) := by
  have width := h.width
  obtain ⟨low,high⟩ := half_band h.range h.whole.2 width.2 h.half
  have pos : 0 ≤ excess g m := by
    apply Int.not_lt.mp;intro bad
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg k) (Int.le_of_lt bad)
    simp only [scale,Nat.reducePow] at low;omega
  have le := Int.mul_le_mul_of_nonneg_right (show 2*(n:Int) ≤ 3*(k:Int) by omega) pos
  rw [Int.mul_assoc,Int.mul_assoc] at le
  refine ⟨Int.mul_nonneg (by omega) pos,by omega,?_,?_⟩
  · intro short
    have earlier := Int.mul_le_mul_of_nonneg_right (show 10*(n:Int) ≤ 9*(k:Int) by omega) pos
    rw [Int.mul_assoc,Int.mul_assoc] at earlier;omega
  · intro full
    have later := Int.mul_le_mul_of_nonneg_right (show 11*(k:Int) ≤ 10*(n:Int) by omega) pos
    rw [Int.mul_assoc,Int.mul_assoc] at later;omega

-- A launch with less gravity or fewer turns cannot exceed the same
-- bound. The price of the first flight is paid before any record.
theorem Tie.upper (h : Tie g m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (pos : 0 ≤ s.gravity.units) (up : s.gravity ≤ g)
    (len : d.val+1 ≤ k+1) :
    -sharp (-(distance w s d).units) ≤ (d.val+1:Int)*m*1000000 + if d.val+1 < k then 0 else 1 := by
  have small := Int.le_trans up (Int.le_of_lt h.range.2)
  have sample := travel_error (w:=w) aligned cut natural ⟨pos,Int.le_trans small (by decide)⟩
  have limit : rate s ≤ excess g m + 20*(m:Int)*scale := by
    change s.gravity.units ≤ g.units at up
    simp only [rate,excess,scale,Nat.reducePow];omega
  have cmp := Int.mul_le_mul_of_nonneg_left limit (show 0 ≤ (d.val+1:Int) by omega)
  rw [Int.mul_add,←Int.mul_assoc (d.val+1:Int) _ (scale:Int),Int.mul_left_comm (d.val+1:Int) 20] at cmp
  obtain ⟨_,large,short,_⟩ := h.band len
  rw [Int.ofNat_succ] at large short
  split
  · rename_i early
    have cap := short early
    simp only [sharp,scale,Nat.reducePow] at cap sample cmp ⊢;omega
  · simp only [sharp,scale,Nat.reducePow] at large sample cmp ⊢;omega

private theorem Tie.measured (h : Tie s.gravity m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (full : s.body.turns.val = 63) :
    (20*(distance w s d).units -
      ((d.val+1:Int)*excess s.gravity m+20*((d.val+1:Int)*m)*scale)).natAbs*100000000000 ≤ 3*scale := by
  have small : 0 ≤ s.gravity.units ∧ s.gravity.units ≤ 400*(scale:Int) :=
    ⟨Int.le_trans (by decide : 0 ≤ (0:Scalar).units) h.range.1,Int.le_trans (Int.le_of_lt h.range.2) (by decide)⟩
  have sample := travel_error (w:=w) aligned cut natural small
  have eq : rate s = excess s.gravity m + 20*(m:Int)*scale := by
    simp only [rate,excess,full,scale,Nat.reducePow] at small ⊢;omega
  rw [eq,Int.mul_add,←Int.mul_assoc (d.val+1:Int) _ (scale:Int),Int.mul_left_comm (d.val+1:Int) 20] at sample
  exact sample

theorem Tie.lower (h : Tie s.gravity m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (full : s.body.turns.val = 63) (len : d.val+1 ≤ k+1) :
    (d.val+1:Int)*m*1000000 + (if d.val+1 = k+1 then 1 else 0) ≤ sharp (distance w s d).units := by
  have sample := h.measured (w:=w) aligned cut natural full
  obtain ⟨low,_,_,last⟩ := h.band len
  rw [Int.ofNat_succ] at low last
  split
  · rename_i long
    have bound := last long
    simp only [sharp,scale,Nat.reducePow] at bound sample ⊢;omega
  · simp only [sharp,scale,Nat.reducePow] at low sample ⊢;omega

-- A spare row in the launch mask suffices to avoid clipping. Bound
-- the raw distance, not the rounded displacement used for the cell.
theorem Tie.travel (h : Tie s.gravity m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (full : s.body.turns.val = 63) (len : d.val+1 ≤ k+1) :
    1 ≤ distance w s d ∧ (distance w s d).units ≤ ((d.val+1:Int)*m+1)*scale := by
  have sample := h.measured (w:=w) aligned cut natural full
  have charge := (half_band h.range h.whole.2 h.width.2 h.half).1
  have pos : 0 ≤ excess s.gravity m := by
    have := (h.band (n:=1) (by omega)).1
    simpa using this
  have atLeast := Int.mul_le_mul_of_nonneg_right
    (show (k:Int) ≤ 10*(d.val+1:Int) by have := h.width;omega) pos
  rw [Int.mul_assoc] at atLeast
  have atMost := (h.band len).2.1
  rw [Int.ofNat_succ] at atMost
  have rows := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (d.val+1:Int) by omega) (Int.ofNat_nonneg m)
  have := h.whole
  change (1:Scalar).units ≤ _ ∧ _
  simp only [Int.one_mul,unit_one,scale,Nat.reducePow] at sample charge rows atMost ⊢;omega

-- A flight starting one cell below the previous maximum cannot raise
-- it. This is the case removed by the rose test in the recurrence.
theorem Tie.gain (h : Tie g m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (pos : 0 ≤ s.gravity.units) (up : s.gravity ≤ g)
    (len : d.val+1 ≤ k) (fly : OrbitEntry.Flight w s.body b (distance w s d))
    (paid : (d.val+1:Int)*m ≤ rows s.body b) :
    cell b ≤ cell s.body + if d.val+1 < k then 0 else 1 := by
  have high := h.upper (w:=w) aligned cut natural pos up (by omega)
  obtain ⟨_,_,z,_,le,rem⟩ := fly
  have span := cell_range s.body
  dsimp only at rem;split <;> split at high <;> omega

-- An interior merged flight and a short feeder have exact outcomes.
-- The tied k-beat interval between them still needs its row sample.
theorem Tie.outcome (h : Tie s.gravity m k) (aligned : s.now.val%5 = 0) (cut : legalCut s d)
    (natural : s.soft = false) (full : s.body.turns.val = 63)
    (len : d.val+1 < k ∨ d.val+1 = k+1) (room : cell s.body+1 < 1000000)
    (fly : OrbitEntry.Flight w s.body b (distance w s d)) :
    rows s.body b = (d.val+1:Int)*m ∧
    cell b = cell s.body + if d.val+1 < k then 0 else 1 := by
  have pos : 0 ≤ s.gravity.units := Int.le_trans (by decide : 0 ≤ (0:Scalar).units) h.range.1
  have high := h.upper (w:=w) aligned cut natural pos (Int.le_refl _) (by omega)
  have low := h.lower (w:=w) aligned cut natural full (by omega)
  obtain ⟨_,_,z,l,u,rem⟩ := fly
  have span := cell_range s.body
  dsimp only at rem;split at high <;> split at low <;> split <;> omega

end FirstLock.OrbitFeeder
