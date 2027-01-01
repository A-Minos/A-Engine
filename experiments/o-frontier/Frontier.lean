import Lean

/- O after the Hold on turn 40, SDF infinity, 0.02G, one beat = 0.1 frame.
   An O is indexed by its bottom-left cell. Prices are lower bounds on
   1660 * beats + 1000 - phase, with phase rounded up to thousandths.
   We check the certificate against every move, without trusting search.rs. -/
namespace OFrontier
abbrev X := Fin 9
abbrev Y := Fin 30

-- Columns from the client's first 39 locks, bit zero at the floor.
def cols := [1964574,2883571,66978496,248531455,517996409,0,0,2143022592,3238002623,1638391]
def clear (x : X) (y : Nat) : Bool :=
  ((cols.getD x.val 0 ||| cols.getD (x.val+1) 0) &&& (3 <<< y)) == 0

def cut (v : Nat) := if v%1660 ≥ 1000 then v/1660*1660+1660 else v

-- The well widens at y=7. The floor is free but has no way back up.
def price (x : X) (y : Y) : Nat :=
  if y.val == 1 && 4 ≤ x.val && x.val ≤ 6 then cut 28000
  else if y.val > 1 && (x.val == 5 || (x.val == 6 && y.val ≤ 7)) then 1000*(29-y.val)
  else 0

def shaft (x : X) (u v : Y) : Bool :=
  v.val ≤ u.val && clear x v.val &&
    ((List.range (u.val-v.val)).all fun d => clear x (v.val+d+1))

def support (x : X) (y : Y) := y.val == 0 || !clear x (y.val-1)

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
private theorem horizontal : ∀ x z : X, ∀ y : Y,
    x.val+1 ≥ z.val → z.val+1 ≥ x.val → clear x y.val → clear z y.val →
    price z y ≤ price x y := by decide

private theorem vertical : ∀ x : X, ∀ u v : Y, shaft x u v →
    price x v ≤ cut (price x u + 1000*(u.val-v.val)) ∧
    (support x v → price x v ≤ (price x u)/1660*1660) := by decide

/- O rotations do not displace it. Allow arbitrary sideways steps, waits,
   and even free slams with arbitrary new phase. A natural descent may skip
   input instants. With at most 63 rotation resets its speed is at most
   1.652 rows/beat, with 0.008 extra for rounding. -/
inductive Reach : X → Y → Nat → Nat → Prop
  | birth {f} : 0 < f → f ≤ 1000 → Reach 4 29 0 f
  | side {x z : X} {y : Y} {t f} : Reach x y t f → x.val+1 ≥ z.val → z.val+1 ≥ x.val →
      clear x y.val → clear z y.val → Reach z y t f
  | slam {x u v t f g} : Reach x u t f → shaft x u v → support x v → 0 < g → g ≤ 1000 → Reach x v t g
  | fall {x u v t f g k} : Reach x u t f → shaft x u v → 0 < g → g ≤ 1000 →
      1000*(u.val-v.val)+g ≤ f+1660*k → Reach x v (t+k) g

-- At a decision point the cheapest label subsumes every more expensive
-- label at the same pose. This uses the relaxed wait, not a real keypress.
theorem subsumes {x y t f u g} (h : Reach x y t f) (hi : f ≤ 1000)
    (lo : 0 < g) (cap : g ≤ 1000) (cheaper : 1660*t + g ≤ 1660*u + f) :
    Reach x y u g := by
  have ok : clear x y.val := by
    cases h with
    | birth => decide
    | side _ _ _ _ b => exact b
    | slam _ lane _ _ _ | fall _ lane _ _ _ =>
      simp [shaft] at lane
      exact lane.1.2
  have lane : shaft x y y := by simp [shaft, ok, show List.range 0 = [] from rfl]
  have step := Reach.fall (k := u-t) h lane lo cap (by omega)
  rwa [show t+(u-t) = u by omega] at step

private theorem meter {x y t f} (h : Reach x y t f) : price x y + f ≤ 1660*t + 1000 ∧ 0 < f := by
  induction h with
  | birth lo hi =>
    have zero : price 4 29 = 0 := by decide
    omega
  | side _ l r a b ih => have := horizontal _ _ _ l r a b; omega
  | slam _ lane endAt lo hi ih => have := (vertical _ _ _ lane).2 endAt; omega
  | fall _ lane lo hi speed ih =>
    have bound := (vertical _ _ _ lane).1
    unfold cut at bound
    split at bound <;> omega

theorem at_least_seventeen {t f} (route : Reach 4 1 t f) : 17 ≤ t := by
  have := meter route
  have cost : price 4 1 = 28220 := by decide
  omega

-- A matching witness in the relaxation. The client replays the physical inputs.
theorem seventeen_suffices : Reach 4 1 17 344 := by
  apply Reach.side (x := 5)
  apply Reach.fall (u := 12) (t := 10) (k := 7) (f := 480)
  apply Reach.fall (u := 29) (t := 0) (k := 10) (f := 960)
  apply Reach.side (x := 4)
  apply Reach.birth
  all_goals decide

/- Constructive sweep. At an airborne decision with price 1650*t+d,
   fractional height p (millionths) is at least 900000-1000*d. The O can
   rotate in place: 30+n turns add 50000*n millionths in one beat. Gravity
   up to 0.080025G plus rounding the fractional step contributes 0..8004.
   A new low resets the counter. We only use these transitions when the
   destination is still airborne, so the fractional step has room to run. -/
def charge (p : Nat) := min 33 ((1980000 - p) / 50000)

theorem one_row {d p g : Nat} (hd : d < 900)
    (hp : 900000 ≤ p + 1000*d) (hi : p < 1000000) (hg : g ≤ 8004) :
    let q := p + charge p * 50000 + g
    19 ≤ charge p ∧ charge p ≤ 33 ∧
    1900000 ≤ q + 1000*(d - 650) ∧ 1000000 < q ∧ q < 2000000 := by
  unfold charge
  simp only [Nat.min_def]
  split <;> omega

-- Bypassing the intermediate row is permitted only if the new deficit
-- d+350 fits. Otherwise the sweep must commit to a one-row decision.
theorem two_rows {d p g : Nat} (hd : d + 350 < 900)
    (hp : 900000 ≤ p + 1000*d) (hi : p < 1000000) (hg : g ≤ 8004) :
    let q := p + 1650000 + g
    2900000 ≤ q + 1000*(d + 350) ∧ 2000000 < q ∧ q < 3000000 := by
  omega

end OFrontier
