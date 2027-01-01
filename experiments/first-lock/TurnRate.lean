import TurnMask

/- Rate calculation for Graph::last_turns. In particular, multiplying by
   the difference of rounded clock endpoints is not division by ten. All
   errors below are in units of the smallest binary64 subnormal. -/
namespace FirstLock.TurnTravel
open Scalar Dominance Micro

def Sdf (f : Scalar) := ∃ k : Nat, 5 ≤ k ∧ k ≤ 41 ∧ f = int k

def faster (x y : Scalar) := if x < y then y else x

def rate (f : Scalar) (soft : Bool) (natural infinite : Scalar) :=
  if !soft then natural else if f == 41 then infinite else faster natural (frac 5 100) * f

def estimate (f : Scalar) (soft : Bool) (g : Scalar) (boost : Nat) :=
  rate f soft (g/10) 40 + int boost / 20

def padding := frac 3 1000000

def low (f : Scalar) (soft : Bool) (g : Scalar) (boost : Nat) :=
  estimate f soft g boost - padding

def high (f : Scalar) (soft : Bool) (g : Scalar) (boost : Nat) :=
  estimate f soft g boost + padding

-- 2^-36 is coarser than every binary64 spacing below 65536. Retain
-- one such cell per later subtraction, in both directions.
def Speed (distance lo hi : Scalar) :=
  (0 ≤ distance.units ∧ distance.units ≤ 5000*(scale:Int) ∧
   lo.units + 41*(fine:Int) ≤ distance.units ∧ distance.units + 41*(fine:Int) ≤ hi.units) ∨
  (50*(scale:Int) ≤ distance.units ∧ 50*(scale:Int) ≤ hi.units)

theorem accurate (n : Int) (d : Nat) (hd : 0 < d) (small : n.natAbs < 2^1090*d) :
    n-(fine:Int)*d ≤ (round n d).units*d ∧ (round n d).units*d ≤ n+(fine:Int)*d := by
  let a := n/((fine:Int)*d)
  have pos : (0:Int) < (fine:Int)*d := Int.mul_pos (by decide) (by omega)
  have l : a*((fine:Int)*d) ≤ n := (Int.le_ediv_iff_mul_le pos).mp (Int.le_refl _)
  have u : n < (a+1)*((fine:Int)*d) := (Int.ediv_lt_iff_lt_mul pos).mp (by dsimp only [a];omega)
  rw [← Int.mul_assoc] at l u
  have fit := round_lattice 1038 (by decide) n d a (a+1) hd small l (Int.le_of_lt u)
  have nn : (0:Int) ≤ d := by omega
  have lb := Int.mul_le_mul_of_nonneg_right fit.1 nn
  have ub := Int.mul_le_mul_of_nonneg_right fit.2 nn
  change a*fine*d ≤ _ at lb
  change _ ≤ (a+1)*fine*d at ub
  rw [Int.add_mul,Int.one_mul,Int.add_mul] at u ub
  omega

private theorem positive {n : Int} {d : Nat} (h : 0 ≤ n) : 0 ≤ (round n d).units := by
  rw [round_value,if_neg (by omega)];omega

private theorem prod_le {x y z : Scalar} (a : 0 ≤ x.units) (b : x.units ≤ y.units)
    (c : 0 ≤ z.units) : (x*z).units ≤ (y*z).units :=
  round_le (Int.mul_nonneg a c) (Int.mul_le_mul_of_nonneg_right b c) (by decide)

private theorem sum_le {x y z : Scalar} (a : 0 ≤ x.units) (b : x.units ≤ y.units)
    (c : 0 ≤ z.units) : (x+z).units ≤ (y+z).units :=
  round_le (Int.add_nonneg a c) (Int.add_le_add_right b _) (by decide)

theorem mul_nonneg {x y : Scalar} (a : 0 ≤ x.units) (b : 0 ≤ y.units) :
    0 ≤ (x*y).units := positive (Int.mul_nonneg a b)

theorem faster_order (x y : Scalar) : (faster x y).units = max x.units y.units := by
  unfold faster;split <;> rename_i h
  · change x.units < y.units at h;omega
  · change ¬ x.units < y.units at h;omega

private theorem distribute (x f : Scalar) (a : 0 ≤ x.units) (b : 0 ≤ f.units) :
    (faster x (frac 5 100)*f).units = (faster (x*f) (frac 5 100*f)).units := by
  rw [faster_order]
  unfold faster;split
  · rename_i lt
    have := prod_le a (Int.le_of_lt lt) b;omega
  · rename_i ge
    have := prod_le (x:=frac 5 100) (y:=x) (by decide) (Int.not_lt.mp ge) b;omega

def Small (x : Scalar) (n : Nat) := 0 ≤ x.units ∧ x.units ≤ (n:Int)*scale
private def Close (x y : Scalar) (n : Nat) :=
  y.units - (n:Int)*fine ≤ x.units ∧ x.units ≤ y.units + (n:Int)*fine
private def Large (x : Scalar) := 80*(scale:Int) ≤ x.units
private def Pair (x y : Scalar) (size error : Nat) :=
  (Small x size ∧ Small y size ∧ Close x y error) ∨ (Large x ∧ Large y)

private def Tick (n : Nat) (f : Scalar) :=
  0 ≤ f.units ∧ (scale:Int)-fine ≤ (n:Int)*f.units ∧ (n:Int)*f.units ≤ (scale:Int)+fine

private theorem clock (s : State) (aligned : s.now.val%5 = 0) :
    let dt := duration s 0
    Tick 10 dt ∧ Tick 20 (frac 1 2*dt) ∧ Small (400*dt) 41 ∧ Close (400*dt) 40 1 := by
  have test : ∀ i : Fin 10,
      let dt := frac (i.val*5+5) 50 - frac (i.val*5) 50
      Tick 10 dt ∧ Tick 20 (frac 1 2*dt) ∧ Small (400*dt) 41 ∧ Close (400*dt) 40 1 := by
    unfold Tick Small Close;decide
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have row : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have step : endTick s 0 - s.now.val = 5 := by
    simp only [endTick,show (0:Fin 10).val = 0 from rfl];omega
  rw [duration];dsimp only;rw [step,row,Nat.add_comm 5];exact test i

-- Compare x * dt to x / n without replacing either rounded operation.
private theorem sample (x f : Scalar) (n : Nat) (den : n=10 ∨ n=20)
    (hx : Small x 1000) (time : Tick n f) :
    Small (x*f) 101 ∧ Small (x/int n) 101 ∧ Close (x*f) (x/int n) 110 := by
  have low := Int.mul_le_mul_of_nonneg_left time.2.1 hx.1
  have up := Int.mul_le_mul_of_nonneg_left time.2.2 hx.1
  rw [Int.mul_sub,← Int.mul_assoc,Int.mul_comm x.units (n:Int),Int.mul_assoc] at low
  rw [Int.mul_add,← Int.mul_assoc,Int.mul_comm x.units (n:Int),Int.mul_assoc] at up
  have fits : (x.units*f.units).natAbs < 2^1090*scale := by
    rcases den with rfl|rfl <;> simp [Small,scale,fine] at hx low up ⊢ <;> omega
  have mul := accurate _ _ (by decide) fits
  change _ ≤ (x*f).units*scale ∧ (x*f).units*scale ≤ _ at mul
  have ratio : x/int n = round (x.units*scale) (n*scale) := by
    change round _ (int n).units.natAbs = _
    rw [integral _ (by omega) (by omega),← Int.ofNat_mul];rfl
  have div := accurate (x.units*scale) (n*scale) (by rcases den with rfl|rfl <;> decide)
    (by rcases den with rfl|rfl <;> simp [Small,scale] at hx ⊢ <;> omega)
  rw [← ratio] at div
  have pm := mul_nonneg hx.1 time.1
  have pd : 0 ≤ (x/int n).units := by rw [ratio];exact positive (Int.mul_nonneg hx.1 (by decide))
  rcases den with rfl|rfl <;>
    simp [Small,Close,scale,fine] at hx low up mul div pd ⊢ <;> omega

private theorem large_sample (x f : Scalar) (hx : 1000*(scale:Int) ≤ x.units) (t : Tick 10 f) :
    Large (x*f) ∧ Large (x/10) := by
  have lb := Int.mul_le_mul_of_nonneg_right hx t.1
  have small := t.2.1
  have limit : 80*(scale:Int) = (↑(83886080:Nat):Int)*quantum := by decide
  unfold Large;rw [limit]
  constructor
  · apply round_lower _ scale 83886080 (by decide) (by decide)
    simp only [quantum,scale,fine,Nat.reducePow] at hx small lb ⊢;omega
  · apply round_lower _ (10:Scalar).units.natAbs 83886080 (by decide) (by decide)
    rw [show (10:Scalar).units.natAbs = 10*scale by decide]
    simp only [quantum,scale,Nat.reducePow] at hx ⊢;omega

theorem times (x : Scalar) (f : Scalar) (k : Nat) (eq : f = int k)
    (lo : 5 ≤ k) (hi : k ≤ 41) (hx : Small x 101) :
    Small (x*f) 4200 ∧ x.units*(k:Int)-fine ≤ (x*f).units ∧
       (x*f).units ≤ x.units*(k:Int)+fine := by
  have units : f.units = (k:Int)*scale := by rw [eq,integral _ (by omega) (by omega)]
  have high := Int.mul_le_mul_of_nonneg_left (show (k:Int) ≤ 41 by omega) hx.1
  have low := Int.mul_nonneg hx.1 (show (0:Int) ≤ k by omega)
  have ok := mul_nonneg hx.1 (show 0 ≤ f.units by rw [units];exact Int.mul_nonneg (by omega) (by decide))
  have h := accurate (x.units*f.units) scale (by decide)
    (by rw [units,← Int.mul_assoc];simp [Small,scale] at hx ⊢;omega)
  change _ ≤ (x*f).units*scale ∧ (x*f).units*scale ≤ _ at h
  rw [units,← Int.mul_assoc] at h
  simp [Small,fine,scale] at hx h ⊢;omega

private theorem bigTimes {x f : Scalar} (h : Large x) (n : (scale:Int) ≤ f.units) :
    Large (x*f) := by
  have lb := Int.mul_le_mul_of_nonneg_left n (Int.le_trans (by decide) h)
  have limit : 80*(scale:Int) = (↑(83886080:Nat):Int)*quantum := by decide
  unfold Large at h ⊢;rw [limit]
  apply round_lower _ scale 83886080 (by decide) (by decide)
  simp only [quantum,scale,Nat.reducePow] at h lb ⊢;omega

private theorem sdf_units {f : Scalar} (sdf : Sdf f) : (scale:Int) ≤ f.units := by
  obtain ⟨k,a,b,rfl⟩ := sdf
  rw [integral _ (by omega) (by omega)]
  simp [scale];omega

private theorem finite {x y f : Scalar} (sdf : Sdf f) (rates : Pair x y 101 110) :
    Pair (faster x (frac 5 100)*f) (faster y (frac 5 100)*f) 4200 5000 := by
  have floor : Small (frac 5 100) 101 := by unfold Small;decide
  rcases rates with ⟨a,b,diff⟩|⟨a,b⟩
  · left
    have small (z : Scalar) (h : Small z 101) : Small (faster z (frac 5 100)) 101 := by
      simp only [Small,faster_order] at floor h ⊢;omega
    obtain ⟨k,l,u,eq⟩ := sdf
    obtain ⟨p,pl,pu⟩ := times _ _ _ eq l u (small x a)
    obtain ⟨q,ql,qu⟩ := times _ _ _ eq l u (small y b)
    refine ⟨p,q,?_⟩
    let left := faster x (frac 5 100)
    let right := faster y (frac 5 100)
    have close : Close left right 110 := by
      simp only [Close,left,right,faster_order] at diff ⊢;omega
    have nn : (0:Int) ≤ k := by omega
    have low := Int.mul_le_mul_of_nonneg_right close.1 nn
    have up := Int.mul_le_mul_of_nonneg_right close.2 nn
    rw [Int.sub_mul] at low
    rw [Int.add_mul] at up
    simp [Close,left,right,fine] at low up pl pu ql qu ⊢;omega
  · right
    have big (z : Scalar) (h : Large z) : Large (faster z (frac 5 100)) := by
      unfold Large at h ⊢;rw [faster_order];omega
    exact ⟨bigTimes (big x a) (sdf_units sdf),bigTimes (big y b) (sdf_units sdf)⟩

private theorem base (f g dt : Scalar) (soft : Bool) (sdf : Sdf f) (pos : 0 ≤ g.units)
    (time : Tick 10 dt) (small : Small (400*dt) 41) (close : Close (400*dt) 40 1) :
    Pair (rate f soft (g*dt) (400*dt)) (rate f soft (g/10) 40) 4200 5000 := by
  have natural : Pair (g*dt) (g/10) 101 110 := by
    rcases Int.le_total g.units (1000*(scale:Int)) with low|high
    · exact .inl (sample g dt 10 (.inl rfl) ⟨pos,low⟩ time)
    · exact .inr (large_sample g dt high time)
  unfold rate;split
  · rcases natural with h|h
    · left;simp [Small,Close,fine,scale] at h ⊢;omega
    · exact Or.inr h
  · split
    · left
      have forty : Small 40 41 := by unfold Small;decide
      simp [Small,Close,fine,scale] at small close forty ⊢;omega
    · exact finite sdf natural

private theorem rate_mono {g h f : Scalar} (soft : Bool) (sdf : Sdf f)
    (pos : 0 ≤ g.units) (le : g.units ≤ h.units) :
    0 ≤ (rate f soft (g/10) 40).units ∧
    (rate f soft (g/10) 40).units ≤ (rate f soft (h/10) 40).units := by
  have x : 0 ≤ (g/10).units := positive (Int.mul_nonneg pos (by decide))
  have y : (g/10).units ≤ (h/10).units :=
    round_le (Int.mul_nonneg pos (by decide)) (Int.mul_le_mul_of_nonneg_right le (by decide)) (by decide)
  unfold rate;split
  · exact ⟨x,y⟩
  · split
    · exact ⟨by decide,Int.le_refl _⟩
    · have lo : 0 ≤ (faster (g/10) (frac 5 100)).units := by rw [faster_order];omega
      have p := Int.le_trans (by decide : (0:Int) ≤ scale) (sdf_units sdf)
      exact ⟨mul_nonneg lo p,prod_le lo (by rw [faster_order,faster_order];omega) p⟩

private theorem estimate_mono {g h f : Scalar} (soft : Bool) (sdf : Sdf f) (boost : Nat)
    (pos : 0 ≤ g.units) (le : g.units ≤ h.units) :
    0 ≤ (estimate f soft g boost).units ∧
    (estimate f soft g boost).units ≤ (estimate f soft h boost).units := by
  obtain ⟨start,cmp⟩ := rate_mono soft sdf pos le
  have raw : 0 ≤ (int boost).units := positive (Int.mul_nonneg (Int.ofNat_nonneg _) (by decide))
  have p : 0 ≤ (int boost/20).units := positive (Int.mul_nonneg raw (by decide))
  exact ⟨positive (Int.add_nonneg start p),sum_le start cmp p⟩

theorem added (x y : Scalar) (a : Small x 4200) (b : Small y 101) :
    Small (x+y) 5000 ∧
    x.units+y.units-fine ≤ (x+y).units ∧ (x+y).units ≤ x.units+y.units+fine := by
  have t := accurate (x.units+y.units) 1 (by decide) (by simp [Small,scale] at a b ⊢;omega)
  have lo : 0 ≤ (x+y).units := positive (Int.add_nonneg a.1 b.1)
  change _ ≤ (x+y).units * _ ∧ (x+y).units * _ ≤ _ at t
  simp [Small,scale,fine] at t a b ⊢;omega

private theorem large_add {x y : Scalar} (h : Large x) (p : 0 ≤ y.units) : Large (x+y) := by
  unfold Large at h ⊢
  rw [show 80*(scale:Int) = (↑(83886080:Nat):Int)*quantum by decide] at h ⊢
  apply round_lower _ 1 83886080 (by decide) (by decide)
  simpa using Int.le_trans h (Int.le_add_of_nonneg_right p)

private theorem summed {x y a b : Scalar} (h : Pair x y 4200 5000)
    (k : Small a 101 ∧ Small b 101 ∧ Close a b 110) :
    Pair (x+a) (y+b) 5000 6000 := by
  rcases h with ⟨p,q,close⟩|⟨u,v⟩
  · obtain ⟨s,left⟩ := added x a p k.1
    obtain ⟨t,right⟩ := added y b q k.2.1
    refine .inl ⟨s,t,?_⟩
    have near := k.2.2
    simp [Close,fine] at close near left right ⊢;omega
  · exact .inr ⟨large_add u k.1.1,large_add v k.2.1.1⟩

private theorem rate_pair (w : World) (s : State) (aligned : s.now.val%5 = 0)
    (sdf : Sdf w.handling.sdf) (pos : 0 ≤ s.gravity.units) :
    Pair (fallDistance w s (duration s 0) false)
      (estimate w.handling.sdf s.soft s.gravity (s.body.turns.val-30)) 5000 6000 := by
  let dt := duration s 0
  let k := s.body.turns.val-30
  let f := w.handling.sdf
  obtain ⟨time,half,small,close⟩ := clock s aligned
  have a := base f s.gravity dt s.soft sdf pos time small close
  have size : Small (int k) 1000 := by
    unfold Small
    rw [integral _ (by dsimp only [k];omega) (by dsimp only [k];omega)]
    simp [k,scale];omega
  have b := sample (int k) (frac 1 2*dt) 20 (.inr rfl) size half
  have eq : int k * (frac 1 2*dt) = frac 1 2*dt*int k := by
    change round _ _ = round _ _;rw [Int.mul_comm]
  rw [eq] at b
  have actual : (fallDistance w s dt false).units =
      (rate f s.soft (s.gravity*dt) (400*dt) + frac 1 2*dt*int k).units := by
    let x := s.gravity*dt
    have ok := mul_nonneg pos time.1
    have positiveSdf : 0 ≤ f.units := Int.le_trans (by decide) (sdf_units sdf)
    have same := distribute x f ok positiveSdf
    simp only [fallDistance,rate,Bool.false_eq_true,if_false,k,f]
    split
    · rfl
    · split
      · rfl
      · change (round ((faster (x*f) (frac 5 100*f)).units+(frac 1 2*dt*int k).units) 1).units =
          (round ((faster x (frac 5 100)*f).units+(frac 1 2*dt*int k).units) 1).units
        rw [same]
  have total := summed a b
  simp only [Pair,Small,Close,Large,estimate] at total ⊢
  rw [show (fallDistance w s (duration s 0) false).units = _ from actual]
  exact total

-- low and peak need only enclose the actual gravity. A very large
-- acceleration need not be approximated: every reachable row is covered.
theorem speed (w : World) (s : State) (g peak : Scalar) (aligned : s.now.val%5 = 0)
    (sdf : Sdf w.handling.sdf) (nn : 0 ≤ g.units) (start : g.units ≤ s.gravity.units)
    (stop : s.gravity.units ≤ peak.units) :
    let k := s.body.turns.val-30
    Speed (fallDistance w s (duration s 0) false)
      (low w.handling.sdf s.soft g k) (high w.handling.sdf s.soft peak k) := by
  let k := s.body.turns.val-30
  let x := estimate w.handling.sdf s.soft g k
  let y := estimate w.handling.sdf s.soft s.gravity k
  let z := estimate w.handling.sdf s.soft peak k
  let d := fallDistance w s (duration s 0) false
  have pos := Int.le_trans nn start
  have l : 0 ≤ x.units ∧ x.units ≤ y.units := estimate_mono s.soft sdf k nn start
  have u : 0 ≤ y.units ∧ y.units ≤ z.units := estimate_mono s.soft sdf k pos stop
  have pad : 200000*(fine:Int) ≤ padding.units ∧ padding.units ≤ (scale:Int) := by decide
  have p : 0 ≤ padding.units := by decide
  have upper := sum_le u.1 u.2 p
  have pair : Pair d y 5000 6000 := rate_pair w s aligned sdf pos
  change Speed d (x-padding) (z+padding)
  rcases pair with ⟨hd,hy,close⟩|⟨hd,hy⟩
  · have lo := accurate (x.units-padding.units) 1 (by decide)
      (by simp [Small,scale] at hy pad ⊢;omega)
    have hi := accurate (y.units+padding.units) 1 (by decide)
      (by simp [Small,scale] at hy pad ⊢;omega)
    change _ ≤ (x-padding).units * _ ∧ (x-padding).units * _ ≤ _ at lo
    change _ ≤ (y+padding).units * _ ∧ (y+padding).units * _ ≤ _ at hi
    refine Or.inl ⟨hd.1,hd.2,?_⟩
    simp [Close,fine] at lo hi close pad ⊢;omega
  · have hz := large_add hy p
    right
    simp [Large,scale] at hd hz ⊢;omega

end FirstLock.TurnTravel
