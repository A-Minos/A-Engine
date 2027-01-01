import ApproachHeight

/- Bridge Graph::slice's natural-lock profile to Reach. The enable test
   divides by ten, the stored bound multiplies by rounded 0.1, and actual
   travel uses two independently rounded frame endpoints. -/
namespace FirstLock.Approach
open Scalar Micro Dominance TurnTravel

private def rawBeat (peak f : Scalar) := faster (peak * frac 1 10) (frac 5 100) * f

def softRate (peak f : Scalar) : Nat :=
  let padded := rawBeat peak f + padding
  ((if 40 < padded then 40 else padded) * 1000000).ceil.toNat

variable {w : World} {s : State} {peak f x : Scalar} {k n : Nat}

-- Hence ceil().toNat also models the saturating cast to u32.
theorem softRate_bound (peak : Scalar) (nonneg : 0 ≤ f.units) : softRate peak f ≤ 40000000 := by
  let x := rawBeat peak f + padding
  let y : Scalar := if 40 < x then 40 else x
  have low : 0 ≤ (rawBeat peak f).units := by
    apply mul_nonneg _ nonneg
    rw [faster_order];exact Int.le_trans (by decide) (Int.le_max_right ..)
  have pos : 0 ≤ x.units := by
    have le : (round 0 1).units ≤ x.units :=
      round_le (Int.le_refl _) (Int.add_nonneg low (by decide)) (by decide)
    exact Int.le_trans (by decide) le
  have bounds : 0 ≤ y.units ∧ y.units ≤ (40:Scalar).units := by
    dsimp only [y];split
    · decide
    · exact ⟨pos,Int.not_lt.mp (by assumption)⟩
  have cap : (y*1000000).units ≤ ((40:Scalar)*1000000).units :=
    round_le (Int.mul_nonneg bounds.1 (by decide)) (Int.mul_le_mul_of_nonneg_right bounds.2
      (by decide)) (by decide)
  rw [show ((40:Scalar)*1000000).units = 40000000*(scale:Int) by decide] at cap
  change (-(-(y*1000000).units / (scale:Int))).toNat ≤ 40000000
  have lower : -40000000 ≤ -(y*1000000).units / (scale:Int) := by
    apply (Int.le_ediv_iff_mul_le (by decide : (0:Int) < scale)).mpr
    rw [Int.neg_mul];exact Int.neg_le_neg cap
  apply (show ∀ z : Int, z ≤ 40000000 → z.toNat ≤ 40000000 from by
    intro z le;cases z
    · exact Int.ofNat_le.mp le
    · exact Nat.zero_le _)
  simpa only [Int.neg_neg] using Int.neg_le_neg lower

-- A huge restored gravity cannot pass the guard, even if the first
-- multiplication overflows. Use monotonicity before applying accurate.
private theorem peak_limit (eq : f = int k) (lo : 5 ≤ k) (hi : k ≤ 40)
    (guard : faster (peak/10) (frac 5 100) * f ≤ 10) : peak.units ≤ 30*(scale:Int) := by
  apply Int.not_lt.mp;intro high
  have div : ((30:Scalar)/10).units ≤ (peak/10).units := by
    apply round_le (by decide) _ (by decide)
    exact Int.mul_le_mul_of_nonneg_right (by rw [show (30:Scalar).units = 30*(scale:Int) by decide];omega)
      (by decide)
  have left : (3:Scalar).units ≤ (faster (peak/10) (frac 5 100)).units := by
    rw [faster_order];exact Int.le_trans (Int.le_trans (by decide) div) (Int.le_max_left ..)
  have right : (5:Scalar).units ≤ f.units := by
    rw [eq,integral _ (by omega) (by omega),show (5:Scalar).units = 5*(scale:Int) by decide]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have large : ((3:Scalar)*5).units ≤ (faster (peak/10) (frac 5 100)*f).units := by
    apply round_le (by decide) _ (by decide)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left right (by decide))
      (Int.mul_le_mul_of_nonneg_right left (Int.le_trans (by decide) right))
  exact (by decide : ¬((3:Scalar)*5).units ≤ (10:Scalar).units) (Int.le_trans large guard)

private def Tick (den : Int) (n : Nat) (x : Scalar) :=
  0 ≤ x.units ∧ (n:Int)*scale-fine ≤ den*x.units ∧ den*x.units ≤ (n:Int)*scale+fine

private theorem duration_ticks (s : State) (d : Fin 10) (aligned : s.now.val%5 = 0) :
    Tick 10 (d.val+1) (duration s d) ∧ Tick 20 (d.val+1) (frac 1 2 * duration s d) := by
  have grid : ∀ i j : Fin 10,
      let dt := frac (i.val*5+(j.val+1)*5) 50 - frac (i.val*5) 50
      Tick 10 (j.val+1) dt ∧ Tick 20 (j.val+1) (frac 1 2 * dt) := by unfold Tick;decide
  let i : Fin 10 := ⟨s.now.val%50/5,by omega⟩
  have stamp : s.now.val%50 = i.val*5 := by dsimp only [i];omega
  have diff : endTick s d-s.now.val+s.now.val%50 = i.val*5+(d.val+1)*5 := by
    dsimp only [endTick,i];omega
  rw [duration];dsimp only;rw [diff,stamp];exact grid i d

-- Both the natural distance and the half-frame rotation term use this
-- product bound. 'fine' is 2^-36 rows, not one microcell.
private theorem product {den : Int} {dt : Scalar} (kind : den = 10 ∨ den = 20)
    (ticks : Tick den n dt) (count : n ≤ 10) (ok : Small x 33) :
    Small (x*dt) 101 ∧ (n:Int)*x.units-60*fine ≤ den*(x*dt).units ∧
      den*(x*dt).units ≤ (n:Int)*x.units+60*fine := by
  have low := Int.mul_le_mul_of_nonneg_left ticks.2.1 ok.1
  have up := Int.mul_le_mul_of_nonneg_left ticks.2.2 ok.1
  rw [Int.mul_sub,← Int.mul_assoc,Int.mul_comm x.units (n:Int),Int.mul_left_comm] at low
  rw [Int.mul_add,← Int.mul_assoc x.units (n:Int),Int.mul_comm x.units (n:Int),Int.mul_left_comm] at up
  have cap := Int.mul_le_mul_of_nonneg_right (show (n:Int) ≤ 10 by omega) ok.1
  have nn := Int.mul_nonneg (Int.ofNat_nonneg n) ok.1
  have bound : (x.units*dt.units).natAbs < 2^1090*scale := by
    rcases kind with rfl|rfl <;> simp only [Small,scale,fine,Nat.reducePow] at ok low up ⊢ <;> omega
  have err := accurate _ _ (by decide) bound
  change _ ≤ (x*dt).units*scale ∧ (x*dt).units*scale ≤ _ at err
  have pos := mul_nonneg ok.1 ticks.1
  rcases kind with rfl|rfl <;>
    simp only [Small,scale,fine,Nat.reducePow] at ok low up err ⊢ <;> omega

private theorem divide (pos : 0 ≤ peak.units) (small : peak.units ≤ 30*(scale:Int)) :
    Small (peak/10) 101 ∧ peak.units ≤ 10*(peak/10).units+10*fine := by
  have den : (10:Scalar).units.natAbs = 10*scale := by decide
  have fit := accurate (peak.units*scale) (10:Scalar).units.natAbs (by decide)
    (by rw [den];simp only [scale,Nat.reducePow] at small ⊢;omega)
  change _ ≤ (peak/10).units*_ ∧ (peak/10).units*_ ≤ _ at fit
  have zero : ((0:Scalar)/10).units ≤ (peak/10).units := by
    apply round_le (by decide) _ (by decide)
    exact Int.mul_le_mul_of_nonneg_right (by rwa [unit_zero]) (by decide)
  rw [show ((0:Scalar)/10).units = 0 by decide] at zero
  simp only [Small,den,scale,fine,Nat.reducePow] at small fit ⊢;omega

-- Multiply by the actual SDF. Its integer bounds control the rounding
-- budget even when the two samples choose different sides of max(.,.05).
private theorem scaled {y : Scalar} (eq : f = int k) (lo : 5 ≤ k) (hi : k ≤ 40)
    (sx : Small x 101) (sy : Small y 101) (count : n ≤ 10)
    (le : x.units ≤ (n:Int)*y.units+70*fine) :
    Small (x*f) 4200 ∧ max x.units (x*f).units ≤ (n:Int)*(y*f).units + 3000*fine := by
  obtain ⟨ok,lower,upper⟩ := times x f k eq lo (by omega) sx
  have start := Int.mul_le_mul_of_nonneg_right le (show (0:Int) ≤ k by omega)
  rw [Int.add_mul,Int.mul_assoc (n:Int)] at start
  have stop := Int.mul_le_mul_of_nonneg_left (times y f k eq lo (by omega) sy).2.1
    (Int.ofNat_nonneg n)
  rw [Int.mul_sub] at stop
  have larger := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ k by omega) sx.1
  refine ⟨ok,?_⟩
  simp only [fine,Nat.reducePow] at lower upper start stop ⊢;omega

private theorem fast_small (h : Small x 101) : Small (faster x (frac 5 100)) 101 := by
  have floor : Small (frac 5 100) 101 := by unfold Small;decide
  simp only [Small,faster_order] at floor h ⊢;omega

private theorem beat_limit (eq : f = int k) (lo : 5 ≤ k) (hi : k ≤ 40)
    (guard : faster (peak/10) (frac 5 100) * f ≤ 10) (pos : 0 ≤ peak.units) :
    Small (rawBeat peak f) 11 := by
  have cap := peak_limit eq lo hi guard
  obtain ⟨size,_,prod⟩ := product (x:=peak) (den:=10) (n:=1) (dt:=frac 1 10)
    (.inl rfl) (by unfold Tick;decide) (by decide)
    ⟨pos,Int.le_trans cap (by decide)⟩
  obtain ⟨small,div⟩ := divide pos cap
  obtain ⟨ok,limit⟩ := scaled eq lo hi (fast_small size) (fast_small small) (n:=1) (by decide)
    (by rw [faster_order,faster_order];simp only [fine,Nat.reducePow] at prod div ⊢;omega)
  change _ ≤ (10:Scalar).units at guard
  rw [show (10:Scalar).units = 10*(scale:Int) by decide] at guard
  exact ⟨ok.1,by simp only [rawBeat,scale,fine,Nat.reducePow] at guard limit ⊢;omega⟩

-- The rounded product may be above 65536, too large for `accurate`.
-- Its 2^-20 lattice error is incurred AFTER multiplying by a million.
private theorem microcells (small : Small x 12) :
    1000000*x.units-quantum ≤ (↑((x*1000000).ceil.toNat):Int)*scale := by
  let a := (1000000*x.units)/(quantum:Int)
  have exact : (1000000:Scalar).units = 1000000*(scale:Int) := by decide
  have bound := round_interval (x.units*(1000000:Scalar).units) scale a (a+1) (by decide)
    (by rw [exact];simp only [Small,scale,Nat.reducePow] at small ⊢;omega)
    (by rw [exact];simp only [a,quantum,scale,Nat.reducePow];omega)
    (by rw [exact];simp only [a,quantum,scale,Nat.reducePow];omega)
  have lower : a*quantum ≤ (x*1000000).units := bound.1
  have ceil : (x*1000000).units ≤ (↑((x*1000000).ceil.toNat):Int)*scale := by
    have le := Int.ediv_mul_le (-(x*1000000).units) (by decide : (scale:Int) ≠ 0)
    have nonneg := Int.mul_le_mul_of_nonneg_right (Int.self_le_toNat (x*1000000).ceil)
      (by decide : (0:Int) ≤ scale)
    apply Int.le_trans _ nonneg
    unfold Scalar.ceil;rw [Int.neg_mul]
    simpa only [Int.neg_neg] using Int.neg_le_neg le
  exact Int.le_trans (by simp only [a,quantum,Nat.reducePow] at lower ⊢;omega) ceil

-- Of the three microcells added by Graph::slice, at least 2.9 remain
-- before comparing the actual cut to the one-beat rate.
private theorem padded (h : Small (rawBeat peak f) 11) :
    10000000*(rawBeat peak f).units + 29*scale ≤ 10*(softRate peak f:Int)*scale := by
  have pad : 200000*(fine:Int) ≤ padding.units ∧ padding.units ≤ 210000*(fine:Int) := by decide
  have x : Small (rawBeat peak f) 4200 := ⟨h.1,Int.le_trans h.2 (by decide)⟩
  have y : Small padding 101 := by unfold Small;decide
  obtain ⟨ok,low,high⟩ := added _ _ x y
  have limit : Small (rawBeat peak f + padding) 12 :=
    ⟨ok.1,by simp only [Small,scale,fine,Nat.reducePow] at h pad high ⊢;omega⟩
  have notClipped : ¬(40:Scalar) < rawBeat peak f + padding :=
    Int.not_lt.mpr (Int.le_trans limit.2 (by decide))
  simp only [softRate,if_neg notClipped]
  have pay := microcells limit
  simp only [scale,quantum,fine,Nat.reducePow] at pad low pay ⊢;omega

private def base (x f : Scalar) (soft : Bool) :=
  if !soft then x else faster (x*f) (frac 5 100*f)

private theorem base_limit (eq : f = int k) (lo : 5 ≤ k) (hi : k ≤ 40)
    (soft : Bool) (pos : 0 ≤ s.gravity.units) (high : s.gravity.units ≤ peak.units)
    (cap : peak.units ≤ 30*(scale:Int)) {dt : Scalar} (tick : Tick 10 n dt)
    (nonzero : 1 ≤ n) (count : n ≤ 10) :
    Small (base (s.gravity*dt) f soft) 4200 ∧
    (base (s.gravity*dt) f soft).units ≤ (n:Int)*(rawBeat peak f).units + 3000*fine := by
  obtain ⟨size,_,actual⟩ := product (.inl rfl) tick count (x:=s.gravity)
    ⟨pos,Int.le_trans high (Int.le_trans cap (by decide))⟩
  obtain ⟨tiny,beat,_⟩ := product (x:=peak) (den:=10) (n:=1) (dt:=frac 1 10)
    (.inl rfl) (by unfold Tick;decide) (by decide)
    ⟨Int.le_trans pos high,Int.le_trans cap (by decide)⟩
  let y := faster (peak * frac 1 10) (frac 5 100)
  have le : s.gravity.units ≤ 10*y.units+60*fine := by
    dsimp only [y];rw [faster_order]
    simp only [fine,Nat.reducePow] at beat ⊢;omega
  have up := Int.mul_le_mul_of_nonneg_left le (Int.ofNat_nonneg n)
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 10] at up
  obtain ⟨fast,cost⟩ := scaled eq lo hi size (fast_small tiny) (n:=n) count
    (by change _ ≤ (n:Int)*y.units+70*fine
        simp only [fine,Nat.reducePow] at actual up ⊢;omega)
  have one : (frac 5 100).units ≤ (n:Int)*y.units := by
    have lower : (frac 5 100).units ≤ y.units := by dsimp only [y];rw [faster_order];omega
    have nn := (fast_small tiny).1
    exact Int.le_trans lower (by
      simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ n by omega) nn)
  obtain ⟨slow,cost'⟩ := scaled eq lo hi (x:=frac 5 100) (by unfold Small;decide)
    (fast_small tiny) (n:=n) count (Int.le_trans one (Int.le_add_of_nonneg_right (by decide)))
  unfold base;split
  · exact ⟨⟨size.1,Int.le_trans size.2 (by decide)⟩,Int.le_trans (Int.le_max_left ..) cost⟩
  · simp only [Small,rawBeat,faster_order] at fast slow cost cost' ⊢;omega

private theorem charged {dt : Scalar} {j : Nat} (tick : Tick 20 n (frac 1 2*dt))
    (count : n ≤ 10) (cap : j ≤ 33) :
    Small (frac 1 2*dt*int j) 101 ∧
      20*(frac 1 2*dt*int j).units ≤ (n:Int)*j*scale+60*fine := by
  have exact : (int j).units = (j:Int)*scale := integral _ (by omega) (by omega)
  have size : Small (int j) 33 := by simp only [Small,exact,scale,Nat.reducePow];omega
  obtain ⟨ok,_,up⟩ := product (.inr rfl) tick count size
  have comm : int j*(frac 1 2*dt) = frac 1 2*dt*int j := by
    change round _ _ = round _ _;rw [Int.mul_comm]
  rw [comm,exact,← Int.mul_assoc] at up
  rw [comm] at ok
  exact ⟨ok,up⟩

private theorem segment_fits {y : Scalar} {j : Nat} (beat : Small (rawBeat peak f) 11)
    (count : 1 ≤ n ∧ n ≤ 10) (cap : j ≤ 33) (sx : Small x 4200) (sy : Small y 101)
    (base : x.units ≤ (n:Int)*(rawBeat peak f).units + 3000*fine)
    (boost : 20*y.units ≤ (n:Int)*j*scale+60*fine) :
    Fits (softRate peak f) n j (x+y) := by
  obtain ⟨size,_,total⟩ := added x y sx sy
  have credit := Int.mul_le_mul_of_nonneg_left (padded beat) (Int.ofNat_nonneg n)
  rw [Int.mul_add,Int.mul_left_comm (n:Int) 10000000,
    ← Int.mul_assoc (n:Int) (10*(softRate peak f:Int)),Int.mul_left_comm (n:Int) 10] at credit
  have room := Int.mul_le_mul_of_nonneg_left beat.2 (Int.ofNat_nonneg n)
  have turns : (n:Int)*j ≤ 330 := Int.ofNat_le.mpr (Nat.mul_le_mul count.2 cap)
  unfold Fits
  rw [Int.mul_add (n:Int),← Int.mul_assoc (n:Int) (j:Int)]
  have nn := size.1
  simp only [scale,fine,Nat.reducePow] at base boost credit total room ⊢;omega

theorem rate_reach {inside : State → Bool} (finite : ∃ k : Nat, 5 ≤ k ∧ k ≤ 40 ∧ w.handling.sdf = int k)
    (guard : faster (peak/10) (frac 5 100) * w.handling.sdf ≤ 10)
    (bounds : ∀ s, inside s → s.now.val%5 = 0 ∧ 0 ≤ s.gravity.units ∧ s.gravity.units ≤ peak.units) :
    Reach w inside (softRate peak w.handling.sdf) := by
  obtain ⟨k,lo,hi,eq⟩ := finite
  have finiteDrop : (w.handling.sdf == 41) = false := by
    apply (beq_eq_false_iff_ne ..).mpr
    intro infinite
    have same := congrArg Scalar.units (eq.symm.trans infinite)
    rw [integral _ (by omega) (by omega),show (41:Scalar).units = 41*(scale:Int) by decide] at same
    simp only [scale,Nat.reducePow] at same;omega
  constructor
  intro s mem _ d _
  obtain ⟨aligned,pos,high⟩ := bounds _ mem
  obtain ⟨time,half⟩ := duration_ticks s d aligned
  have cap : boost s ≤ 33 := by unfold boost;omega
  obtain ⟨sx,baseBound⟩ := base_limit eq lo hi s.soft pos high (peak_limit eq lo hi guard)
    time (by omega) (by omega)
  obtain ⟨sy,extra⟩ := charged half (by omega) cap
  have same : fallDistance w s (duration s d) false =
      base (s.gravity*duration s d) w.handling.sdf s.soft + frac 1 2*duration s d*int (boost s) := by
    simp only [fallDistance,base,boost,finiteDrop,Bool.false_eq_true,if_false,faster];rfl
  rw [same]
  exact segment_fits (beat_limit eq lo hi guard (Int.le_trans pos high)) ⟨by omega,by omega⟩
    cap sx sy baseBound extra

end FirstLock.Approach
