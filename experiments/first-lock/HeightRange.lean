import RawPose

/- Count raw heights, not decimal phases. A translation can discard low
   bits. Record the coarsest binary lattice seen since the last reset;
   rounding stays between its two neighbours of the exact phase. -/
namespace FirstLock.HeightRange
open Scalar Reach
open PoseRange (heightSlots heightWidth)

private def unit (p : Nat) : Int := ↑(2^p : Nat)

private theorem pos (p : Nat) : 0 < unit p :=
  Int.ofNat_pos.mpr (Nat.pow_pos (by decide))

private theorem divides {p q : Nat} (h : p ≤ q) : unit p ∣ unit q := by
  obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 2 h
  exact ⟨k,by unfold unit;rw [hk,Int.ofNat_mul]⟩

-- Include the subnormal binade and both zeros when decoding units.
private def exp (x : Scalar) := x.bits.val % sign / hidden
private def mant (x : Scalar) := x.bits.val % hidden + if exp x = 0 then 0 else hidden

private theorem magnitude (x : Scalar) :
    x.units.natAbs = mant x * 2^(exp x-1) ∧ mant x < 2*hidden ∧
    (exp x ≠ 0 → hidden ≤ mant x) := by
  have h := Nat.mod_lt x.bits.val (by decide : 0 < hidden)
  simp only [units,mant,exp,beq_iff_eq,Nat.shiftLeft_eq]
  by_cases z : x.bits.val % sign / hidden = 0
  · simp only [z,if_true,Nat.zero_sub,Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    split <;> simp [Int.natAbs_neg] <;> omega
  · simp only [z,if_false,Nat.add_comm hidden]
    split <;> try rw [Int.natAbs_neg]
    all_goals exact ⟨rfl,by omega,by omega⟩

theorem raw_eq {x y : Scalar} (same : x.units = y.units)
    (zero : x.units = 0 → (x.bits.val < sign ↔ y.bits.val < sign)) : x = y := by
  have signs : x.bits.val < sign ↔ y.bits.val < sign := by
    by_cases z : x.units = 0
    · exact zero z
    have sg (a : Scalar) : (a.bits.val < sign → 0 ≤ a.units) ∧ (¬a.bits.val < sign → a.units ≤ 0) := by
      unfold units;dsimp only;split
      · exact ⟨fun _ => Int.ofNat_nonneg _,by omega⟩
      · exact ⟨by omega,fun _ => Int.neg_nonpos_of_nonneg (Int.ofNat_nonneg _)⟩
    have := sg x;have := sg y;omega
  have mono {a b : Scalar} (lt : exp a < exp b) : a.units.natAbs < b.units.natAbs := by
    obtain ⟨la,ua,_⟩ := magnitude a
    obtain ⟨lb,_,hb⟩ := magnitude b
    rw [la,lb]
    have lo := hb (by omega)
    by_cases z : exp a = 0
    · have : mant a < hidden := by simp [mant,z];exact Nat.mod_lt _ (by decide)
      rw [z,Nat.zero_sub,Nat.pow_zero,Nat.mul_one]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le this lo)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    · have h := Nat.mul_lt_mul_of_pos_right ua (Nat.pow_pos (n:=exp a-1) (by decide : 0 < 2))
      rw [Nat.mul_comm 2 hidden,Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ] at h
      exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide) (by omega)))
  have ee : exp x = exp y := by
    have a := mono (a:=x) (b:=y)
    have b := mono (a:=y) (b:=x)
    rw [same] at a b;omega
  have mm := congrArg Int.natAbs same
  rw [(magnitude x).1,(magnitude y).1,ee] at mm
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) mm
  simp only [mant,ee] at eq
  have bits : x.bits = y.bits := by
    apply Fin.ext
    simp only [exp,sign,hidden,Nat.reducePow] at signs ee eq;omega
  cases x;cases y;congr

private theorem aligned {p : Nat} {x : Scalar} (h : 2^(p+52) ≤ x.units.natAbs) :
    unit p ∣ x.units := by
  obtain ⟨a,b,_⟩ := magnitude x
  have lo : p ≤ exp x-1 := by
    apply Nat.le_of_not_gt;intro bad
    have small := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (n:=exp x-1) (by decide : 0 < 2))
    rw [show 2*hidden=2^53 by decide,← Nat.pow_add,← a] at small
    exact (Nat.not_lt_of_ge h) (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
  have div : unit p ∣ (x.units.natAbs : Int) := by
    rw [a,Int.ofNat_mul];exact Int.dvd_trans (divides lo) (Int.dvd_mul_left ..)
  rcases Int.natAbs_eq x.units with k|k <;> rw [k]
  · exact div
  · exact Int.dvd_neg.mpr div

-- Centres are in millionths of a subnormal. Both enclosing inequalities
-- are preserved also at an exact endpoint.
private def Fence (n : Int) (d : Nat) (m : Int) (p : Nat) :=
  ∀ a : Int, unit p ∣ a →
    (a*1000000 ≤ m → a*d ≤ n) ∧ (m ≤ a*1000000 → n ≤ a*d)

private structure Cell (n m : Int) (p : Nat) : Prop where
  top : p ≤ 1027
  grid : unit p ∣ n
  fence : Fence n 1 m p

variable {n m : Int} {d p : Nat}

private theorem Fence.up (f : Fence n d m p) {q : Nat} (le : p ≤ q) : Fence n d m q :=
  fun a h => f a (Int.dvd_trans (divides le) h)

private theorem Cell.tight (c : Cell n m p) :
    (n-unit p)*1000000 < m ∧ m < (n+unit p)*1000000 := by
  have lo := (c.fence (n-unit p) (Int.dvd_sub c.grid (Int.dvd_refl _))).2
  have hi := (c.fence (n+unit p) (Int.dvd_add c.grid (Int.dvd_refl _))).1
  have := pos p
  simp only [Int.ofNat_one,Int.mul_one] at lo hi;omega

private theorem rounding (hd : 0 < d) (hp : p ≤ 1030) (lim : n.natAbs < 2^(p+53)*d)
    (a : Int) (multiple : unit p ∣ a) :
    (a*d ≤ n → a ≤ (round n d).units) ∧ (n ≤ a*d → (round n d).units ≤ a) := by
  obtain ⟨k,rfl⟩ := multiple
  rw [Int.mul_comm (unit p)]
  have apply := round_lattice_sharp p (by omega) n d
  let b := unit p*d
  have positive : 0 < b := Int.mul_pos (pos _) (by omega)
  have low : n/b*unit p*d ≤ n := by rw [Int.mul_assoc];exact Int.ediv_mul_le _ (by omega)
  have high : n ≤ (n/b+1)*unit p*d := by
    rw [Int.mul_assoc];exact Int.le_of_lt (Int.lt_ediv_add_one_mul_self _ positive)
  exact ⟨fun l => (apply k _ hd lim l high).1,fun h => (apply _ k hd lim low h).2⟩

-- The endpoints ±64 are exactly representable. If the result lies
-- strictly between them, so does the input, even after cancellation.
private theorem finish (hd : 0 < d) (hp : p ≤ 1027) (lim : n.natAbs < 2^1083*d)
    (small : (round n d).units.natAbs < 2^1080)
    (start : Fence n d m p) (base : 2^(p+52)*d ≤ n.natAbs ∨ (d = 1 ∧ unit p ∣ n)) :
    ∃ q, p ≤ q ∧ Cell (round n d).units m q := by
  let q := max p ((n.natAbs/d).log2-52)
  have top : q ≤ 1027 := by
    have b : n.natAbs/d < 2^1080 := by
      have r := rounding (p:=1030) hd (by decide) lim
      have dv := divides (by decide : 1030 ≤ 1080)
      have lo := (r (unit 1080) dv).1
      have hi := (r (-unit 1080) (Int.dvd_neg.mpr dv)).2
      rw [Int.neg_mul] at hi
      simp only [unit,← Int.ofNat_mul] at lo hi
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      omega
    by_cases z : n.natAbs/d = 0
    · simp only [q,z,show (0:Nat).log2 = 0 by decide];omega
    have := (Nat.log2_lt z).mpr b
    dsimp only [q];omega
  have fit : n.natAbs < 2^(q+53)*d := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by dsimp only [q];omega))
  have le : p ≤ q := Nat.le_max_left ..
  have r := rounding hd (by omega) fit
  refine ⟨q,le,top,?_,?_⟩
  · by_cases big : 2^(q+52)*d ≤ n.natAbs
    · let a := unit (q+52)
      have dv : unit q ∣ a := divides (by omega : q ≤ q+52)
      have l := (r a dv).1
      have u := (r (-a) (Int.dvd_neg.mpr dv)).2
      rw [Int.neg_mul] at u
      apply aligned
      simp only [a,unit,← Int.ofNat_mul] at l u
      omega
    · have eq : p = q := by
        apply Nat.le_antisymm le
        apply Nat.le_of_not_gt;intro lt
        have z : n.natAbs/d ≠ 0 := by
          intro zero;dsimp only [q] at lt
          rw [zero,show (0:Nat).log2 = 0 by decide] at lt;omega
        apply big;apply (Nat.le_div_iff_mul_le hd).mp
        exact (Nat.le_log2 z).mp (by dsimp only [q] at *;omega)
      rw [← eq] at big ⊢
      obtain ⟨rfl,h⟩ := base.resolve_left big
      rw [← eq] at r
      have nn := r n h
      simp only [Int.ofNat_one,Int.mul_one] at nn
      rw [Int.le_antisymm (nn.2 (Int.le_refl _)) (nn.1 (Int.le_refl _))]
      exact h
  · intro a dv
    simp only [Int.ofNat_one,Int.mul_one]
    have f := start.up le a dv
    exact ⟨fun h => (r a dv).1 (f.1 h),fun h => (r a dv).2 (f.2 h)⟩

-- A small unshifted decimal can use a much finer lattice, but the
-- first nonzero translation takes it to magnitude at least one half.
private def Allowed (s : Scalar) (n : Int) :=
  n.natAbs < 2^1080 →
  (∃ i : Int, ∃ p, Cell n ((s.units+i*scale)*1000000) p) ∨
  ∃ k : Int, ∃ p, Cell n (k*scale) p ∧
    (1021 ≤ p ∨ (n = (int k / 1000000).units ∧ n.natAbs ≤ 2^1073))

private theorem initial (s : Scalar) : Allowed s s.units := by
  intro _
  refine .inl ⟨0,0,by decide,Int.one_dvd _,?_⟩
  intro a _;simp;omega

private theorem decimal (s : Scalar) (k : Int) (lo : -201000000 < k) (hi : k < 200000000) :
    Allowed s (int k / 1000000).units := by
  let x := int k / 1000000
  intro small
  have start : ∃ p, Cell x.units (k*scale) p := by
    by_cases zero : k = 0
    · subst k
      rw [show x.units = 0 by decide]
      refine ⟨0,by decide,Int.one_dvd _,?_⟩
      intro a _;simp;omega
    let a := k*(scale:Int)*scale
    have f : Fence a (1000000*scale) (k*scale) 0 := by
      intro z _;simp only [a,scale,Nat.reducePow];omega
    have eq : x = round a (1000000*scale) := by
      change round ((int k).units*scale) (1000000:Scalar).units.natAbs = _
      rw [integral _ (by omega) (by omega),million];rfl
    obtain ⟨p,_,c⟩ := finish (by decide) (by decide)
      (by simp only [a,scale,Nat.reducePow];omega) (by rw [← eq];exact small)
      f (.inl (by simp only [a,scale,Nat.reducePow];omega))
    rw [eq];exact ⟨p,c⟩
  obtain ⟨p,c⟩ := start
  right;refine ⟨k,?_⟩
  by_cases le : 1021 ≤ p
  · exact ⟨p,c,.inl le⟩
  by_cases large : 2^1073 ≤ x.units.natAbs
  · exact ⟨1021,⟨by decide,aligned large,c.fence.up (by omega)⟩,.inl (by decide)⟩
  · exact ⟨p,c,.inr ⟨rfl,Nat.le_of_lt (Nat.lt_of_not_ge large)⟩⟩

private theorem Cell.shift (c : Cell n m p) (i : Int) :
    Cell (n+i*scale) (m+i*scale*1000000) p := by
  have d : unit p ∣ i*scale :=
    Int.dvd_trans (divides (show p ≤ 1074 from Nat.le_trans c.top (by decide))) (Int.dvd_mul_left ..)
  refine ⟨c.top,Int.dvd_add c.grid d,?_⟩
  intro a h
  have f := c.fence (a-i*scale) (Int.dvd_sub h d)
  simp only [Int.ofNat_one,Int.mul_one] at f ⊢;omega

private theorem translate {s : Scalar} {x : Scalar} (h : Allowed s x.units)
    (i : Int) (lo : -300 ≤ i) (hi : i ≤ 300) (size : x.units.natAbs < 2^1080) :
    Allowed s (x+int i).units := by
  by_cases z : i = 0
  · rw [z,zero_translation x (by simp only [scale,Nat.reducePow] at size ⊢;omega)]
    exact h
  change Allowed s (round (x.units+(int i).units) 1).units
  rw [integral _ (by omega) (by omega)]
  have lim : (x.units+i*scale).natAbs < 2^1083*1 := by
    simp only [scale,Nat.reducePow] at size ⊢;omega
  intro small
  rcases h size with ⟨j,p,c⟩ | ⟨k,p,c,fine⟩
  · have next := c.shift i
    obtain ⟨q,_,ok⟩ := finish (by decide) next.top lim small next.fence (.inr ⟨rfl,next.grid⟩)
    left;refine ⟨j+i,q,?_⟩
    rw [Int.add_mul j,← Int.add_assoc,Int.add_mul]
    exact ok
  · have next := c.shift i
    have coarse : ∃ q, 1021 ≤ q ∧ Cell (round (x.units+i*scale) 1).units (k*scale+i*scale*1000000) q := by
      by_cases le : 1021 ≤ p
      · obtain ⟨q,l,ok⟩ := finish (by decide) next.top lim small next.fence (.inr ⟨rfl,next.grid⟩)
        exact ⟨q,Nat.le_trans le l,ok⟩
      · have tiny := (fine.resolve_left le).2
        exact finish (by decide) (by decide) lim small (next.fence.up (by omega))
          (.inl (by simp only [scale,Nat.reducePow] at tiny ⊢;omega))
    obtain ⟨q,l,ok⟩ := coarse
    right;refine ⟨k+i*1000000,q,?_,.inl l⟩
    rw [Int.add_mul,Int.mul_right_comm i];exact ok

private theorem advanced (s : Scalar) (k : Int) (lo : -201000000 < k) (hi : k < 200000000) :
    let z := int k / 1000000
    Allowed s (if z.isInt then z+frac 1 1000000 else z).units := by
  let z := int k / 1000000
  change Allowed s (if z.isInt then z+frac 1 1000000 else z).units
  split
  · rename_i whole
    have bounds : -201 ≤ z.floor ∧ z.floor ≤ 201 ∧ z.units = z.floor*scale := by
      change (z.units%(scale:Int) == (0:Int)) = true at whole
      have lim : z.units.natAbs ≤ 201*scale := by
        have r := round_interval (k*(scale:Int)*scale) (1000000*scale)
          (-201*1048576) (201*1048576) (by decide)
        change (round ((int k).units*scale) (1000000:Scalar).units.natAbs).units.natAbs ≤ _
        rw [integral _ (by omega) (by omega),million,
          show (1000000*(scale:Int)).natAbs = 1000000*scale by decide]
        simp only [scale,quantum,Nat.reducePow] at r ⊢;omega
      rw [show z.floor = z.units/(scale:Int) from rfl]
      simp only [beq_iff_eq,scale,Nat.reducePow] at lim whole ⊢;omega
    have eq : z+frac 1 1000000 = (int 1 / 1000000)+int z.floor := by
      change round (z.units+_) 1 = round (_+(int z.floor).units) 1
      rw [bounds.2.2,integral _ (by omega) (by omega),Int.add_comm]
      rw [show frac 1 1000000 = (int 1 / 1000000) by decide]
    rw [eq];exact translate (decimal s 1 (by decide) (by decide)) _ (by omega) (by omega) (by decide)
  · exact decimal s k lo hi

variable {w : World} {s : Scalar} {b c : Body}

private theorem fall {d : Scalar} (band : Band b) (pos : 0 < d) (small : d ≤ 1)
    (ok : fallStep w b d = some c) : Band c ∧ Allowed s c.y.units := by
  obtain ⟨⟨lo,hi⟩,height,inside,free,_⟩ := normalized band pos small ok
  refine ⟨(restored free (Inside.cell inside).2.1).band,?_⟩
  rw [height];exact advanced s _ lo hi

private theorem slammed (band : Band b) (h : Allowed s b.y.units) (w : World) (n : Nat) :
    Allowed s (slam w n b).y.units := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    rw [slam];cases e : fallStep w b 1 with
    | none => exact h
    | some c =>
      obtain ⟨hc,ok⟩ := fall (s:=s) band (by decide) (by decide) e
      exact ih hc ok

private theorem delay (h : Allowed s b.y.units) : Allowed s b.resetDelay.y.units := by
  unfold Body.resetDelay;split <;> exact h

private theorem guard (valid : Valid w b) : b.y.units.natAbs ≤ 40*scale := by
  have row := PoseRange.clear_y (w:=w) valid.free
  have band := valid.band
  simp only [Band,Pose.row,Kind.origin,scale,Nat.reducePow] at band ⊢
  split at band <;> omega

private theorem turned (valid : Valid w b) (h : Allowed s b.y.units) (q : Pose) (n : Nat) :
    Allowed s (b.turn w q n).y.units := by
  let reset := n > 1 && b.total.val ≤ 30
  let dy := signed b.pose.y-signed q.y
  let i := if reset && b.y.isInt then dy-1 else dy
  have range : -300 ≤ i ∧ i ≤ 300 := by
    simp only [i,dy,show ∀ c : Coord, signed c = (c.val:Int)-128 from fun _ => rfl];split <;> omega
  apply delay
  change Allowed s ((if reset then int b.y.floor + frac 1 10 else b.y)+int i).units
  have size := guard valid
  split
  · have floor : -40 ≤ b.y.floor ∧ b.y.floor ≤ 40 := by
      rw [show b.y.floor = b.y.units/(scale:Int) from rfl]
      simp only [scale,Nat.reducePow] at size ⊢;omega
    have bounds := kick_inside (b.y.floor+1) (by omega) (by omega)
    rw [Int.add_sub_cancel] at bounds
    have small : (int b.y.floor + frac 1 10).units.natAbs < 2^1080 := by
      obtain ⟨a,z⟩ := bounds;simp only [scale,quantum,Nat.reducePow] at a z ⊢;omega
    apply translate _ i range.1 range.2 small
    have eq : int b.y.floor + frac 1 10 = int 100000 / 1000000 + int b.y.floor := by
      change round (_+_) 1 = round (_+_) 1
      rw [Int.add_comm,show frac 1 10 = int 100000 / 1000000 by decide]
    rw [eq]
    exact translate (decimal s _ (by decide) (by decide)) _ (by omega) (by omega) (by decide)
  · exact translate h _ range.1 range.2 (Nat.lt_of_le_of_lt size (by decide))

private theorem spawned (s : Scalar) (p : Pose) :
    let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
    Band b ∧ Allowed s b.y.units := by
  have bounds := row_range p
  obtain ⟨a,z⟩ := spawn_inside p.row (by omega) (by omega)
  have eq : int p.row-frac 4 100 = int (-40000) / 1000000 + int p.row := by
    change round (_-_) 1 = round (_+_) 1
    rw [Int.sub_eq_add_neg,Int.add_comm,show -(frac 4 100).units = (int (-40000) / 1000000).units by decide]
  refine ⟨⟨Int.le_trans (Int.le_add_of_nonneg_right (Int.ofNat_nonneg _)) a,
    Int.le_trans z (Int.sub_le_self _ (Int.ofNat_nonneg _))⟩,?_⟩
  dsimp only;rw [eq]
  exact translate (decimal s _ (by decide) (by decide)) _ (by omega) (by omega) (by decide)

variable {t : State}

private theorem pressed (valid : Valid w t.body) (h : Allowed s t.body.y.units) (k : Key) :
    Allowed s (press w t k).body.y.units := by
  have band := valid.band
  unfold press;split
  · exact h
  · cases k with
    | left | right =>
      simp only [shift];split
      · exact h
      · apply delay;split
        · apply slammed
          · simp only [Band,Body.moved,row_side];exact band
          · exact h
        · exact h
    | cw | ccw | half =>
      simp only [rotate];split
      · exact h
      · exact turned valid h _ _
    | soft => exact h
    | drop =>
      dsimp only;split
      · exact h
      · exact slammed band h w 41
    | hold =>
      simp only [swap];split
      · exact h
      · split
        · exact h
        · rename_i p _
          obtain ⟨inside,ok⟩ := spawned s p
          split
          · exact slammed inside ok w 41
          · exact ok

private theorem descended (band : Band t.body) (h : Allowed s t.body.y.units)
    (w : World) (dt : Scalar) (forced : Bool) (n : Nat) (d : Scalar) :
    Allowed s (descend w dt forced n d t).body.y.units := by
  induction n generalizing t d with
  | zero => exact h
  | succ n ih =>
    rw [descend];split
    · exact h
    · rename_i pos
      let step := if d < 1 then d else 1
      have small : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · rename_i lt;exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt lt⟩
        · decide
      dsimp only;cases e : fallStep w t.body step with
      | none =>
        dsimp only;split
        · exact slammed (b:={t.body with locking:=t.body.locking+dt}) band h w 41
        · exact h
      | some b =>
        obtain ⟨inside,ok⟩ := fall (s:=s) band small.1 small.2 e
        dsimp only;apply ih
        · split <;> exact inside
        · split <;> exact ok

private theorem step (valid : Valid w t.body) (h : Allowed s t.body.y.units)
    (a : Action) : Allowed s ((motion w).step t a).body.y.units := by
  cases a with
  | press k => exact pressed valid h k
  | release k =>
    cases k <;> try exact h
    simp only [motion,Motion.step];split <;> exact h
  | wait d =>
    simp only [motion,Motion.step,gravity];split
    · exact h
    · split <;> apply descended <;> first | exact valid.band | exact h

private theorem path (l : List Action) (h : Allowed s t.body.y.units) (valid : Valid w t.body) :
    Allowed s (Agenda.play w t l).body.y.units := by
  induction l generalizing t with
  | nil => exact h
  | cons a _ ih =>
    exact ih (t:=(motion w).step t a) (step valid h a) (Reach.step valid a).valid

-- Adjacent binary grids share one endpoint. Charge it only to the
-- coarser grid. Below the top grid the remaining endpoint is odd.
private def Slot (n m : Int) (j : Nat) :=
  (j < 1027 ∧ Cell n m j ∧ unit (j+1) ∣ n+unit j) ∨
  (Cell n m 1027 ∧ j = if n*1000000 ≤ m then 1027 else 1028)

private theorem slot {p : Nat} (c : Cell n m p) : ∃ j, p ≤ j ∧ j < 1029 ∧ Slot n m j := by
  have h := c.top
  by_cases eq : p = 1027
  · subst p
    exact ⟨_,by split <;> omega,by split <;> omega,.inr ⟨c,rfl⟩⟩
  have step : unit (p+1) = unit p*2 := by simp [unit,Nat.pow_succ]
  by_cases up : unit (p+1) ∣ n
  · have next : Cell n m (p+1) := ⟨by omega,up,c.fence.up (by omega)⟩
    obtain ⟨j,l,u,r⟩ := slot next
    exact ⟨j,by omega,u,r⟩
  · refine ⟨p,Nat.le_refl _,by omega,.inl ⟨by omega,c,?_⟩⟩
    obtain ⟨k,hk⟩ := c.grid
    have odd : k ≠ 2*(k/2) := by
      intro even
      apply up;refine ⟨k/2,?_⟩
      rw [step,Int.mul_assoc,← even,hk]
    refine ⟨k/2+1,?_⟩
    rw [hk,step,Int.mul_assoc,show 2*(k/2+1) = k+1 by omega,Int.mul_add,Int.mul_one]
termination_by 1027-p
decreasing_by simp_wf;omega

private theorem Slot.unique {x y : Int} {j : Nat} (a : Slot x m j) (b : Slot y m j) : x = y := by
  have equal (p : Nat) (div : unit p ∣ x-y) (lo : x-y < unit p) (hi : y-x < unit p) : x = y := by
    have a := Int.le_of_dvd (a:=unit p) (b:=x-y)
    have b := Int.le_of_dvd (a:=unit p) (b:=y-x)
    have h : unit p ∣ y-x := by rw [← Int.neg_sub];exact Int.dvd_neg.mpr div
    have l : 0 < x-y → unit p ≤ x-y := fun pos => a pos div
    have u : 0 < y-x → unit p ≤ y-x := fun pos => b pos h
    omega
  rcases a with ⟨l,c,d⟩|⟨c,e⟩ <;> rcases b with ⟨k,f,g⟩|⟨f,h⟩
  · have div := Int.dvd_sub d g
    rw [show x+unit j-(y+unit j)=x-y by omega] at div
    have ac := c.tight
    have bf := f.tight
    have step : unit (j+1) = unit j*2 := by simp [unit,Nat.pow_succ]
    exact equal _ div (by omega) (by omega)
  · split at h <;> omega
  · split at e <;> omega
  · have ac := c.tight
    have bf := f.tight
    apply equal _ (Int.dvd_sub c.grid f.grid) <;> split at e <;> split at h <;> omega

private theorem Cell.error (c : Cell n m p) :
    n*1000000-scale < m ∧ m < n*1000000+scale := by
  have small : unit p ≤ unit 1027 := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) c.top)
  have tight := c.tight
  have fit : unit 1027*1000000 < (scale:Int) := by decide
  omega

private def Decimal (n k : Int) (j : Nat) :=
  (j = 1020 ∧ n = (int k / 1000000).units) ∨
  (1021 ≤ j ∧ Slot n (k*scale) j)

private theorem digit {k : Int} (h : Band b) (c : Cell b.y.units (k*scale) p)
    (kind : 1021 ≤ p ∨ (b.y.units = (int k / 1000000).units ∧ b.y.units.natAbs ≤ 2^1073)) :
    let count := heightSlots b.pose.row.toNat
    ∃ j, j < count ∧ Decimal b.y.units k (1029-count+j) := by
  intro count
  have range : 2 ≤ count ∧ count ≤ 9 := by
    dsimp only [count,heightSlots];repeat' first | omega | split
  have low : count = 9 ∨
      (1022 ≤ 1029-count ∧ 2^(1029-count+52) ≤ b.y.units.natAbs) := by
    have row : (b.pose.row.toNat : Int) = b.pose.row ∨ b.pose.row.toNat = 0 := by
      cases b.pose.row
      · exact .inl rfl
      · exact .inr rfl
    have lo := h.1
    simp only [scale,Nat.reducePow] at lo
    dsimp only [count,heightSlots]
    repeat' split
    all_goals first | exact .inl rfl | (simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reducePow];omega)
  have result : ∃ j, 1029-count ≤ j ∧ j < 1029 ∧ Decimal b.y.units k j := by
    by_cases coarse : 1029-count ≤ p ∧ 1021 ≤ p
    · obtain ⟨j,l,u,t⟩ := slot c
      exact ⟨j,by omega,u,.inr ⟨by omega,t⟩⟩
    rcases low with nine | ⟨floor,large⟩
    · exact ⟨1020,by omega,by decide,.inl ⟨rfl,(kind.resolve_left (by omega)).1⟩⟩
    · have raised : Cell b.y.units (k*scale) (1029-count) :=
        ⟨by omega,aligned large,c.fence.up (by omega)⟩
      obtain ⟨j,l,u,t⟩ := slot raised
      exact ⟨j,l,u,.inr ⟨by omega,t⟩⟩
  obtain ⟨j,l,u,t⟩ := result
  exact ⟨j-(1029-count),by omega,by rw [Nat.add_sub_of_le l];exact t⟩

private def Index (root b : Body) (i : Nat) :=
  (b.y.units = 0 ∧ i = if b.y.bits.val < sign then 0 else 1) ∨
  (b.y.units ≠ 0 ∧
    ((∃ a j : Nat, a < 3 ∧ j < 1029 ∧ i = 2 + a*1029 + j ∧
      Slot b.y.units ((root.y.units+(b.pose.row-root.pose.row-1+a)*scale)*1000000) j) ∨
     (∃ a j : Nat, a < 1000001 ∧ j < heightSlots b.pose.row.toNat ∧
      i = 3089 + (a*heightSlots b.pose.row.toNat + j) ∧
      Decimal b.y.units ((b.pose.row-1)*1000000+a) (1029-heightSlots b.pose.row.toNat+j))))

-- Both the raw and masked keys retain the initial phase at full precision.
private theorem classified {root : Body} (r : Band root) (valid : Valid w b)
    (allowed : Allowed root.y b.y.units) :
    (∃ i, i < 3089 ∧ Index root b i) ∨
    (b.y.units ≠ 0 ∧ ∃ a : Nat, a < 1000001 ∧
      let k := (b.pose.row-1)*1000000+a
      ∃ p, Cell b.y.units (k*scale) p ∧
        (1021 ≤ p ∨ (b.y.units = (int k / 1000000).units ∧ b.y.units.natAbs ≤ 2^1073))) := by
  by_cases z : b.y.units = 0
  · exact .inl ⟨_,by split <;> decide,.inl ⟨z,rfl⟩⟩
  have h := valid.band
  rcases allowed (Nat.lt_of_le_of_lt (guard valid) (by decide)) with ⟨i,p,c⟩|⟨k,p,c,kind⟩
  · have err := c.error
    let a := (i-b.pose.row+root.pose.row+1).toNat
    have bounds : a < 3 ∧ b.pose.row-root.pose.row-1+a = i := by
      simp only [Band,scale,Nat.reducePow] at r h err
      have eq : (a:Int) = i-b.pose.row+root.pose.row+1 := Int.toNat_of_nonneg (by omega)
      omega
    obtain ⟨j,_,u,t⟩ := slot c
    refine .inl ⟨_,by omega,.inr ⟨z,.inl ⟨a,j,bounds.1,u,rfl,?_⟩⟩⟩
    rw [bounds.2];exact t
  · have err := c.error
    let a := (k-(b.pose.row-1)*1000000).toNat
    have bounds : a < 1000001 ∧ (b.pose.row-1)*1000000+a = k := by
      simp only [Band,scale,Nat.reducePow] at h err
      have eq : (a:Int) = k-(b.pose.row-1)*1000000 := Int.toNat_of_nonneg (by omega)
      omega
    refine .inr ⟨z,a,bounds.1,?_⟩
    dsimp only;rw [bounds.2];exact ⟨p,c,kind⟩

private theorem indexed {root : Body} (r : Band root) (valid : Valid w b)
    (allowed : Allowed root.y b.y.units) : ∃ i, Index root b i := by
  rcases classified r valid allowed with ⟨i,_,hi⟩|⟨z,a,l,p,c,kind⟩
  · exact ⟨i,hi⟩
  obtain ⟨j,u,t⟩ := digit valid.band c kind
  exact ⟨_,.inr ⟨z,.inr ⟨a,j,l,u,rfl,t⟩⟩⟩

private theorem Index.bound {root : Body} {i : Nat} (h : Index root b i) :
    i < heightWidth b.pose.row.toNat := by
  unfold heightWidth
  rcases h with ⟨_,e⟩|⟨_,⟨a,j,l,u,e,_⟩|⟨a,j,l,u,e,_⟩⟩
  · split at e <;> omega
  · omega
  · rw [e];exact Nat.add_lt_add_left (Space.pair_lt l u) _

private theorem Index.unique {root : Body} {i : Nat} (h : Index root b i)
    (g : Index root c i) (pose : b.pose = c.pose) : b.y = c.y := by
  have decimal_start {k : Nat} (eq : i = 3089+k) : 3089 ≤ i := by omega
  rcases h with ⟨z,e⟩|⟨nz,t⟩ <;> rcases g with ⟨w,d⟩|⟨_,v⟩
  · apply raw_eq (z.trans w.symm)
    intro _;split at e <;> split at d <;> omega
  · rcases v with ⟨_,_,_,_,_,_⟩|⟨_,_,_,_,eq,_⟩
    · split at e <;> omega
    · have := decimal_start eq;split at e <;> omega
  · rcases t with ⟨_,_,_,_,_,_⟩|⟨_,_,_,_,eq,_⟩
    · split at d <;> omega
    · have := decimal_start eq;split at d <;> omega
  · apply raw_eq _ (fun eq => False.elim (nz eq))
    rcases t with ⟨a,j,l,u,e,f⟩|⟨a,j,_,u,e,f⟩ <;>
      rcases v with ⟨a',j',l',u',e',f'⟩|⟨a',j',_,u',e',f'⟩
    · rw [pose,show a = a' by omega,show j = j' by omega] at f
      exact f.unique f'
    · have := decimal_start e';omega
    · have := decimal_start e;omega
    · rw [pose] at e u f
      obtain ⟨rfl,rfl⟩ := Space.pair_inj u u' (Nat.add_left_cancel (e.symm.trans e'))
      rcases f with ⟨_,v⟩|⟨_,v⟩ <;> rcases f' with ⟨_,v'⟩|⟨_,v'⟩
      · exact v.trans v'.symm
      · omega
      · omega
      · exact v.unique v'

noncomputable def code (s q : State) : Nat := by
  let _ := Classical.propDecidable (∃ i, Index s.body q.body i)
  exact if h : ∃ i, Index s.body q.body i then Classical.choose h else heightWidth q.body.pose.row.toNat

private theorem reached (w : World) (s : State) (l : List Action)
    (h : Valid w s.body) :
    Index s.body (Agenda.play w s l).body (code s (Agenda.play w s l)) := by
  have e := indexed h.band (trace h l).valid (path (t:=s) l (initial s.body.y) h)
  rw [code,dif_pos e]
  exact Classical.choose_spec e

theorem bound (w : World) (s : State) (l : List Action) (h : Valid w s.body) :
    code s (Agenda.play w s l) < heightWidth (Agenda.play w s l).body.pose.row.toNat :=
  (reached w s l h).bound

theorem injective (w : World) (s : State) (l k : List Action) (h : Valid w s.body)
    (pose : (Agenda.play w s l).body.pose = (Agenda.play w s k).body.pose)
    (eq : code s (Agenda.play w s l) = code s (Agenda.play w s k)) :
    (Agenda.play w s l).body.y = (Agenda.play w s k).body.y := by
  have a := reached w s l h
  rw [eq] at a
  exact a.unique (reached w s k h) pose

-- Non-integral decimal centres (including any integer translation) are
-- at least a microcell from both edges. Even the coarsest grid error
-- leaves Interior's binary margin. An integral centre is exactly on-grid.
private theorem edge_decimal {k : Int} {p : Nat} (band : Band b) (edge : ¬Interior b)
    (c : Cell b.y.units (k*scale) p) :
    b.y.units = (b.pose.row-1)*scale ∨ b.y.units = b.pose.row*scale := by
  have centre : k = (b.pose.row-1)*1000000 ∨ k = b.pose.row*1000000 := by
    have small : unit p ≤ unit 1027 := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) c.top)
    have close := c.tight
    have outside : ¬((b.pose.row-1)*scale + quantum ≤ b.y.units ∧
        b.y.units ≤ b.pose.row*scale - quantum) := fun h => edge ⟨h.1,h.2⟩
    simp only [Band,unit,scale,quantum,Nat.reducePow] at band small close outside;omega
  have exactCentre (i : Int) (eq : k = i*1000000) : b.y.units = i*scale := by
    have grid : unit p ∣ i*scale :=
      Int.dvd_trans (divides (show p ≤ 1074 from Nat.le_trans c.top (by decide))) (Int.dvd_mul_left ..)
    have hit := c.fence _ grid
    rw [eq,Int.mul_right_comm i] at hit
    simp only [Int.ofNat_one,Int.mul_one] at hit
    exact Int.le_antisymm (hit.2 (Int.le_refl _)) (hit.1 (Int.le_refl _))
  exact centre.imp (exactCentre _) (exactCentre _)

private def Boundary (root b : Body) (i : Nat) :=
  (i < 3089 ∧ Index root b i) ∨ (b.y.units ≠ 0 ∧
    ((i = 3089 ∧ b.y.units = (b.pose.row-1)*scale) ∨ (i = 3090 ∧ b.y.units = b.pose.row*scale)))

private theorem edge_index {root : Body} (r : Band root) (valid : Valid w b)
    (allowed : Allowed root.y b.y.units) (edge : ¬Interior b) : ∃ i, Boundary root b i := by
  by_cases z : b.y.units = 0
  · exact ⟨_,.inl ⟨by split <;> decide,.inl ⟨z,rfl⟩⟩⟩
  rcases allowed (Nat.lt_of_le_of_lt (guard valid) (by decide)) with ⟨i,p,c⟩|⟨_,_,c,_⟩
  · have band := valid.band
    have err := c.error
    let a := (i-b.pose.row+root.pose.row+1).toNat
    have bounds : a < 3 ∧ b.pose.row-root.pose.row-1+a = i := by
      simp only [Band,scale,Nat.reducePow] at r band err
      have eq : (a:Int) = i-b.pose.row+root.pose.row+1 := Int.toNat_of_nonneg (by omega)
      omega
    obtain ⟨j,_,u,t⟩ := slot c
    refine ⟨_,.inl ⟨by omega,.inr ⟨z,.inl ⟨a,j,bounds.1,u,rfl,?_⟩⟩⟩⟩
    rw [bounds.2];exact t
  · rcases edge_decimal valid.band edge c with low|high
    · exact ⟨3089,.inr ⟨z,.inl ⟨rfl,low⟩⟩⟩
    · exact ⟨3090,.inr ⟨z,.inr ⟨rfl,high⟩⟩⟩

noncomputable def boundaryCode (s q : State) : Nat := by
  let _ := Classical.propDecidable (∃ i, Boundary s.body q.body i)
  exact if h : ∃ i, Boundary s.body q.body i then Classical.choose h else 3091

private theorem edge_reached (w : World) (s : State) (l : List Action) (h : Valid w s.body)
    (edge : ¬Interior (Agenda.play w s l).body) :
    Boundary s.body (Agenda.play w s l).body (boundaryCode s (Agenda.play w s l)) := by
  have e := edge_index h.band (trace h l).valid (path (t:=s) l (initial s.body.y) h) edge
  rw [boundaryCode,dif_pos e];exact Classical.choose_spec e

theorem boundary_lt (w : World) (s : State) (l : List Action) (h : Valid w s.body)
    (edge : ¬Interior (Agenda.play w s l).body) : boundaryCode s (Agenda.play w s l) < 3091 := by
  rcases edge_reached w s l h edge with ⟨_,_⟩|⟨_,⟨_,_⟩|⟨_,_⟩⟩ <;> omega

theorem boundary_inj (w : World) (s : State) (l k : List Action) (h : Valid w s.body)
    (left : ¬Interior (Agenda.play w s l).body) (right : ¬Interior (Agenda.play w s k).body)
    (pose : (Agenda.play w s l).body.pose = (Agenda.play w s k).body.pose)
    (eq : boundaryCode s (Agenda.play w s l) = boundaryCode s (Agenda.play w s k)) :
    (Agenda.play w s l).body.y = (Agenda.play w s k).body.y := by
  have a := edge_reached w s l h left
  rw [eq] at a
  rcases a with ⟨_,u⟩|⟨z,u⟩ <;> rcases edge_reached w s k h right with ⟨_,v⟩|⟨_,v⟩
  · exact u.unique v pose
  · rcases v with ⟨_,_⟩|⟨_,_⟩ <;> omega
  · rcases u with ⟨_,_⟩|⟨_,_⟩ <;> omega
  · apply raw_eq _ (fun e => False.elim (z e))
    rw [pose] at u
    rcases u with ⟨_,u⟩|⟨_,u⟩ <;> rcases v with ⟨_,v⟩|⟨_,v⟩ <;> first | exact u.trans v.symm | omega

end FirstLock.HeightRange

namespace FirstLock.MaskedHeight
open Scalar Reach HeightRange

-- In binade e, clearing 24 bits divides the magnitude by 2^(e-1+24).
-- A common finer quotient also fixes the binade, including at its lower edge.
private theorem bucket_of_grid {x y : Scalar} {q : Nat} (normal : 24 < q)
    (sg : x.bits.val < sign ↔ y.bits.val < sign)
    (ax : 2^(q+28) ≤ x.units.natAbs) (ay : 2^(q+28) ≤ y.units.natAbs)
    (eq : x.units.natAbs / 2^q = y.units.natAbs / 2^q) :
    Phase.masked x = Phase.masked y := by
  have hi (z : Scalar) : z.units.natAbs < 2^(exp z-1+53) := by
    obtain ⟨a,b,_⟩ := magnitude z
    rw [a,Nat.pow_add,Nat.mul_comm (2^_)]
    exact Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide))
  have low {z : Scalar} (h : 2^(q+28) ≤ z.units.natAbs) : q ≤ exp z-1+24 := by
    apply Nat.le_of_not_gt;intro bad
    exact Nat.not_le_of_lt (hi z) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h)
  have qx := low ax
  have qy := low ay
  have shrink {p : Nat} (le : q ≤ p) :
      x.units.natAbs / 2^p = y.units.natAbs / 2^p := by
    rw [← Nat.add_sub_of_le le,Nat.pow_add,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,eq]
  have bin (z : Scalar) (qz : q ≤ exp z-1+24) :
      z.units.natAbs / 2^(exp z-1+52) ≠ 0 := by
    obtain ⟨a,_,b⟩ := magnitude z
    apply Nat.ne_of_gt
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [Nat.one_mul]
    rw [a,Nat.pow_add,Nat.mul_comm (2^_)]
    exact Nat.mul_le_mul_right _ (b (by omega))
  have ee : exp x = exp y := by
    by_cases lt : exp x < exp y
    · have small := Nat.lt_of_lt_of_le (hi x)
        (Nat.pow_le_pow_right (by decide) (by omega : exp x-1+53 ≤ exp y-1+52))
      exact False.elim (bin y qy ((shrink (by omega)).symm.trans (Nat.div_eq_of_lt small)))
    by_cases gt : exp y < exp x
    · have small := Nat.lt_of_lt_of_le (hi y)
        (Nat.pow_le_pow_right (by decide) (by omega : exp y-1+53 ≤ exp x-1+52))
      exact False.elim (bin x qx ((shrink (by omega)).trans (Nat.div_eq_of_lt small)))
    omega
  have mm := shrink qx
  rw [(magnitude x).1,(magnitude y).1,ee,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)),
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))] at mm
  simp only [mant,show exp x ≠ 0 by omega,show exp y ≠ 0 by omega,if_false] at mm
  apply Phase.mask_eq.mpr
  simp only [Phase.bucket,Nat.shiftRight_eq_div_pow,exp,sign,hidden,Nat.reducePow] at sg ee mm ⊢
  omega

-- Fence keeps a decimal at or above the lower grid point even when the
-- centre is exactly that point. Work in magnitudes on either side of zero.
private theorem floor_ge {x : Scalar} {k : Int} {p q z : Nat} (c : HeightRange.Cell x.units (k*scale) p)
    (le : 1027 ≤ q) (h : z*2^q*1000000 ≤ k.natAbs*scale) :
    z ≤ x.units.natAbs / 2^q := by
  have d : unit p ∣ (↑(z*2^q : Nat) : Int) := by
    rw [Int.ofNat_mul]
    exact Int.dvd_trans (divides (Nat.le_trans c.top le)) (Int.dvd_mul_left ..)
  have lo := (c.fence _ d).1
  have hi := (c.fence _ (Int.dvd_neg.mpr d)).2
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  simp only [Int.ofNat_one,Int.mul_one,scale,Nat.reducePow] at lo hi h
  omega

-- The grid has spacing 2^-33 for |y| ≥ 1/32, 2^-42 for |y| ≥ 2^-14.
-- In grid units the centre has denominator 5^6. The coarsest translation
-- errs by < 2^-47, too little to cross even one 1/15625 step on the first
-- grid. On the second only the last 488 residues can cross the upper edge.
private def Bucket (x : Scalar) (m extra : Nat) :=
  let q := if 31250 ≤ m then 1041 else 1032
  2^(q+28) ≤ x.units.natAbs ∧
  x.units.natAbs / 2^q = m * 2^(1068-q) / 15625 + extra

private def residue (m : Nat) := m * 2^36 % 15625

private theorem regular {x : Scalar} {k : Int} {p : Nat} (c : HeightRange.Cell x.units (k*scale) p)
    (large : 62 ≤ k.natAbs) :
    Bucket x k.natAbs 0 ∨
    (k.natAbs < 31250 ∧ 15137 ≤ residue k.natAbs ∧ Bucket x k.natAbs 1) := by
  have close : x.units.natAbs*1000000 < k.natAbs*scale + 2^1027*1000000 := by
    have small : unit p ≤ unit 1027 := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) c.top)
    have tight := c.tight
    simp only [unit,scale,Nat.reducePow] at small tight ⊢;omega
  by_cases big : 31250 ≤ k.natAbs
  · have ge := floor_ge (z:=k.natAbs * 2^27 / 15625) c (by decide : 1027 ≤ 1041)
      (by simp only [scale,Nat.reducePow];omega)
    left
    simp only [Bucket,big,if_true,scale,Nat.reduceSub,Nat.reduceAdd,Nat.reducePow] at ge close ⊢
    omega
  · have ge := floor_ge (z:=k.natAbs * 2^36 / 15625) c (by decide : 1027 ≤ 1032)
      (by simp only [scale,Nat.reducePow];omega)
    simp only [Bucket,residue,big,if_false,scale,Nat.reduceSub,Nat.reduceAdd,Nat.reducePow] at ge close ⊢
    omega

private theorem Bucket.unique {x y : Scalar} {m e : Nat} (a : Bucket x m e) (b : Bucket y m e)
    (sg : x.bits.val < sign ↔ y.bits.val < sign) : Phase.masked x = Phase.masked y :=
  bucket_of_grid (q:=if 31250 ≤ m then 1041 else 1032) (by split <;> decide)
    sg a.1 b.1 (a.2.trans b.2.symm)

-- Multiplication by 2^36 permutes the residues, with inverse 9366.
private theorem recover (m : Nat) : residue m * 9366 % 15625 = m % 15625 := by
  rw [residue,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,Nat.mul_assoc,Nat.mul_mod m,
    show 2^36*9366%15625 = 1 by decide,Nat.mul_one,Nat.mod_mod]

-- There are two periods below 1/32. Below 62 millionths keep all nine
-- raw slots, including the fine grid of an untranslated decimal.
private def Tail (x : Scalar) (r : Int) (i : Nat) :=
  (∃ m, m < 31250 ∧ 15137 ≤ residue m ∧
    i = 1003090 + (m/15625*488 + (residue m-15137)) ∧ Bucket x m 1) ∨
  (∃ m j : Nat, m < 62 ∧ j < 9 ∧ i = 1004066 + (m*9+j) ∧
    Decimal x.units (if 0 < r then (m:Int) else -(m:Int)) (1020+j))

private theorem residue_lt (m : Nat) : residue m < 15625 := Nat.mod_lt _ (by decide)

private theorem Tail.bounds {x : Scalar} {r : Int} {i : Nat} (h : Tail x r i) :
    1003090 ≤ i ∧ i < 1004624 := by
  rcases h with ⟨m,_,_,_,_⟩|⟨_,_,_,_,_,_⟩
  · have := residue_lt m;omega
  · omega

private theorem Tail.unique {x y : Scalar} {r : Int} {i : Nat}
    (a : Tail x r i) (b : Tail y r i) (sg : x.bits.val < sign ↔ y.bits.val < sign) :
    Phase.masked x = Phase.masked y := by
  rcases a with ⟨m,_,_,_,a⟩|⟨m,j,_,_,_,a⟩ <;> rcases b with ⟨n,_,_,_,b⟩|⟨n,k,_,_,_,b⟩
  · have := residue_lt m
    have := residue_lt n
    have eq : residue m = residue n := by omega
    have h := recover m
    rw [eq,recover] at h
    rw [show m = n by omega] at a
    exact a.unique b sg
  · have := residue_lt m;omega
  · have := residue_lt n;omega
  · rw [show m = n by omega,show j = k by omega] at a
    have units : x.units = y.units := by
      rcases a with ⟨_,v⟩|⟨_,v⟩ <;> rcases b with ⟨_,w⟩|⟨_,w⟩
      · exact v.trans w.symm
      · omega
      · omega
      · exact v.unique w
    rw [raw_eq units (fun _ => sg)]

def width (r : Nat) := if 2 ≤ r then 1003090 else 1004624

theorem width_anti {i j : Nat} (le : i ≤ j) : width j ≤ width i := by
  unfold width;split <;> split <;> omega

private def Key (root b : Body) (i : Nat) :=
  (i < 3089 ∧ HeightRange.Index root b i) ∨
  ((b.y.bits.val < sign ↔ 0 < b.pose.row) ∧
    ((∃ a : Nat, a < 1000001 ∧ i = 3089+a ∧
        Bucket b.y ((b.pose.row-1)*1000000+a).natAbs 0) ∨
      (b.pose.row.toNat < 2 ∧ Tail b.y b.pose.row i)))

variable {w : World} {root b c : Body} {i : Nat}

private theorem keys (r : Band root) (valid : Valid w b) (allowed : HeightRange.Allowed root.y b.y.units) :
    ∃ i, Key root b i := by
  rcases classified r valid allowed with ⟨i,l,h⟩|⟨z,a,l,p,h,kind⟩
  · exact ⟨i,.inl ⟨l,h⟩⟩
  have sg : b.y.bits.val < sign ↔ 0 < b.pose.row := by
    have pos : b.y.bits.val < sign ↔ 0 < b.y.units := by
      have cast (n : Nat) : Int.ofNat n = (n:Int) := rfl
      by_cases s : b.y.bits.val < sign <;>
        simp only [units,cast,s,if_true,if_false,true_iff,false_iff] at z ⊢ <;> omega
    have band := valid.band
    simp only [Band,scale,Nat.reducePow] at band;omega
  let k := (b.pose.row-1)*1000000+a
  have low : k.natAbs < 31250 → b.pose.row.toNat < 2 := by
    have := Int.toNat_of_nonneg (PoseRange.clear_row valid.free).1
    dsimp only [k];omega
  by_cases large : 62 ≤ k.natAbs
  · rcases regular h large with g|⟨small,rem,g⟩
    · exact ⟨_,.inr ⟨sg,.inl ⟨a,l,rfl,g⟩⟩⟩
    · exact ⟨_,.inr ⟨sg,.inr ⟨low small,.inl ⟨_,small,rem,rfl,g⟩⟩⟩⟩
  have small := low (by omega)
  obtain ⟨j,u,t⟩ := digit valid.band h kind
  have nine : PoseRange.heightSlots b.pose.row.toNat = 9 := by
    unfold PoseRange.heightSlots;repeat' first | rfl | split | omega
  simp only [nine,Nat.reduceSub] at u t
  refine ⟨_,.inr ⟨sg,.inr ⟨small,.inr ⟨k.natAbs,j,by omega,u,rfl,?_⟩⟩⟩⟩
  have eq : (if 0 < b.pose.row then (k.natAbs:Int) else -(k.natAbs:Int)) = k := by
    dsimp only [k];split <;> omega
  rw [eq];exact t

private theorem Key.bound (h : Key root b i) : i < width b.pose.row.toNat := by
  unfold width
  rcases h with ⟨_,_⟩|⟨_,⟨_,_,_,_⟩|⟨_,t⟩⟩
  · split <;> omega
  · split <;> omega
  · have := t.bounds;split <;> omega

private theorem Key.unique (h : Key root b i) (g : Key root c i) (pose : b.pose = c.pose) :
    Phase.masked b.y = Phase.masked c.y := by
  rcases h with ⟨_,h⟩|⟨sx,h⟩ <;> rcases g with ⟨_,g⟩|⟨sy,g⟩
  · rw [h.unique g pose]
  · rcases g with ⟨_,_,_,_⟩|⟨_,t⟩
    · omega
    · have := t.bounds;omega
  · rcases h with ⟨_,_,_,_⟩|⟨_,t⟩
    · omega
    · have := t.bounds;omega
  · rw [pose] at sx h
    have sg := sx.trans sy.symm
    rcases h with ⟨a,_,_,x⟩|⟨_,x⟩ <;> rcases g with ⟨d,_,_,y⟩|⟨_,y⟩
    · rw [show a = d by omega] at x
      exact x.unique y sg
    · have := y.bounds;omega
    · have := x.bounds;omega
    · exact x.unique y sg

noncomputable def code (s q : State) : Nat := by
  let _ := Classical.propDecidable (∃ i, Key s.body q.body i)
  exact if h : ∃ i, Key s.body q.body i then Classical.choose h else width q.body.pose.row.toNat

private theorem reached (w : World) (s : State) (l : List Action) (h : Valid w s.body) :
    Key s.body (Agenda.play w s l).body (code s (Agenda.play w s l)) := by
  have e := keys h.band (trace h l).valid (path (t:=s) l (initial s.body.y) h)
  rw [code,dif_pos e]
  exact Classical.choose_spec e

theorem bound (w : World) (s : State) (l : List Action) (h : Valid w s.body) :
    code s (Agenda.play w s l) < width (Agenda.play w s l).body.pose.row.toNat :=
  (reached w s l h).bound

theorem injective (w : World) (s : State) (l k : List Action) (h : Valid w s.body)
    (pose : (Agenda.play w s l).body.pose = (Agenda.play w s k).body.pose)
    (eq : code s (Agenda.play w s l) = code s (Agenda.play w s k)) :
    Phase.masked (Agenda.play w s l).body.y = Phase.masked (Agenda.play w s k).body.y := by
  have a := reached w s l h
  rw [eq] at a
  exact a.unique (reached w s k h) pose

end FirstLock.MaskedHeight
