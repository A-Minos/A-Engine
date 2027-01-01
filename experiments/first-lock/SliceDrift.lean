import Admission

/- Slice::drift. Use the inequalities of an ordinary reverse level, not a
   second solver. They bound both lanes, including contributions which lost
   a minimum. The reverse implication (lifting a competitor) is important:
   a self-loop can have many fixed points, not all of them attainable. -/
namespace FirstLock.Suffix.SliceDrift
open TurnQueue

abbrev Table := Target → Need
abbrev Frame := Fin 10 → Table

def map (f : Nat → Nat) (x : Need) : Need := ⟨f x.fresh,f x.immune⟩

def shifted (x : Need) (byAmount : Nat) :=
  if x = any ∨ x = never then x else map (· - byAmount) x

def down (δ n : Nat) := if n = impossible then impossible else n-δ

-- Raise small positive competitors. A fall from ANY over at least one
-- row costs at least unit-travel; never increase a bound in that range.
def lift (δ travel n : Nat) :=
  if n = 0 then 0 else max n (min (unit-travel) (n+δ))

private theorem lift_bounds (δ t n : Nat) : n ≤ lift δ t n ∧ lift δ t n ≤ n+δ := by
  unfold lift;split <;> omega

private theorem order {f : Nat → Nat} (mono : ∀ x y, x ≤ y → f x ≤ f y)
    {x y : Need} (h : x.le y) : (map f x).le (map f y) :=
  ⟨mono _ _ h.1,mono _ _ h.2⟩

private theorem raised {δ t : Nat} {x y : Need} (h : x.le y) :
    (map (lift δ t) x).le (map (lift δ t) y) := by
  apply order _ h;intro a b le;unfold lift;split <;> split <;> omega

private theorem lowered {δ : Nat} {x y : Need} (h : x.le y) (fits : Fits y) :
    (map (down δ) x).le (map (down δ) y) := by
  have mono (a b : Nat) (le : a ≤ b) (ok : b ≤ impossible) : down δ a ≤ down δ b := by
    unfold down;split <;> split <;> omega
  exact ⟨mono _ _ h.1 fits.1,mono _ _ h.2 fits.2⟩

private theorem trans {x y z : Need} (a : x.le y) (b : y.le z) : x.le z :=
  ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2 b.2⟩

private theorem refl (x : Need) : x.le x := ⟨Nat.le_refl _,Nat.le_refl _⟩

private theorem fits_lift (δ t : Nat) : map (lift δ t) never = never := by
  have eq : lift δ t impossible = impossible := by
    simp [lift,impossible,unit];omega
  simp only [never,map,eq]

private theorem fits_down (δ : Nat) : map (down δ) never = never := by simp [never,map,down]

-- Rust's two strict comparisons, with the unused part of Level.limit.
-- The ordering follows from relax: fresh takes both alternative lanes.
def Band (δ travel slack : Nat) (m : Need) :=
  m = any ∨ m = never ∨
    (m.fresh ≤ m.immune ∧ max travel 100002 + slack < m.fresh ∧
      m.immune < min (unit-travel) 960002 - 10*δ)

variable {δ t slack : Nat} {x y : Need}

private theorem Band.fits (h : Band δ t slack x) : Fits x := by
  rcases h with rfl|rfl|h
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact refl _
  · simp only [Fits,Need.le,never,impossible,unit] at *;omega

private theorem recover (h : Band δ t slack x) (le : (map (lift δ t) y).le x) :
    y.le (map (down δ) x) := by
  have lane (a b : Nat) (l : lift δ t b ≤ a)
      (range : a = 0 ∨ a = impossible ∨ a < unit-t) : b ≤ down δ a := by
    unfold lift at l;unfold down;split at l <;> split <;> omega
  constructor
  · apply lane _ _ le.1
    rcases h with rfl|rfl|h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · omega
  · apply lane _ _ le.2
    rcases h with rfl|rfl|h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · omega

private theorem Band.offset (h : Band δ t slack x) : shifted x δ = map (down δ) x := by
  rcases h with rfl|rfl|h
  · simp [shifted,map,down,any,impossible]
  · rw [fits_down];simp [shifted]
  · have a : x ≠ any := by intro e;rw [e] at h;simp only [any] at h;omega
    have b : x ≠ never := by intro e;rw [e] at h;simp only [never,impossible] at h;omega
    simp only [shifted,a,b,or_self,if_false,map,down,impossible]
    split <;> split <;> first | rfl | omega

private theorem tap_lift (x : Need) (fit : Fits x) (must : Bool) (edge : Edge) (δ t : Nat) :
    (map (lift δ t) (x.before must edge)).le ((map (lift δ t) x).before must edge) := by
  have le := (lift_bounds δ t x.fresh).1
  have zero : lift δ t 0 = 0 := by simp [lift]
  have top : lift δ t impossible = impossible := congrArg Need.fresh (fits_lift δ t)
  have upper := raised (δ:=δ) (t:=t) fit
  rw [fits_lift] at upper
  simp only [map,Need.le,never] at upper
  cases edge <;> cases must <;>
    simp only [Need.before,map,Need.le,never,any,if_true,Bool.false_eq_true,if_false] <;>
    first | omega | (split <;> split <;> simp only [zero,top] <;> omega)

private theorem tap_down (h : Band δ t slack x) (step : δ ≤ slack) (must : Bool) (edge : Edge) :
    Fits (x.before must edge) ∧
    map (down δ) (x.before must edge) = (map (down δ) x).before must edge := by
  have fit := h.fits
  have high : Fits never := refl _
  have low : Fits any := ⟨Nat.zero_le _,Nat.zero_le _⟩
  have zero : map (down δ) any = any := by simp [map,down,any,impossible]
  rcases h with rfl|rfl|h
  · rw [zero];cases edge <;> simp [Need.before,any,Fits,Need.le,never,map,down,impossible]
  · rw [fits_down];cases edge <;> cases must <;>
      simp [Need.before,never,Fits,Need.le,map,down,impossible]
  · have lo : 100002 < (map (down δ) x).fresh := by
      simp only [map,down,impossible];split <;> omega
    have hi : (map (down δ) x).fresh ≤ 960002 := by
      simp only [map,down,impossible];split <;> omega
    cases edge <;> cases must <;>
      simp only [Need.before,if_neg (Nat.not_le.mpr lo),if_pos hi,
        if_neg (show ¬x.fresh ≤ 100002 by omega),if_pos (show x.fresh ≤ 960002 by omega),
        Bool.false_eq_true,if_false,if_true,zero,fits_down,fit,high,low,and_self]

-- A pair of old/new upper bounds, one lane at a time.
private def Pair (δ t a b : Nat) := a ≤ impossible ∧ down δ a ≤ b ∧ lift δ t b ≤ a
private def Paired (δ t : Nat) (x y : Need) :=
  Pair δ t x.fresh y.fresh ∧ Pair δ t x.immune y.immune

private theorem copy (a : Nat) (fit : a ≤ impossible) : Pair δ t a (down δ a) := by
  refine ⟨fit,Nat.le_refl _,?_⟩
  unfold down;split
  · rename_i e;rw [e];exact Nat.le_of_eq (congrArg Need.fresh (fits_lift δ t))
  · unfold lift;split <;> omega

private theorem fixed (a : Nat) (fit : a ≤ impossible) (large : unit-t ≤ a) :
    Pair δ t a a := by
  unfold Pair down lift;split <;> split <;> omega

-- One more beat shifts the old input by δ. A moving exit still lies
-- above the entire frame's travel after this shift.
private def Input (δ t a : Nat) :=
  a = 0 ∨ a = impossible ∨ (t+δ < a ∧ a < unit)

private theorem flight_lane (a rows speed : Nat) (contact : Bool) (ok : Input δ t a)
    (bound : speed ≤ t) (word : t ≤ 40000000) :
    Pair δ t (ascent a rows speed contact) (ascent (down δ a) rows speed contact) := by
  let s := if contact then min speed (rows*unit+2) else speed
  have le : s ≤ t := by dsimp only [s];split <;> omega
  let cost (x : Nat) := min impossible (x+rows*unit) - s
  change Pair δ t (if cost a > unit then impossible else cost a)
    (if cost (down δ a) > unit then impossible else cost (down δ a))
  rcases ok with rfl|rfl|⟨lo,hi⟩
  · have eq : down δ 0 = 0 := by simp [down,impossible]
    rw [eq];split
    · exact fixed _ (Nat.le_refl _) (by unfold unit impossible;omega)
    · by_cases z : rows = 0
      · simp only [cost,z,Nat.zero_mul,Nat.zero_add,Nat.min_zero,Nat.zero_sub]
        simpa only [eq] using copy (δ:=δ) (t:=t) 0 (Nat.zero_le _)
      · apply fixed <;> simp only [cost,unit,impossible] at * <;> omega
  · have eq : down δ impossible = impossible := by simp [down]
    rw [eq,if_pos (show cost impossible > unit by simp only [cost,unit,impossible];omega)]
    exact fixed _ (Nat.le_refl _) (by unfold unit impossible;omega)
  · have moved : down δ a = a-δ := by
      rw [down,if_neg];simp only [unit,impossible] at *;omega
    rw [moved]
    by_cases z : rows = 0
    · have eq (x : Nat) (h : x < unit) : cost x = x-s := by
        simp only [cost,z,Nat.zero_mul,Nat.add_zero,unit,impossible] at *;omega
      rw [eq a hi,eq (a-δ) (by omega),if_neg (by omega),if_neg (by omega)]
      have shift : down δ (a-s) = a-δ-s := by
        unfold down;simp only [impossible,unit] at *;split <;> omega
      rw [← shift];exact copy _ (by simp only [unit,impossible] at *;omega)
    · have miss (x : Nat) (h : t < x) : cost x > unit := by
        simp only [cost,unit,impossible];omega
      rw [if_pos (miss a (by omega)),if_pos (miss _ (by omega))]
      exact fixed _ (Nat.le_refl _) (by unfold unit impossible;omega)

-- A stencil names enabled departures, not their costs. After the last
-- cap and floor indices, span, farthest, instant, forced kick and natural
-- hit are time independent. Include all dt (even for an infinite plunge);
-- early breaks after ANY leave the minimum unchanged. `copy 0 v` is carry.
inductive Wait where
  | hit
  | copy (dest : Target)
  | fall (dest : Target) (rows : Nat) (contact keep : Bool) (limit : Nat)

structure Stencil where
  wait : Target → Fin 10 → Wait → Prop
  carry : ∀ v, wait v 0 (.copy v)
  tap : Target → Target → Edge → Bool → Prop

def Wait.value (d : Slice) (f : Frame) (v : Target) (cap : Nat) (i : Fin 10) (w : Wait) :=
  if f i v = any then any else
  match w with
  | .hit => any
  | .copy dest => f i dest
  | .fall dest n contact keep limit =>
    let boost := (if keep then min cap limit else cap)-30
    let beat := (i.val+1)*50000
    travel (f i dest) (d.segments (i.val+1)) n 0
      (min d.excess boost*beat) (boost*beat) contact

def lastCap (d : Slice) := d.turns (d.capCount-1)
def delta (d : Slice) := (d.segments 1).soft
def span (d : Slice) := (d.segments 10).soft

structure Rates (d : Slice) : Prop where
  bounds : ∀ i : Fin 10, (d.segments (i.val+1)).natural ≤ (d.segments (i.val+1)).soft ∧
    (d.segments (i.val+1)).soft ≤ span d
  word : span d ≤ 40000000

variable {d : Slice} {p : Stencil} {f g : Frame} {z : Table} {b : Level}

-- These are precisely the upper-bound constraints of relax: since the
-- stored fresh lane is ≤ immune, fresh ≤ alt.immune is automatic.
structure Closed (d : Slice) (p : Stencil) (f : Frame) (z : Table) : Prop where
  fit : ∀ v, Fits (z v)
  lanes : ∀ v, (z v).fresh ≤ (z v).immune
  -- materialize copies even cap-less vertices; only active vertices
  -- contribute to the departure flag.
  carry : ∀ v, (z v).le (f 0 v)
  wait : ∀ v c, lastCap d v = some c → ∀ i w, p.wait v i w → (z v).le (w.value d f v c i)
  tap : ∀ v q e must, p.tap v q e must → (z v).le ((z q).before must e)

-- `hold_only` observes departures BEFORE the tap queue, not all non-NEVER
-- vertices of the completed closure.
def Held (d : Slice) (p : Stencil) (f : Frame) :=
  d.boundary = false ∧ ∀ v c, lastCap d v = some c → ∀ i w, p.wait v i w →
    w.value d f v c i ≠ never → v.held

structure Ordinary (d : Slice) (p : Stencil) (f : Frame) (b : Level) : Prop where
  closed : Closed d p f b.cost
  greatest : ∀ z, Closed d p f z → ∀ v, (z v).le (b.cost v)
  held : b.holdOnly = true ↔ Held d p f

-- A finite derivation certifies the greatest-solution part of Ordinary.
-- Each reading of a queue entry has such a derivation, even when it is
-- re-enqueued through a cycle. No queue discipline or path oracle needed.
inductive Derived (d : Slice) (p : Stencil) (f : Frame) : Target → Need → Prop where
  | carry (v) : Derived d p f v (f 0 v)
  | wait (v c i w) : lastCap d v = some c → p.wait v i w →
      Derived d p f v (w.value d f v c i)
  | tap (v q e must m) : p.tap v q e must → Derived d p f q m →
      Derived d p f v (m.before must e)
  | relax (v a b) : Derived d p f v a → Derived d p f v b →
      Derived d p f v ⟨min (min a.fresh b.fresh) b.immune,min a.immune b.immune⟩

theorem ordinary (closed : Closed d p f b.cost) (held : b.holdOnly = true ↔ Held d p f)
    (trace : ∀ v, Derived d p f v (b.cost v)) : Ordinary d p f b := by
  refine ⟨closed,?_,held⟩
  intro z hz v
  suffices ∀ u m, Derived d p f u m → (z u).le m from this v _ (trace v)
  intro u m h
  induction h with
  | carry v => exact hz.carry v
  | wait v c i w cap mem => exact hz.wait _ _ cap _ _ mem
  | tap v q e must m mem _ ih =>
    apply trans (hz.tap _ _ _ _ mem)
    have fit := hz.fit q
    simp only [Fits,Need.le,never] at fit
    unfold Need.le at ih
    cases e <;> cases must <;>
      simp only [Need.before,Need.le,never,any,if_true,Bool.false_eq_true,if_false] <;>
      first | omega | (split <;> split <;> (try dsimp only) <;> omega)
  | relax v a b _ _ ha hb =>
    have le := hz.lanes v
    simp only [Need.le] at ha hb ⊢;omega

private theorem Input.fits {a : Nat} (h : Input δ t a) : a ≤ impossible := by
  simp only [Input,unit,impossible] at *;omega

private theorem paired_copy (fit : Fits x) : Paired δ t x (map (down δ) x) :=
  ⟨copy _ fit.1,copy _ fit.2⟩

private theorem paired_any : Paired δ t any any := by
  have h : Fits any := ⟨Nat.zero_le _,Nat.zero_le _⟩
  simpa [map,down,any,impossible] using paired_copy (δ:=δ) (t:=t) h

private theorem paired_travel (rate : Rates d) (i : Fin 10) (n : Nat) (contact : Bool)
    (a : Input (delta d) (span d) x.fresh) (b : Input (delta d) (span d) x.immune) :
    Paired (delta d) (span d) (travel x (d.segments (i.val+1)) n 0 0 0 contact)
      (travel (map (down (delta d)) x) (d.segments (i.val+1)) n 0 0 0 contact) := by
  unfold travel;split
  · simpa only [fits_down] using paired_copy (δ:=delta d) (t:=span d) (x:=never) (refl _)
  · have bound := rate.bounds i
    dsimp only [Nat.add_zero,map]
    exact ⟨flight_lane _ n _ contact a (by split <;> omega) rate.word,
      flight_lane _ n _ contact b (by split <;> omega) rate.word⟩

-- Reading the previous ten inputs through Level.get gives exactly these
-- relations. No recurrence or reachability condition on a new level.
private structure Inputs (d : Slice) (f g : Frame) : Prop where
  move : ∀ i v, g i v = map (down (delta d)) (f i v)
  same : ∀ i v, g i v = any ↔ f i v = any
  lanes : ∀ i v, Input (delta d) (span d) (f i v).fresh ∧ Input (delta d) (span d) (f i v).immune
  slow : ∀ i v c, lastCap d v = some c → f i v ≠ any → c ≤ 30

private theorem Inputs.paired (a : Inputs d f g) (rate : Rates d) (v : Target)
    (c : Nat) (cap : lastCap d v = some c) (i : Fin 10) (w : Wait) :
    Paired (delta d) (span d) (w.value d f v c i) (w.value d g v c i) := by
  simp only [Wait.value,a.same]
  split
  · exact paired_any
  · rename_i ne
    have slow := a.slow i v c cap ne
    cases w with
    | hit => exact paired_any
    | copy q =>
      simp only [a.move];exact paired_copy ⟨(a.lanes i q).1.fits,(a.lanes i q).2.fits⟩
    | fall q n contact keep limit =>
      have uncharged : (if keep then min c limit else c)-30 = 0 := by split <;> omega
      simp only [uncharged,Nat.min_zero,Nat.zero_mul,a.move]
      exact paired_travel rate i n contact (a.lanes i q).1 (a.lanes i q).2

private theorem Paired.keep (a : Paired δ t x y) {m : Need} (le : m.le x) :
    (map (down δ) m).le y :=
  trans (lowered le ⟨a.1.1,a.2.1⟩) ⟨a.1.2.1,a.2.2.1⟩

private theorem Paired.back (a : Paired δ t x y) {m : Need} (le : m.le y) :
    (map (lift δ t) m).le x := trans (raised le) ⟨a.1.2.2,a.2.2.2⟩

private theorem Paired.miss (a : Paired δ t x y) : y = never ↔ x = never := by
  have eq {m : Need} (h : never.le m) (f : Fits m) : m = never := by
    cases m;simp only [Fits,Need.le,never,Need.mk.injEq] at *;omega
  constructor
  · intro h;rw [h] at a
    have b := a.back (refl _)
    rw [fits_lift] at b
    exact eq b ⟨a.1.1,a.2.1⟩
  · intro h;rw [h] at a
    have b := a.keep (refl _)
    rw [fits_down] at b
    exact eq b ⟨Nat.le_trans (lift_bounds ..).1 a.1.2.2,Nat.le_trans (lift_bounds ..).1 a.2.2.2⟩

def compress (b : Level) (shift : Nat) : Level :=
  ⟨fun v => shifted (b.cost v) shift,b.holdOnly⟩

private theorem ordinary_step (rate : Rates d) (old : Ordinary d p f b) (a : Inputs d f g)
    (band : ∀ v, Band (delta d) (span d) slack (b.cost v)) (step : delta d ≤ slack) :
    Ordinary d p g (compress b (delta d)) := by
  have cost (v : Target) : (compress b (delta d)).cost v = map (down (delta d)) (b.cost v) :=
    (band v).offset
  constructor
  · constructor
    · intro v;rw [cost]
      have h := lowered (δ:=delta d) (old.closed.fit v) (refl never)
      rwa [fits_down] at h
    · intro v;rw [cost]
      have le := old.closed.lanes v
      have fit : (b.cost v).immune ≤ impossible := (old.closed.fit v).2
      simp only [map,down];split <;> split <;> omega
    · intro v;rw [cost,a.move]
      exact lowered (old.closed.carry v) ⟨(a.lanes 0 v).1.fits,(a.lanes 0 v).2.fits⟩
    · intro v c cap i w mem;rw [cost]
      exact (a.paired rate _ _ cap i w).keep (old.closed.wait _ _ cap _ _ mem)
    · intro v q e m mem;rw [cost,cost]
      obtain ⟨fit,eq⟩ := tap_down (band q) step m e
      rw [← eq];exact lowered (old.closed.tap _ _ _ _ mem) fit
  · intro z hz v;rw [cost]
    refine recover (band v) (old.greatest (fun q => map (lift (delta d) (span d)) (z q)) ?_ v)
    constructor
    · intro q
      have fit := raised (δ:=delta d) (t:=span d) (hz.fit q)
      rwa [fits_lift] at fit
    · intro q;have le := hz.lanes q
      simp only [map,lift];split <;> split <;> omega
    · intro q
      have prev := hz.carry q
      rw [a.move] at prev
      exact (paired_copy ⟨(a.lanes 0 q).1.fits,(a.lanes 0 q).2.fits⟩).back prev
    · intro q c cap i w mem
      exact (a.paired rate _ _ cap i w).back (hz.wait _ _ cap _ _ mem)
    · intro u q e m mem
      exact trans (raised (hz.tap _ _ _ _ mem)) (tap_lift _ (hz.fit q) m e ..)
  · change b.holdOnly = true ↔ _
    rw [old.held]
    constructor <;> rintro ⟨outside,h⟩ <;> refine ⟨outside,?_⟩ <;>
      intro v c cap i w mem hit <;> apply h _ _ cap i w mem
    · exact mt (a.paired rate _ _ cap i w).miss.mpr hit
    · exact mt (a.paired rate _ _ cap i w).miss.mp hit

-- History at level k is [k-1, ..., k-10]. In Rust the guard is run
-- with n = k+1 and the slice ends just before k (exclusive).
def past (r : Rows) (k : Nat) : Frame := fun i => (r (k-(i.val+1))).cost

def prior (x : Need) (amount : Nat) : Need :=
  if x = any ∨ x = never then x else map (· + amount) x

structure Guard (d : Slice) (r : Rows) (k slack : Nat) : Prop where
  slow : ∀ v c, lastCap d v = some c → (r k).cost v ≠ any → c ≤ 30
  room : ∀ v, let m := (r k).cost v
    m ≠ any → m ≠ never →
      max (span d) 100002 + slack < m.fresh ∧
      m.immune < min (unit-span d) 960002 - 10*delta d
  history : ∀ j, j ≤ 10 → ∀ v, (r (k-j)).cost v = prior ((r k).cost v) (j*delta d)

variable {r s : Rows} {k : Nat}

private theorem Guard.band (h : Guard d r k slack) (old : Ordinary d p (past r k) (r k))
    (v : Target) : Band (delta d) (span d) slack ((r k).cost v) := by
  by_cases a : (r k).cost v = any
  · exact .inl a
  by_cases b : (r k).cost v = never
  · exact .inr (.inl b)
  exact .inr (.inr ⟨old.closed.lanes v,h.room v a b⟩)

private theorem tags (h : Band δ t slack x) (j : Nat) :
    prior x j = any ↔ x = any := by
  rcases h with rfl|rfl|h
  · simp [prior]
  · simp [prior,never,any,impossible]
  · unfold prior;split
    · exact Iff.rfl
    · constructor
      · intro e;have eq := congrArg Need.fresh e;simp only [map,any] at eq;omega
      · intro e;rw [e] at h;simp only [any] at h;omega

private theorem prior_pair (h : Band δ t slack x) (i : Fin 10) :
    let a := prior x ((i.val+1)*δ)
    prior x (i.val*δ) = map (down δ) a ∧ Input δ t a.fresh ∧ Input δ t a.immune := by
  dsimp only
  rcases h with rfl|rfl|h
  · simp [prior,Input,map,any,down,impossible]
  · simp only [prior,or_true,if_true,fits_down,Input,never];simp [map,down]
  · have a : x ≠ any := by intro e;rw [e] at h;simp only [any] at h;omega
    have b : x ≠ never := by intro e;rw [e] at h;simp only [never,impossible] at h;omega
    have limit := Nat.mul_le_mul_right δ (show i.val+1 ≤ 10 by omega)
    simp only [Nat.add_mul,Nat.one_mul] at limit
    simp only [prior,a,b,or_self,if_false,map,Input,down,Nat.add_mul,Nat.one_mul,
      Need.mk.injEq,unit,impossible] at *
    generalize i.val * δ = n at *
    split <;> split <;> omega

private theorem Guard.inputs (h : Guard d r k slack) (old : Ordinary d p (past r k) (r k)) :
    Inputs d (past r k) (past r (k+1)) := by
  have left (i : Fin 10) (v : Target) :
      past r k i v = prior ((r k).cost v) ((i.val+1)*delta d) := h.history _ (by omega) _
  have right (i : Fin 10) (v : Target) :
      past r (k+1) i v = prior ((r k).cost v) (i.val*delta d) := by
    rw [past,Nat.add_sub_add_right];exact h.history _ (by omega) _
  constructor
  · intro i v;rw [left,right];exact (prior_pair (h.band old v) i).1
  · intro i v;rw [left,right,tags (h.band old v),tags (h.band old v)]
  · intro i v;rw [left];exact (prior_pair (h.band old v) i).2
  · intro i v c cap;rw [left,Ne,tags (h.band old v)];exact h.slow v c cap

private theorem advance (h : Band δ t slack x) (step : δ ≤ slack) :
    let y := shifted x δ
    Band δ t (slack-δ) y ∧ (y = any ↔ x = any) ∧
      ∀ j, prior y ((j+1)*δ) = prior x (j*δ) := by
  rcases h with rfl|rfl|h
  · simp [shifted,prior,Band]
  · simp [shifted,prior,Band]
  · have a : x ≠ any := by intro e;rw [e] at h;simp only [any] at h;omega
    have b : x ≠ never := by intro e;rw [e] at h;simp only [never,impossible] at h;omega
    have m : shifted x δ = map (· - δ) x := if_neg (not_or.mpr ⟨a,b⟩)
    have c : shifted x δ ≠ any := by
      rw [m];intro e;have eq := congrArg Need.fresh e;simp only [map,any] at eq;omega
    have e : shifted x δ ≠ never := by
      rw [m];intro e;have eq := congrArg Need.immune e;simp only [map,never,impossible] at eq;omega
    simp only [Band,prior,c,e,a,b,or_self,false_or,if_false,iff_self,and_true,true_and]
    simp only [m,map,Need.mk.injEq,Nat.add_mul,Nat.one_mul]
    exact ⟨⟨by omega,by omega,by omega⟩,fun j => ⟨by omega,by omega⟩⟩

-- Replacing the tail is unrestricted. This covers both appending and
-- truncating to a shared prefix before rebuilding at a different deadline.
theorem extend (rate : Rates d) (old : Ordinary d p (past r k) (r k))
    (h : Guard d r k slack) (step : delta d ≤ slack)
    (keep : ∀ j, j ≤ k → s j = r j) (next : s (k+1) = compress (r k) (delta d)) :
    Ordinary d p (past s (k+1)) (s (k+1)) ∧ Guard d s (k+1) (slack-delta d) := by
  have same : past s (k+1) = past r (k+1) := by
    funext i;unfold past;rw [keep _ (by omega)]
  have move (v : Target) := advance (h.band old v) step
  constructor
  · rw [next,same];exact ordinary_step rate old (h.inputs old) (h.band old) step
  · constructor
    · intro v c cap;rw [next];exact fun ne => h.slow _ _ cap (mt (move v).2.1.mpr ne)
    · intro v;rw [next];intro m a b
      exact ((move v).1.resolve_left a |>.resolve_left b).2
    · intro j le v;rw [next]
      cases j with
      | zero => simp only [Nat.sub_zero,next,prior,Nat.zero_mul,map,Nat.add_zero];split <;> rfl
      | succ j =>
        rw [Nat.add_sub_add_right,keep _ (Nat.sub_le ..),h.history j (by omega)]
        exact ((move v).2.2 j).symm

-- Safe even while testing a shift which will exceed the retained limit.
-- The largest segment is 40 rows; there are exactly ten history reads.
theorem words (rate : Rates d) (h : Guard d r k slack) (limit : slack ≤ unit)
    (old : Ordinary d p (past r k) (r k)) :
    10*delta d ≤ impossible ∧ slack + delta d ≤ impossible ∧
    ∀ v, let x := (r k).cost v
      x ≠ any → x ≠ never →
        slack ≤ x.fresh ∧ slack ≤ x.immune ∧ x.fresh+10*delta d ≤ impossible ∧
        x.immune+10*delta d ≤ impossible := by
  have low : delta d ≤ span d := (rate.bounds 0).2
  have high := rate.word
  simp only [unit,impossible] at limit ⊢
  refine ⟨by omega,by omega,?_⟩
  intro v a b
  have le := old.closed.lanes v
  have fit := h.room v a b
  omega

private theorem compress_add (base : Level) (a b : Nat)
    (fit : ∀ v, Fits (base.cost v)) :
    compress (compress base a) b = compress base (a+b) := by
  have one (x : Need) (bounds : Fits x) : shifted (shifted x a) b = shifted x (a+b) := by
    by_cases e : x = any ∨ x = never
    · simp only [shifted,e,if_true]
    simp only [shifted,e,if_false,map,Nat.sub_sub]
    split
    · rename_i eq
      simp only [Fits,Need.le,never,any,Need.mk.injEq] at bounds eq ⊢
      rcases eq with eq|eq
      · omega
      · have same : x = never := by
          cases x;simp only [never,Need.mk.injEq] at *;omega
        exact False.elim (e (.inr same))
    · rfl
  unfold compress
  exact congrArg (fun cost => Level.mk cost base.holdOnly) (funext fun v => one _ (fit v))

-- A block stores one Rc base and a cumulative shift. The comparison
-- against Level.limit is needed only at its last retained index.
def Block (d : Slice) (r : Rows) (k n slack : Nat) :=
  Guard d r k slack ∧ n*delta d ≤ slack ∧
  ∀ j, 0 < j → j ≤ n → r (k+j) = compress (r k) (j*delta d)

theorem block (rate : Rates d) (old : Ordinary d p (past r k) (r k))
    {n : Nat} (run : Block d r k n slack) :
    Ordinary d p (past r (k+n)) (r (k+n)) ∧ Guard d r (k+n) (slack-n*delta d) := by
  induction n with
  | zero => simpa only [Nat.add_zero,Nat.zero_mul,Nat.sub_zero] using And.intro old run.1
  | succ n ih =>
    obtain ⟨h,limit,rows⟩ := run
    rw [Nat.add_mul,Nat.one_mul] at limit
    obtain ⟨last,room⟩ := ih ⟨h,by omega,fun j pos le => rows j pos (by omega)⟩
    rw [Nat.add_mul,Nat.one_mul,← Nat.sub_sub]
    apply extend rate last room (by omega) (fun _ _ => rfl)
    rw [show k+n+1 = k+(n+1) by omega,rows (n+1) (by omega) (Nat.le_refl _),
      Nat.add_mul,Nat.one_mul]
    by_cases pos : 0 < n
    · rw [rows n pos (by omega),compress_add _ _ _ old.closed.fit]
    · simp only [show n = 0 by omega,Nat.add_zero,Nat.zero_mul,Nat.zero_add]

private theorem Ordinary.unique {b' : Level} (a : Ordinary d p f b) (a' : Ordinary d p f b') :
    b = b' := by
  have cost : b.cost = b'.cost := by
    funext v
    have eq {x y : Need} (le : x.le y) (ge : y.le x) : x = y := by
      cases x;cases y;simp only [Need.le,Need.mk.injEq] at *;omega
    exact eq (a'.greatest _ a.closed v) (a.greatest _ a'.closed v)
  have held : b.holdOnly = b'.holdOnly := Bool.eq_iff_iff.mpr (a.held.trans a'.held.symm)
  cases b;cases b';simp only [Level.mk.injEq] at *;exact ⟨cost,held⟩

-- Even the oldest exit consulted by the reference step at k uses
-- turns.last(). The tests for a complete frame and non-opening age make
-- dt, contact, instant, and floor eligibility independent of the index.
theorem stationary (d : Slice) (k elapsed : Nat) (count : 0 < d.capCount)
    (long : d.capCount+10 ≤ k+1) (late : prefixLen d.build.floors ≤ elapsed) :
    1 < k ∧ d.capCount ≤ k ∧ min k 10 = 10 ∧
    (∀ j, j ≤ 10 → d.cap (k-j) = lastCap d) ∧
    age d.build.floors elapsed = d.build.stable k :=
  ⟨by omega,by omega,by omega,fun _ _ => by
    unfold Slice.cap lastCap;rw [Nat.min_eq_right (by omega)],stable_age _ _ late⟩

-- Local contract of the uncompressed implementation on stable rows.
-- It only concerns the cold table, never the proposed compressed table.
def Reference (d : Slice) (p : Stencil) (clock : Nat → Age) (ref : Rows) (n : Nat) :=
  ∀ i, i ≤ n → d.capCount+10 ≤ i+1 → clock i = d.build.stable i →
    Ordinary d p (past ref i) (ref i)

-- An ordinary extension may immediately follow a shared row. Every
-- compressed row has a retained base and all intervening shifts, but
-- there are no assumptions on rows past the current truncation.
def Generated (d : Slice) (clock : Nat → Age) (r : Rows) (n : Nat) :=
  r 0 = d.build.terminal ∧ ∀ i, 0 < i → i ≤ n →
    r i = d.build.extend i (clock i) (fun j => r j.val) ∨
    ∃ k m slack, 0 < m ∧ i = k+m ∧ d.capCount+10 ≤ k+1 ∧
      clock k = d.build.stable k ∧ clock i = d.build.stable i ∧ Block d r k m slack

variable {clock : Nat → Age} {n : Nat} {ref : Rows}

theorem Generated.trim (gen : Generated d clock r n) {m : Nat} (small : m ≤ n)
    (keep : ∀ i, i ≤ m → s i = r i) (other : Nat → Age)
    (same : ∀ i, 0 < i → i ≤ m → other i = clock i) :
    Generated d other s m := by
  refine ⟨(keep 0 (Nat.zero_le _)).trans gen.1,?_⟩
  intro i pos hi
  rcases gen.2 i pos (by omega) with normal|⟨k,j,l,nonempty,eq,long,base,last,h,cost,rows⟩
  · have prev : (fun a : Fin i => s a.val) = (fun a : Fin i => r a.val) :=
      funext fun a => keep _ (by omega)
    left;rw [prev,keep i hi,same i pos hi];exact normal
  · right
    refine ⟨k,j,l,nonempty,eq,long,(same k (by omega) (by omega)).trans base,
      (same i pos hi).trans last,?_,cost,?_⟩
    · have head := keep k (by omega)
      constructor
      · rw [head];exact h.slow
      · rw [head];exact h.room
      · intro t le v;rw [head,keep _ (by omega)];exact h.history t le v
    · intro t lo le;rw [keep _ (by omega),keep _ (by omega)];exact rows t lo le

theorem retained (gen : Generated d (d.build.tight n) r n) :
    Generated d d.build.stable r (n-prefixLen d.build.floors) :=
  gen.trim (Nat.sub_le ..) (fun _ _ => rfl) _ (fun i pos le =>
    (stable_age d.build.floors (n-i) (by omega)).symm)

theorem exact_rows (rate : Rates d) (cold : Built d.build ref clock n)
    (plain : Reference d p clock ref n) (gen : Generated d clock r n) :
    ∀ i, i ≤ n → r i = ref i := by
  intro i
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    intro hi
    by_cases z : i = 0
    · subst i;exact gen.1.trans cold.terminal.symm
    have earlier (j : Nat) (le : j ≤ i) : past r j = past ref j := by
      funext t;unfold past;rw [ih _ (by omega) (by omega)]
    rcases gen.2 i (by omega) hi with normal|⟨k,m,l,pos,eq,long,base,last,run⟩
    · have prev : (fun j : Fin i => r j.val) = (fun j : Fin i => ref j.val) :=
        funext fun j => ih _ j.isLt (by omega)
      rw [normal,prev,← cold.level i (by omega) hi]
    · have old : Ordinary d p (past r k) (r k) := by
        rw [earlier k (by omega),ih k (by omega) (by omega)]
        exact plain _ (by omega) long base
      have output := (block rate old run).1
      rw [← eq,earlier i (Nat.le_refl _)] at output
      exact output.unique (plain i hi (by omega) last)

theorem admission {u : Agenda.Window} {inside : State → Bool}
    (setup : Setup u d inside) (dated : Dated d.build clock (limit u))
    (checks : Local u d ref clock inside) (rate : Rates d)
    (cold : Built d.build ref clock (limit u)) (plain : Reference d p clock ref (limit u))
    (gen : Generated d clock r (limit u)) :
    Agenda.Sound (installed u d r) :=
  sound setup dated checks cold.terminal (exact_rows rate cold plain gen)

end FirstLock.Suffix.SliceDrift
