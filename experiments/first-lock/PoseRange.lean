import Orbit
import Blocks

/- Count all clear orientations, including poses in midair. The four
   rotations of O remain distinct vertices, but share their lock key. -/
namespace FirstLock.PoseRange
open Space

-- Translate the origin to the bottom left of its bounding rectangle.
-- cols and rows count placements of that rectangle in a 10 × 39 field.
private structure Box where
  left : Int
  bottom : Int
  cols : Nat
  rows : Nat

private def box (k : Kind) (r : Rotation) : Box :=
  if k == .o then ⟨1,1,9,38⟩ else if k == .i then
    match r.val with
    | 0 => ⟨0,2,7,39⟩
    | 1 => ⟨2,0,10,36⟩
    | 2 => ⟨0,1,7,39⟩
    | _ => ⟨1,0,10,36⟩
  else
    match r.val with
    | 0 => ⟨0,1,8,38⟩
    | 1 => ⟨1,0,9,37⟩
    | 2 => ⟨0,0,8,38⟩
    | _ => ⟨0,0,9,37⟩

private def offsets (k : Kind) (r : Rotation) := k.shape.map fun c => orient k r c.1 c.2

-- The four sides need not be witnessed by the same cells.
private theorem sides (k : Kind) : ∀ r : Rotation,
    let b := box k r
    let cells := offsets k r
    (cells.any fun c => c.1 == b.left) ∧ (cells.any fun c => c.2 == b.bottom) ∧
    (cells.any fun c => c.1 == b.left+10-b.cols) ∧ (cells.any fun c => c.2 == b.bottom+39-b.rows) := by
  cases k <;> decide

variable {board : Board} {p q : Pose} {t u : Target} {owner : Bool → Kind}

private theorem inside (free : blocked board p = false) :
    let b := box p.piece p.rot
    0 ≤ signed p.x + b.left ∧ signed p.x + b.left < b.cols ∧
    0 ≤ signed p.y + b.bottom ∧ signed p.y + b.bottom < b.rows := by
  have cell (c : Cell) (mem : c ∈ offsets p.piece p.rot) :
      0 ≤ signed p.x + c.1 ∧ signed p.x + c.1 < 10 ∧
      0 ≤ signed p.y + c.2 ∧ signed p.y + c.2 < 39 := by
    obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp mem
    apply Classical.byContradiction
    intro bad
    dsimp only at bad
    have hit : blocked board p := by
      apply List.any_eq_true.mpr
      refine ⟨_,List.mem_map_of_mem _ m,?_⟩
      simp only [occupied,Bool.or_eq_true,decide_eq_true_eq]
      omega
    rw [free] at hit;cases hit
  obtain ⟨l,b,r,t⟩ := sides p.piece p.rot
  obtain ⟨cl,ml,el⟩ := List.any_eq_true.mp l
  obtain ⟨cb,mb,eb⟩ := List.any_eq_true.mp b
  obtain ⟨cr,mr,er⟩ := List.any_eq_true.mp r
  obtain ⟨ct,mt,et⟩ := List.any_eq_true.mp t
  simp only [beq_iff_eq] at el eb er et
  have := (cell cl ml).1
  have := (cell cb mb).2.2.1
  have := (cell cr mr).2.1
  have := (cell ct mt).2.2.2
  dsimp only;omega

theorem clear_row (free : blocked board p = false) : 0 ≤ p.row ∧ p.row < 40 := by
  have size (k : Kind) : ∀ r : Rotation,
      (box k r).rows ≤ k.origin + (box k r).bottom + 1 ∧ k.origin + (box k r).bottom < 40 := by
    cases k <;> decide
  have := size p.piece p.rot
  have := inside free
  unfold Pose.row;omega

theorem clear_y {w : World} {p : Pose} (h : blocked w.board p = false) :
    -2 ≤ signed p.y ∧ signed p.y ≤ 37 := by
  have size (k : Kind) : ∀ r : Rotation,
      (box k r).bottom ≤ 2 ∧ (box k r).rows ≤ (box k r).bottom + 38 := by
    cases k <;> decide
  have := size p.piece p.rot
  have := inside h
  omega

-- Minimum number of consecutive cells in any occupied column.
private def depth (k : Kind) (r : Rotation) :=
  if k == .o then 2 else if r.val % 2 == 0 then 1 else
    match k with
    | .i => 4
    | .s | .z => 2
    | _ => 1

-- After one downward step, each cell lies either in the original shape
-- or in its copy d+1 rows below, for any d below the minimum depth.
private theorem cover (k : Kind) : ∀ r : Rotation, ∀ d : Fin (depth k r),
    let cells := offsets k r
    cells.all fun c => decide ((c.1,c.2-1) ∈ cells ∨ (c.1,c.2+d.val) ∈ cells) := by
  cases k <;> decide

private theorem cells_at (p : Pose) : p.cells =
    (offsets p.piece p.rot).map fun c => (signed p.x+c.1,signed p.y+c.2) := by
  simp only [Pose.cells,offsets,List.map_map,Function.comp_def]

private theorem gap (kind : p.piece = q.piece) (rot : p.rot = q.rot)
    (fp : blocked board p = false) (fq : blocked board q = false)
    (gp : grounded board p) (x : signed p.x = signed q.x) (above : signed q.y < signed p.y) :
    (depth p.piece p.rot : Int) < signed p.y - signed q.y := by
  apply Classical.byContradiction
  intro small
  have := Int.toNat_of_nonneg (show 0 ≤ signed p.y - signed q.y - 1 by omega)
  let d : Fin (depth p.piece p.rot) := ⟨(signed p.y - signed q.y - 1).toNat,by omega⟩
  have down : signed (p.move 0 (-1)).y = signed p.y - 1 := by
    change signed (coord (signed p.y + -1)) = _
    have value (c : Coord) : signed c = (c.val:Int) - 128 := rfl
    rw [signed_coord] <;> simp only [value] at above ⊢ <;> omega
  have side : signed (p.move 0 (-1)).x = signed p.x := by
    simp only [Pose.move,Pose.make,Int.add_zero,restore_coord]
  obtain ⟨c,mem,hit⟩ := List.any_eq_true.mp gp
  rw [cells_at,down,side] at mem
  obtain ⟨⟨u,v⟩,orig,rfl⟩ := List.mem_map.mp mem
  have collision {r : Pose} {w : Int} (cell : (u,w) ∈ offsets r.piece r.rot)
      (sx : signed r.x = signed p.x) (sy : signed r.y + w = signed p.y - 1 + v) :
      blocked board r := by
    rw [blocked,cells_at]
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_map_of_mem _ cell,?_⟩
    dsimp only
    rw [sx,sy]
    exact hit
  have test := List.all_eq_true.mp (cover p.piece p.rot d) (u,v) orig
  rcases of_decide_eq_true test with upper|lower
  · have bad := collision (r:=p) upper rfl (by dsimp;omega)
    rw [fp] at bad;cases bad
  · have low : (u,v+d.val) ∈ offsets q.piece q.rot := by rw [← kind,← rot];exact lower
    have bad := collision (r:=q) low x.symm (by dsimp [d];omega)
    rw [fq] at bad;cases bad

private theorem same_pose (kind : p.piece = q.piece) (rot : p.rot = q.rot)
    (x : signed p.x = signed q.x) (y : signed p.y = signed q.y) : p = q := by
  have hx : p.x = q.x := by rw [← restore_coord p.x,x,restore_coord]
  have hy : p.y = q.y := by rw [← restore_coord p.y,y,restore_coord]
  cases p;cases q;simp_all only [Pose.mk.injEq,true_and,and_self]

-- Each bin spans one row in the general code and depth+1 rows in the
-- supported code. Only the latter's injectivity needs ground contact.
private def skip (ground : Bool) (k : Kind) (r : Rotation) := if ground then depth k r else 0

private def rows (ground : Bool) (k : Kind) (r : Rotation) :=
  ((box k r).rows-1) / (skip ground k r+1) + 1

private def area (ground : Bool) (k : Kind) (r : Rotation) := (box k r).cols * rows ground k r

private def start (ground : Bool) (k : Kind) (r : Rotation) :=
  match r.val with
  | 0 => 0
  | 1 => area ground k 0
  | 2 => area ground k 0 + area ground k 1
  | _ => area ground k 0 + area ground k 1 + area ground k 2

private theorem ordered (ground : Bool) (k : Kind) : ∀ i j : Rotation, i.val < j.val →
    start ground k i + area ground k i ≤ start ground k j := by
  cases ground <;> cases k <;> decide

-- O: 4 × 342. I: 2 × (273 + 360). All others: 2 × (304 + 333).
private theorem capacity (k : Kind) : ∀ i : Rotation,
    start false k i + area false k i ≤ 1368 ∧
    ((k = .o → i = 0) → start false k i + area false k i ≤ 1274) := by
  cases k <;> decide

-- Grounded: O uses 13 bins per column; vertical I uses 8.
def groundLimit : Kind → Nat
  | .o => 468
  | .i => 440
  | .s | .z => 538
  | _ => 646

private theorem ground_capacity (k : Kind) : ∀ i : Rotation,
    start true k i + area true k i ≤ groundLimit k := by
  cases k <;> decide

private def column (p : Pose) := (signed p.x + (box p.piece p.rot).left).toNat

private def bin (ground : Bool) (p : Pose) :=
  (signed p.y + (box p.piece p.rot).bottom).toNat / (skip ground p.piece p.rot+1)

def index (ground : Bool) (p : Pose) :=
  start ground p.piece p.rot + (column p * rows ground p.piece p.rot + bin ground p)

private theorem nat_lt {i : Int} {n : Nat} (lo : 0 ≤ i) (hi : i < n) : i.toNat < n := by
  have := Int.toNat_of_nonneg lo;omega

private theorem column_lt (free : blocked board p = false) :
    column p < (box p.piece p.rot).cols :=
  nat_lt (inside free).1 (inside free).2.1

private theorem row_lt (ground : Bool) (free : blocked board p = false) :
    bin ground p < rows ground p.piece p.rot := by
  unfold bin
  obtain ⟨_,_,b,y⟩ := inside free
  have := nat_lt b y
  apply Nat.lt_succ_of_le
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (by omega))

private theorem upper (ground : Bool) (free : blocked board p = false) :
    index ground p < start ground p.piece p.rot + area ground p.piece p.rot := by
  exact Nat.add_lt_add_left (pair_lt (column_lt free) (row_lt ground free)) _

private theorem earlier (ground : Bool) (free : blocked board p = false) (kind : p.piece = q.piece)
    (lt : p.rot.val < q.rot.val) : index ground p < index ground q := by
  have order := ordered ground p.piece _ _ lt
  have high := upper ground free
  rw [kind] at high order
  exact Nat.lt_of_lt_of_le high (Nat.le_trans order (Nat.le_add_right _ _))

private theorem bin_span {a b d : Nat} (same : a/(d+1) = b/(d+1)) : a ≤ b+d := by
  have h := Nat.mod_add_div a (d+1)
  rw [same] at h
  have := Nat.mod_add_div b (d+1)
  have := Nat.mod_lt a (show 0 < d+1 by omega)
  omega

theorem index_inj (ground : Bool) (kind : p.piece = q.piece)
    (fp : blocked board p = false) (fq : blocked board q = false)
    (gp : ground → grounded board p) (gq : ground → grounded board q)
    (eq : index ground p = index ground q) : p = q := by
  have rot : p.rot = q.rot := by
    rcases Nat.lt_trichotomy p.rot.val q.rot.val with lt|e|gt
    · exact False.elim (Nat.ne_of_lt (earlier ground fp kind lt) eq)
    · exact Fin.ext e
    · exact False.elim (Nat.ne_of_lt (earlier ground fq kind.symm gt) eq.symm)
  have a := inside fp
  have b := inside fq
  have h := row_lt ground fp
  simp only [index,kind,rot] at a b h eq
  obtain ⟨x,y⟩ := pair_inj h (row_lt ground fq) (Nat.add_left_cancel eq)
  simp only [column,bin,kind,rot] at x y
  have hx : signed p.x = signed q.x := by
    have := Int.toNat_of_nonneg a.1
    have := Int.toNat_of_nonneg b.1
    omega
  apply same_pose kind rot hx
  have := Int.toNat_of_nonneg a.2.2.1
  have := Int.toNat_of_nonneg b.2.2.1
  have lhs := bin_span y
  have rhs := bin_span y.symm
  cases ground
  · simp only [skip,Bool.false_eq_true,if_false] at lhs rhs
    omega
  · have up := gap kind rot fp fq (gp rfl) hx
    have down := gap kind.symm rot.symm fq fp (gq rfl) hx.symm
    simp only [skip,if_true,kind,rot] at lhs rhs up
    omega

def placements (ground : Bool) := if ground then 646 else 1368

theorem index_lt (ground : Bool) (free : blocked board p = false) :
    index ground p < placements ground := by
  apply Nat.lt_of_lt_of_le (upper ground free)
  cases ground
  · exact (capacity p.piece p.rot).1
  · have bound (k : Kind) : groundLimit k ≤ 646 := by cases k <;> decide
    exact Nat.le_trans (ground_capacity _ _) (bound _)

def spinId : Spin → Nat
  | .plain => 0
  | .mini => 1
  | .full => 2

theorem spinId_lt (s : Spin) : spinId s < 3 := by cases s <;> decide

theorem spinId_inj {s r : Spin} (eq : spinId s = spinId r) : s = r := by
  cases s <;> cases r <;> first | rfl | contradiction

private def tag (s : Spin) (h : Bool) := spinId s * 2 + h.toNat

private theorem tag_lt (s : Spin) (h : Bool) : tag s h < 6 := by cases s <;> cases h <;> decide

private theorem tag_inj {s r : Spin} {h g : Bool} (eq : tag s h = tag r g) :
    s = r ∧ h = g := by
  cases s <;> cases r <;> cases h <;> cases g <;> first | exact ⟨rfl,rfl⟩ | contradiction

def width : Nat := 1368*3*2
def code (t : Target) := index false t.pose * 6 + tag t.spin t.held

theorem code_lt (free : blocked board t.pose = false) : code t < width :=
  pair_lt (index_lt false free) (tag_lt t.spin t.held)

theorem code_inj (ht : t.pose.piece = owner t.held) (hu : u.pose.piece = owner u.held)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (eq : code t = code u) : t = u := by
  obtain ⟨same,bits⟩ := pair_inj (tag_lt t.spin t.held) (tag_lt u.spin u.held) eq
  obtain ⟨spin,held⟩ := tag_inj bits
  have pose := index_inj false (by rw [ht,hu,held]) ft fu (by simp) (by simp) same
  cases t;cases u;simp_all only [Target.mk.injEq,true_and,and_self]

-- Row r forces |y| ≥ r-1. Each power of two crossed removes one possible
-- grid. HeightRange proves the bound including the unshifted decimal.
def heightSlots (r : Nat) :=
  if 33 ≤ r then 2 else if 17 ≤ r then 3 else if 9 ≤ r then 4 else
  if 5 ≤ r then 5 else if 3 ≤ r then 6 else if 2 ≤ r then 7 else 9

-- Signed zeros, three offsets from the restored phase, decimal endpoints.
def heightWidth (r : Nat) := 3089 + 1000001 * heightSlots r

theorem heightWidth_anti {i j : Nat} (le : i ≤ j) : heightWidth j ≤ heightWidth i := by
  unfold heightWidth heightSlots
  repeat' first | omega | split

variable {y z : Nat}

-- An unmarked pose uses its own row. A marked, supported pose uses the
-- row immediately below it, which a clear pose cannot occupy. The extra
-- bottom row handles floor contact. Only one non-plain verdict is paired.
def columns (k : Kind) (i : Nat) := (box k (Fin.ofNat i)).cols
def shaft (p : Pose) := offset (columns p.piece) p.rot.val + column p

theorem inColumn (free : blocked board p = false) :
    column p < columns p.piece p.rot.val := by
  have rot : (Fin.ofNat p.rot.val : Rotation) = p.rot := Fin.ext (Nat.mod_eq_of_lt p.rot.isLt)
  unfold columns;rw [rot];exact column_lt free

theorem shaft_lt (free : blocked board p = false) : shaft p < 36 := by
  have all (k : Kind) : offset (columns k) 4 ≤ 36 := by cases k <;> decide
  exact Nat.lt_of_lt_of_le (before p.rot.isLt (inColumn free)) (all _)

def anchor (t : Target) := t.pose.row.toNat + if t.spin = .plain then 0 else 1

theorem anchor_lt (free : blocked board t.pose = false) : anchor t < 41 := by
  have bounds := clear_row free
  have := Int.toNat_of_nonneg bounds.1
  unfold anchor;split <;> omega

theorem paired_inj (kind : t.pose.piece = u.pose.piece)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (gt : t.spin ≠ .plain → grounded board t.pose) (gu : u.spin ≠ .plain → grounded board u.pose)
    (side : shaft t.pose = shaft u.pose) (row : anchor t = anchor u) :
    t.pose = u.pose ∧ (t.spin = .plain ↔ u.spin = .plain) := by
  have col := inColumn ft
  unfold shaft at side
  rw [kind] at col side
  obtain ⟨turn,x⟩ := same_block col (inColumn fu) side
  have rot := Fin.ext turn
  have a := (inside ft).1
  have b := (inside fu).1
  simp only [column,kind,rot] at x a
  have horiz : signed t.pose.x = signed u.pose.x := by
    have := Int.toNat_of_nonneg a
    have := Int.toNat_of_nonneg b
    omega
  have l := Int.toNat_of_nonneg (clear_row ft).1
  have r := Int.toNat_of_nonneg (clear_row fu).1
  simp only [anchor,Pose.row,kind] at row l r
  have pos (k : Kind) : ∀ a : Rotation, 0 < depth k a := by cases k <;> decide
  have diff : t.spin = .plain ↔ u.spin = .plain := by
    constructor
    · intro clear;apply Classical.byContradiction;intro mark
      rw [if_pos clear,if_neg mark] at row
      have := gap kind.symm rot.symm fu ft (gu mark) horiz.symm (by omega)
      have := pos u.pose.piece u.pose.rot
      omega
    · intro clear;apply Classical.byContradiction;intro mark
      rw [if_pos clear,if_neg mark] at row
      have := gap kind rot ft fu (gt mark) horiz (by omega)
      have := pos t.pose.piece t.pose.rot
      omega
  simp only [diff] at row
  exact ⟨same_pose kind rot horiz (by omega),diff⟩

def words (decimal : Bool) (row : Nat) :=
  if decimal then 1000000 else heightWidth row

private def pairedPrice (decimal : Bool) (i : Nat) := words decimal (i-1)

def pairedWidth (decimal : Bool) := 36 * offset (pairedPrice decimal) 41

def paired (decimal : Bool) (t : Target) (y : Nat) :=
  shaft t.pose * offset (pairedPrice decimal) 41 +
    (offset (pairedPrice decimal) (anchor t) + y)

private theorem pairedRoom (decimal : Bool) (bound : y < words decimal t.pose.row.toNat) :
    y < pairedPrice decimal (anchor t) := by
  apply Nat.lt_of_lt_of_le bound
  unfold pairedPrice words;split
  · exact Nat.le_refl _
  · apply heightWidth_anti;unfold anchor;split <;> omega

theorem paired_lt (decimal : Bool) (ft : blocked board t.pose = false)
    (bound : y < words decimal t.pose.row.toNat) : paired decimal t y < pairedWidth decimal :=
  pair_lt (shaft_lt ft) (before (anchor_lt (t:=t) ft) (pairedRoom (t:=t) decimal bound))

theorem paired_unique (decimal : Bool) (kind : t.pose.piece = u.pose.piece)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (gt : t.spin ≠ .plain → grounded board t.pose) (gu : u.spin ≠ .plain → grounded board u.pose)
    (bt : y < words decimal t.pose.row.toNat) (bu : z < words decimal u.pose.row.toNat)
    (eq : paired decimal t y = paired decimal u z) :
    t.pose = u.pose ∧ (t.spin = .plain ↔ u.spin = .plain) ∧ y = z := by
  have a := pairedRoom (t:=t) decimal bt
  have b := pairedRoom (t:=u) decimal bu
  obtain ⟨side,e⟩ := pair_inj (before (anchor_lt (t:=t) ft) a) (before (anchor_lt (t:=u) fu) b) eq
  obtain ⟨row,height⟩ := same_block a b e
  obtain ⟨pose,spin⟩ := paired_inj kind ft fu gt gu side row
  exact ⟨pose,spin,height⟩

-- A single verdict can use depth+1 rows per bin on contact. At reset
-- endpoints the two verdicts share a bin on adjacent (exclusive) rows.
inductive Layout where
  | single (ground : Bool)
  | edge

def Layout.support (a : Layout) (board : Board) (t : Target) := match a with
  | .single g => g → grounded board t.pose
  | .edge => t.spin ≠ .plain → grounded board t.pose

private def bins (a : Layout) (k : Kind) (r : Rotation) := match a with
  | .single g => rows g k r
  | .edge => (box k r).rows+1

private def bucket (a : Layout) (t : Target) := match a with
  | .single g => bin g t.pose
  | .edge => (signed t.pose.y + (box t.pose.piece t.pose.rot).bottom).toNat +
      if t.spin = Spin.plain then 1 else 0

private theorem bucket_lt (a : Layout) (ft : blocked board t.pose = false) :
    bucket a t < bins a t.pose.piece t.pose.rot := by
  cases a with
  | single g => exact row_lt g ft
  | edge =>
    obtain ⟨_,_,lo,hi⟩ := inside ft
    have := nat_lt lo hi
    simp only [bucket,bins];split <;> omega

private theorem bucket_inj (a : Layout) (kind : t.pose.piece = u.pose.piece)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (gt : a.support board t) (gu : a.support board u)
    (rot : t.pose.rot = u.pose.rot) (col : column t.pose = column u.pose)
    (row : bucket a t = bucket a u) :
    t.pose = u.pose ∧ (a = .edge → (t.spin = .plain ↔ u.spin = .plain)) := by
  cases a with
  | single g =>
    refine ⟨index_inj g kind ft fu gt gu ?_,by simp⟩
    simp only [bucket] at row
    simp only [index,kind,rot,col,row]
  | edge =>
    suffices e : anchor t = anchor u from
      (paired_inj kind ft fu gt gu (by simp only [shaft,kind,rot,col]) e).imp_right (fun h _ => h)
    have := Int.toNat_of_nonneg (inside ft).2.2.1
    have := Int.toNat_of_nonneg (inside fu).2.2.1
    have := Int.toNat_of_nonneg (clear_row ft).1
    have := Int.toNat_of_nonneg (clear_row fu).1
    simp only [bucket,anchor,Pose.row,kind,rot] at *
    by_cases pt : t.spin = .plain <;> by_cases pu : u.spin = .plain <;>
      simp only [pt,pu,if_pos,if_false] at row ⊢ <;> omega

-- A single bin need only pay for the most expensive admissible row.
-- Clip both ends to the orientation's box before taking this maximum.
private def peak (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (peak f start n) (f (start+n))

private theorem peak_ge {f : Nat → Nat} {i start n : Nat} (lo : start ≤ i) (hi : i < start+n) :
    f i ≤ peak f start n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.eq_or_lt_of_le (show i ≤ start+n by omega) with eq|lt
    · rw [eq];exact Nat.le_max_right ..
    · exact Nat.le_trans (ih lt) (Nat.le_max_left ..)

variable (a : Layout) (cost : Kind → Int → Nat)

private def price (k : Kind) (r : Rotation) (i : Nat) :=
  let b := box k r
  let first := match a with | .single g => i*(skip g k r+1) | .edge => i-1
  let last := match a with | .single g => (i+1)*(skip g k r+1) | .edge => i+1
  peak (fun j => cost k (j-b.bottom)) first (min b.rows last - first)

private def binSize (k : Kind) (r : Rotation) (i : Nat) :=
  (box k r).cols * price a cost k r i

private def rotationSize (k : Kind) (i : Nat) :=
  let r : Rotation := Fin.ofNat i
  offset (binSize a cost k r) (bins a k r)

private def inBin (t : Target) (y : Nat) :=
  column t.pose * price a cost t.pose.piece t.pose.rot (bucket a t) + y

private def inRotation (t : Target) (y : Nat) :=
  offset (binSize a cost t.pose.piece t.pose.rot) (bucket a t) + inBin a cost t y

def rowIndex (t : Target) (y : Nat) :=
  offset (rotationSize a cost t.pose.piece) t.pose.rot.val + inRotation a cost t y

def rowTotal (k : Kind) := offset (rotationSize a cost k) 4

private theorem price_lt (ft : blocked board t.pose = false)
    (bound : y < cost t.pose.piece (signed t.pose.y)) :
    y < price a cost t.pose.piece t.pose.rot (bucket a t) := by
  obtain ⟨_,_,lo,hi⟩ := inside ft
  let i := (signed t.pose.y + (box t.pose.piece t.pose.rot).bottom).toNat
  have room : i < (box t.pose.piece t.pose.rot).rows := nat_lt lo hi
  have eq : (i:Int) - (box t.pose.piece t.pose.rot).bottom = signed t.pose.y := by
    simp only [i,Int.toNat_of_nonneg lo];omega
  apply Nat.lt_of_lt_of_le bound
  rw [← eq]
  apply peak_ge (i:=i) (f:=fun j => cost t.pose.piece (j-(box t.pose.piece t.pose.rot).bottom))
  · cases a with
    | single g => exact Nat.div_mul_le_self _ _
    | edge => simp only [bucket,i];split <;> omega
  · cases a with
    | single g =>
      have top : i < (bin g t.pose+1)*(skip g t.pose.piece t.pose.rot+1) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
      simp only [bucket];omega
    | edge => simp only [bucket,i] at room ⊢;split <;> omega

private theorem inBin_lt (ft : blocked board t.pose = false)
    (bound : y < cost t.pose.piece (signed t.pose.y)) :
    inBin a cost t y < binSize a cost t.pose.piece t.pose.rot (bucket a t) :=
  pair_lt (column_lt ft) (price_lt a cost ft bound)

private theorem inRotation_lt (ft : blocked board t.pose = false)
    (bound : y < cost t.pose.piece (signed t.pose.y)) :
    inRotation a cost t y < rotationSize a cost t.pose.piece t.pose.rot.val := by
  have rot : (Fin.ofNat t.pose.rot.val : Rotation) = t.pose.rot := Fin.ext (Nat.mod_eq_of_lt t.pose.rot.isLt)
  simp only [rotationSize,rot]
  exact before (bucket_lt a ft) (inBin_lt a cost ft bound)

theorem rowIndex_lt (ft : blocked board t.pose = false)
    (bound : y < cost t.pose.piece (signed t.pose.y)) :
    rowIndex a cost t y < rowTotal a cost t.pose.piece :=
  before t.pose.rot.isLt (inRotation_lt a cost ft bound)

theorem rowIndex_inj (kind : t.pose.piece = u.pose.piece)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (gt : a.support board t) (gu : a.support board u)
    (bt : y < cost t.pose.piece (signed t.pose.y)) (bu : z < cost u.pose.piece (signed u.pose.y))
    (eq : rowIndex a cost t y = rowIndex a cost u z) :
    t.pose = u.pose ∧ (a = .edge → (t.spin = .plain ↔ u.spin = .plain)) ∧ y = z := by
  have r := inRotation_lt a cost ft bt
  unfold rowIndex at eq
  rw [kind] at r eq
  obtain ⟨rot,b⟩ := same_block r (inRotation_lt a cost fu bu) eq
  have same := Fin.ext rot
  have i := inBin_lt a cost ft bt
  simp only [inRotation,kind,same] at i b
  obtain ⟨row,c⟩ := same_block i (inBin_lt a cost fu bu) b
  have j := price_lt a cost ft bt
  simp only [inBin,kind,same,row] at j c
  obtain ⟨col,height⟩ := pair_inj j (price_lt a cost fu bu) c
  obtain ⟨pose,spin⟩ := bucket_inj a kind ft fu gt gu same col row
  exact ⟨pose,spin,height⟩

private def heightCost (k : Kind) (i : Int) := heightWidth (k.origin-i).toNat

def weighted (ground : Bool) (p : Pose) (y : Nat) :=
  rowIndex (.single ground) heightCost ⟨p,.plain,false⟩ y

-- O maximizes the unrestricted sum, T/J/L the grounded sum.
def weightedWidth (ground : Bool) := if ground then 2363997856 else 4792230540

private theorem weighted_capacity (ground : Bool) (k : Kind) :
    rowTotal (.single ground) heightCost k ≤ weightedWidth ground := by
  cases ground <;> cases k <;> decide

theorem weighted_lt (ground : Bool) (free : blocked board p = false)
    (bound : y < heightWidth p.row.toNat) : weighted ground p y < weightedWidth ground :=
  Nat.lt_of_lt_of_le (rowIndex_lt (t:=⟨p,.plain,false⟩) (.single ground) heightCost free bound)
    (weighted_capacity ground p.piece)

theorem weighted_inj (ground : Bool) (kind : p.piece = q.piece)
    (fp : blocked board p = false) (fq : blocked board q = false)
    (gp : ground → grounded board p) (gq : ground → grounded board q)
    (bp : y < heightWidth p.row.toNat) (bq : z < heightWidth q.row.toNat)
    (eq : weighted ground p y = weighted ground q z) : p = q ∧ y = z := by
  obtain ⟨pose,_,height⟩ := rowIndex_inj (t:=⟨p,.plain,false⟩) (u:=⟨q,.plain,false⟩)
    (.single ground) heightCost kind fp fq gp gq bp bq eq
  exact ⟨pose,height⟩

def keyWidth : Nat := 1274*3*2
def keyCode (t : Target) := code {t with pose:=t.pose.square}

private theorem square_free (free : blocked board p = false) : blocked board p.square = false := by
  simp only [blocked,square_cells] at free ⊢;exact free

theorem keyCode_lt (free : blocked board t.pose = false) : keyCode t < keyWidth := by
  have := upper false (square_free free)
  have := (capacity t.pose.square.piece t.pose.square.rot).2 (by simp [Pose.square];intro h;simp [h])
  have := tag_lt t.spin t.held
  simp only [keyCode,code,keyWidth];omega

theorem keyCode_inj (ht : t.pose.piece = owner t.held) (hu : u.pose.piece = owner u.held)
    (ft : blocked board t.pose = false) (fu : blocked board u.pose = false)
    (eq : keyCode t = keyCode u) : t.key = u.key := by
  have same := code_inj (owner:=owner) (t:={t with pose:=t.pose.square}) (u:={u with pose:=u.pose.square})
    ht hu (square_free ft) (square_free fu) eq
  simpa only [Target.key,square_cells] using congrArg Target.key same

theorem length_le (xs : List Target) (owned : ∀ t ∈ xs, t.pose.piece = owner t.held)
    (free : ∀ t ∈ xs, blocked board t.pose = false)
    (distinct : ∀ i j : Fin xs.length, (xs.get i).key = (xs.get j).key → i = j) :
    xs.length ≤ keyWidth := by
  apply length_of_injection xs keyCode (fun t mem => keyCode_lt (free t mem))
  intro i j eq
  have a := List.get_mem xs i.val i.isLt
  have b := List.get_mem xs j.val j.isLt
  exact distinct i j (keyCode_inj (owned _ a) (owned _ b) (free _ a) (free _ b) eq)

end FirstLock.PoseRange
