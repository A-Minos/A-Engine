import Layer

/- Pose-only labels in the optimistic envelope. A table is local to one
   branch: check its actual start (including Hold/Clutch), never assume
   that the nominal spawn or its replacement has room to move. -/
namespace FirstLock.Layer
open Spatial TurnTravel Timed

def boxed (w : World) (p : Pose) := grounded w.board p && blocked w.board (p.move (-1) 0) &&
  blocked w.board (p.move 1 0) && blocked w.board (p.move 0 1)

def tag (w : World) (p : Pose) := if boxed w p then Spin.mini else Spin.plain

structure Tagged (w : World) (kind : Kind) (held : Bool) (z : Target) : Prop where
  piece : z.pose.piece = kind
  branch : z.held = held
  legal : blocked w.board z.pose = false
  spin : z.spin = tag w z.pose

variable {w : World} {kind : Kind} {held : Bool} {z : Target}

private theorem undo (p : Pose) (x y : Int) : (p.move x y).move (-x) (-y) = p := by
  have raw (x : Int) : signed (coord x) = (x+128)%256-128 := by
    have lo : 0 ≤ (x+128)%256 := Int.emod_nonneg _ (by decide)
    have cast := Int.toNat_of_nonneg lo
    simp only [coord,signed,Fin.ofNat,Nat.mod_eq_of_lt (show ((x+128)%256).toNat < 255+1 by omega)]
    exact congrArg (fun i : Int => i-128) cast
  have back (a : Coord) (d : Int) : coord (signed (coord (signed a+d)) + -d) = a := by
    rw [raw]
    conv => rhs;rw [← restore_coord a]
    unfold coord
    have eq : ((signed a+d+128)%256-128 + -d+128)%256 = (signed a+128)%256 := by omega
    rw [eq]
  simp only [Pose.move,Pose.make,back]

private theorem verdict_tag (p : Pose) (other : p.piece ≠ .t) (test : Nat) :
    verdict w.board p test = tag w p := by
  have notT := (beq_eq_false_iff_ne ..).mpr other
  cases g : grounded w.board p <;> simp [verdict,notT,tag,boxed,g]

private theorem Tagged.twist (h : Tagged w kind held z) (other : kind ≠ .t) (r : Rotation) :
    Tagged w kind held (Spatial.twist w z r) := by
  unfold Spatial.twist;split
  · exact h
  · rename_i p test ok
    have piece := (kind_turn _ _ _ _ _ ok).trans h.piece
    refine ⟨piece,h.branch,?_,verdict_tag p (by rwa [piece]) test⟩
    change blocked w.board p = false
    simp only [turn] at ok
    generalize List.map _ _ = xs at ok
    induction xs with
    | nil => cases ok
    | cons a _ ih =>
      rw [List.find?_cons] at ok;split at ok
      · rename_i yes;cases ok;simpa using yes
      · exact ih ok

-- A shift or a row crossing erases Spin but leaves its predecessor
-- unblocked in the reverse direction. Turns need no predecessor test:
-- the SRS verdict itself agrees, independently of the selected kick.
private theorem Tagged.step (h : Tagged w kind held z) (other : kind ≠ .t)
    (k : Key) (same : k ≠ .hold) : Tagged w kind held (edge w z k) := by
  have free := h.legal
  cases k with
  | hold => contradiction
  | drop => exact h
  | cw | ccw | half => exact h.twist other _
  | left | right | soft =>
    simp only [edge,side,grounded];split
    · exact h
    · rename_i open'
      refine ⟨h.piece,h.branch,Bool.not_eq_true _ |>.mp open',?_⟩
      have l : (z.pose.move (-1) 0).move 1 0 = z.pose := undo _ (-1) 0
      have r : (z.pose.move 1 0).move (-1) 0 = z.pose := undo _ 1 0
      have u : (z.pose.move 0 (-1)).move 0 1 = z.pose := undo _ 0 (-1)
      simp [tag,boxed,l,r,u,free]

theorem tagged (other : z.pose.piece ≠ .t) (plain : z.spin = .plain)
    (free : blocked w.board z.pose = false) (mobile : boxed w z.pose = false)
    (keys : List Key) (branch : Key.hold ∉ keys) :
    Tagged w z.pose.piece z.held (keys.foldl (edge w) z) := by
  suffices ∀ q, Tagged w z.pose.piece z.held q →
      Tagged w z.pose.piece z.held (keys.foldl (edge w) q) from
    this z ⟨rfl,rfl,free,by simp [plain,tag,mobile]⟩
  induction keys with
  | nil => exact fun _ h => h
  | cons k _ ih =>
    intro q h
    simp only [List.mem_cons,not_or] at branch
    exact ih branch.2 _ (h.step other k (Ne.symm branch.1))

-- A whole-column slam, including one immediately after Hold or shift.
theorem Tagged.rows (h : Tagged w kind held z) (other : kind ≠ .t) (fuel n : Nat)
    (fits : n ≤ clearance w fuel z.pose) : Tagged w kind held (row z n) := by
  induction fuel generalizing z n with
  | zero => rw [clearance] at fits;rw [show n = 0 by omega];exact h
  | succ fuel ih =>
    cases n with
    | zero => exact h
    | succ n =>
      rw [clearance] at fits
      split at fits
      · omega
      · rename_i air
        have down := h.step other .soft (by decide)
        rw [edge,if_neg air] at down
        exact ih (z:=below z) down n (Nat.le_of_succ_le_succ fits)

-- Compressed air seeds check the row above explicitly.
theorem air (p : Pose) (other : p.piece ≠ .t) (held : Bool)
    (free : blocked w.board p = false) (above : blocked w.board (p.move 0 1) = false)
    (n : Nat) (fits : n ≤ clearance w 41 p) :
    Tagged w p.piece held (row ⟨p,.plain,held⟩ n) :=
  Tagged.rows (z:=⟨p,.plain,held⟩) (w:=w) ⟨rfl,rfl,free,by simp [tag,boxed,above]⟩ other 41 n fits

theorem pose_unique {q : Target} (a : Tagged w kind held z) (b : Tagged w kind held q)
    (same : z.pose = q.pose) : z = q := by
  have spin := a.spin.trans ((congrArg (tag w) same).trans b.spin.symm)
  have branch := a.branch.trans b.branch.symm
  cases z;cases q;exact Target.mk.injEq .. |>.mpr ⟨same,spin,branch⟩

-- A hard drop keeps its incoming verdict. If it moves at all the
-- launch was mobile, and every crossed row has a free cell above.
theorem Tagged.landing (h : Tagged w kind held z) (other : kind ≠ .t) :
    Tagged w kind held (bottom w z) := by
  suffices ∀ n, Tagged w kind held {z with pose:=ray w.board n z.pose} from this 41
  intro n
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [ray]
    cases floor : grounded w.board z.pose
    · have plain : z.spin = .plain := by rw [h.spin];simp [tag,boxed,floor]
      have next := ih (h.step other .soft (by decide))
      simpa only [edge,floor,Bool.false_eq_true,if_false,plain] using next
    · exact h

-- Collision of an adjacent pose is a test on the translated four cells.
-- Their order and the choice of bounding-box origin do not affect it.
private theorem shifted_cells (p : Pose) (free : blocked w.board p = false)
    (dx dy : Int) (x : -1 ≤ dx ∧ dx ≤ 1) (y : -1 ≤ dy ∧ dy ≤ 1) :
    (p.move dx dy).cells = p.cells.map (fun c => (c.1 + dx, c.2 + dy)) := by
  have cell (k : Kind) : ∀ r : Rotation, k.shape.any fun c =>
      decide (0 ≤ (orient k r c.1 c.2).1 ∧ (orient k r c.1 c.2).1 ≤ 3) := by
    cases k <;> decide
  obtain ⟨⟨u,v⟩,mem,range⟩ := List.any_eq_true.mp (cell p.piece p.rot)
  let a := (orient p.piece p.rot u v).1
  have bound : 0 ≤ a ∧ a ≤ 3 := of_decide_eq_true range
  have inside : ¬(signed p.x + a < 0 ∨ signed p.x + a ≥ 10) := by
    intro outside
    have bad : blocked w.board p := by
      apply List.any_eq_true.mpr
      refine ⟨_,List.mem_map_of_mem _ mem,?_⟩
      simp only [occupied,Bool.or_eq_true,decide_eq_true_eq]
      exact .inr (.inl (.inl outside))
    rw [free] at bad;cases bad
  have vertical := Dominance.clear_y w.board p free
  have sx := signed_coord (signed p.x+dx) (by omega) (by omega)
  have sy := signed_coord (signed p.y+dy) (by omega) (by omega)
  simp only [Pose.move,Pose.make,Pose.cells,List.map_map,sx,sy]
  congr 1
  funext c
  cases c
  simp only [Function.comp_apply,Int.add_right_comm]

-- In the pose-only queue the first projection of a cell set fixes its
-- verdict, even when another orientation reaches the same cells later.
theorem cells_spin {q : Target} (a : Tagged w kind held z) (b : Tagged w kind held q)
    (other : kind ≠ .t)
    (same : ∀ c, c ∈ (bottom w z).pose.cells ↔ c ∈ (bottom w q).pose.cells) :
    z.spin = q.spin := by
  have za := a.landing other
  have qb := b.landing other
  have near (i j : Int) (x : -1 ≤ i ∧ i ≤ 1) (y : -1 ≤ j ∧ j ≤ 1) :
      blocked w.board ((bottom w z).pose.move i j) =
        blocked w.board ((bottom w q).pose.move i j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [blocked,shifted_cells _ za.legal i j x y,shifted_cells _ qb.legal i j x y,
      List.any_eq_true,List.mem_map,same]
  change (bottom w z).spin = (bottom w q).spin
  rw [za.spin,qb.spin]
  simp only [tag,boxed,grounded,near 0 (-1) (by decide) (by decide),
    near (-1) 0 (by decide) (by decide),near 1 0 (by decide) (by decide),
    near 0 1 (by decide) (by decide)]

private theorem first_test (p : Pose) (r : Rotation)
    (free : blocked w.board {p with rot:=p.rot+r} = false) :
    turn w.board p r = some ({p with rot:=p.rot+r},1) := by
  have zero : p.move 0 0 = p := by simp [Pose.move,Pose.make,restore_coord]
  simp only [turn,List.enum,List.enumFrom,List.map,zero,List.find?_cons,free,Bool.not_false]

-- With CHECK_LOCK off the only insertion test is strict phase gain.
-- The source passed that test, so an unseen zero cannot cause a skip.
-- The destination may be open or stamped by an earlier layer.
theorem in_place (p : Pose) (r : Rotation) (other : p.piece ≠ .t) (phase old best : Nat)
    (admitted : old < phase) (seen : phase ≤ best) (spin : Spin)
    (slot : 0 < best → Tagged w p.piece held ⟨{p with rot:=p.rot+r},spin,held⟩) :
    ∃ dest test, turn w.board p r = some (dest,test) ∧ test = 1 ∧ verdict w.board dest test = spin ∧
      ¬best < (if test > 1 then max phase 100000 else phase) := by
  have h := slot (by omega)
  have eq := verdict_tag (w:=w) {p with rot:=p.rot+r} other 1
  exact ⟨_,1,first_test p r h.legal,rfl,eq.trans h.spin.symm,by simp;omega⟩

-- Only for the envelope, where rotations carry no charge or delay
-- counters. Removing these presses from a physical tape is NOT valid.
def keep : Key → Bool
  | .cw | .ccw | .half => false
  | _ => true

private def face (q : Target) := {q with pose:=q.pose.square}

private theorem hit (w : World) (p : Pose) : blocked w.board p.square = blocked w.board p := by
  simp only [blocked,square_cells]

private theorem face_side (w : World) (q : Target) (dx : Int) :
    face (side w q dx) = side w (face q) dx := by
  have eq : blocked w.board ((face q).pose.move dx 0) = blocked w.board (q.pose.move dx 0) :=
    hit w (q.pose.move dx 0)
  simp only [side,eq];split <;> rfl

private theorem face_twist (h : Tagged w .o held z) (r : Rotation) :
    face (twist w z r) = face z := by
  let p := {z.pose with rot:=z.pose.rot+r}
  have same : p.square = z.pose.square := by simp [p,Pose.square,h.piece]
  have free : blocked w.board p = false := by rw [← hit w p,same,hit,h.legal]
  have eq (v : Pose) : tag w v.square = tag w v := by
    have cell (x y : Int) : blocked w.board (v.square.move x y) = blocked w.board (v.move x y) :=
      hit w (v.move x y)
    simp only [tag,boxed,grounded,cell]
  have spin : verdict w.board p 1 = z.spin := by
    rw [verdict_tag p (by change z.pose.piece ≠ .t;rw [h.piece];decide),h.spin,← eq p,same,eq]
  rw [twist,first_test z.pose r free]
  change (⟨p.square,verdict w.board p 1,z.held⟩ : Target) = face z
  rw [same,spin];rfl

private theorem filter_turns (h : Tagged w .o held z) (keys : List Key) (branch : Key.hold ∉ keys) :
    face (keys.foldl (edge w) z) = (keys.filter keep).foldl (edge w) (face z) := by
  induction keys generalizing z with
  | nil => rfl
  | cons k _ ih =>
    simp only [List.mem_cons,not_or] at branch
    rw [List.foldl_cons,ih (h.step (by decide) k (Ne.symm branch.1)) branch.2,List.filter_cons]
    cases k with
    | hold => exact False.elim (branch.1 rfl)
    | drop => rfl
    | left | right => rw [edge,face_side];rfl
    | cw | ccw | half => rw [edge,face_twist h];rfl
    | soft =>
      have eq : grounded w.board (face z).pose = grounded w.board z.pose :=
        hit w (z.pose.move 0 (-1))
      simp only [keep,if_true,List.foldl_cons,edge,eq];split <;> rfl

private theorem face_key (w : World) (q : Target) : (bottom w (face q)).key = (bottom w q).key := by
  have land (n : Nat) (p : Pose) : ray w.board n p.square = (ray w.board n p).square := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have eq : grounded w.board p.square = grounded w.board p := hit w (p.move 0 (-1))
      rw [ray,eq,ray];split
      · rfl
      · exact ih (p.move 0 (-1))
  simp only [bottom,face,Target.key,land,square_cells];rfl

theorem o_envelope (h : Tagged w .o held z) (keys : List Key) (branch : Key.hold ∉ keys) :
    (bottom w (keys.foldl (edge w) z)).key =
    (bottom w ((keys.filter keep).foldl (edge w) z)).key := by
  have noHold : Key.hold ∉ keys.filter keep := fun bad => branch (List.mem_filter.mp bad).1
  have once : (keys.filter keep).filter keep = keys.filter keep := by
    clear branch noHold
    induction keys with
    | nil => rfl
    | cons k _ ih => cases pick : keep k <;> simp [List.filter_cons,pick,ih]
  rw [← face_key,← face_key w ((keys.filter keep).foldl (edge w) z),
    filter_turns h keys branch,filter_turns h _ noHold,once]

end FirstLock.Layer
