import Dominance

/- CollisionMap::kick_sources, at one destination row. A bit survives
   precisely when the source fits and every earlier test is blocked.
   Its slot must retain the test number: 5 and 6 can score differently. -/
namespace FirstLock.KickSources

private def place (p : Pose) (r : Rotation) (d : Cell) : Pose :=
  {p.move d.1 d.2 with rot := r}

private def scan (b : Board) (p : Pose) (r : Rotation) (ds : List Cell) (k : Nat) :=
  let probes := (ds.enumFrom k).map fun (i,(x,y)) => (place p r (x,y),i+1)
  probes.find? fun (q,_) => !blocked b q

-- At the selected test, all of the vetoes apply to the same source.
private theorem first (b : Board) (p q : Pose) (r : Rotation) (ds : List Cell) (k n : Nat) :
    scan b p r ds k = some (q,n+1) ↔ k ≤ n ∧ ∃ d, ds.get? (n-k) = some d ∧
      place p r d = q ∧ blocked b q = false ∧
      (ds.take (n-k)).all (fun e => blocked b (place p r e)) := by
  induction ds generalizing k with
  | nil => simp [scan,List.enumFrom]
  | cons d ds ih =>
    have head : scan b p r (d::ds) k =
        if !blocked b (place p r d) then some (place p r d,k+1) else scan b p r ds (k+1) := by
      cases h : blocked b (place p r d) <;> cases d <;> simp [scan,List.enumFrom,List.find?_cons,h]
    rw [head]
    by_cases l : k ≤ n
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
      cases i with
      | zero =>
        have no : scan b p r ds (k+1) ≠ some (q,k+0+1) := fun eq => by
          have := ((ih _).mp eq).1;omega
        cases h : blocked b (place p r d) <;> simp [h,no] <;> rintro eq <;> subst q <;> assumption
      | succ i =>
        rw [Nat.add_sub_cancel_left]
        cases h : blocked b (place p r d) <;>
          simp [h,List.take,ih,l,show k ≠ k+(i+1) by omega,
            show k+1 ≤ k+(i+1) by omega,show k+(i+1)-(k+1)=i by omega]
    · have no : scan b p r ds (k+1) ≠ some (q,n+1) := fun eq => by
        have := ((ih _).mp eq).1;omega
      split <;> simp [l,no,show k ≠ n by omega]

private theorem undo (u : Coord) (d : Int) : coord (signed (coord (signed u+d)) + -d) = u := by
  have val (i : Int) : ((coord i).val : Int) = (i+128)%256 := by
    have pos : 0 ≤ (i+128)%256 := by omega
    have := Int.toNat_of_nonneg pos
    simp only [coord,Fin.ofNat,Nat.mod_eq_of_lt (show ((i+128)%256).toNat < 255+1 by omega)];omega
  apply Fin.ext
  apply Int.ofNat_inj.mp
  change ((coord (((coord ((u.val:Int)-128+d)).val:Int)-128 + -d)).val:Int) = _
  rw [val,val];omega

private def origin (q : Pose) (r : Rotation) (d : Cell) := place q (q.rot-r) (-d.1,-d.2)

private theorem inverse (p q : Pose) (r : Rotation) (d : Cell) :
    place p (p.rot+r) d = q ↔ origin q r d = p := by
  have sub : ∀ x y : Rotation, x+y-y=x := by decide
  have add : ∀ x y : Rotation, x-y+y=x := by decide
  constructor <;> intro eq
  · subst q; simp [origin,place,Pose.move,Pose.make,sub,undo]
  · have rev (u : Coord) (n : Int) : coord (signed (coord (signed u + -n)) + n) = u := by
      simpa using undo u (-n)
    subst p; simp [origin,place,Pose.move,Pose.make,add,rev]

-- Read one row of the inverse column mask. Even for the first kick,
-- a successful in-place rotation vetoes this source.
def lookup (b : Board) (q : Pose) (r : Rotation) (i : Nat) : Option Pose :=
  let ds := kicks q.piece (q.rot-r) q.rot
  match ds.get? i with
  | none => none
  | some d =>
    let p := origin q r d
    if !blocked b p && !blocked b q &&
        (((0,0)::ds).take (i+1)).all (fun e => blocked b (place p q.rot e))
    then some p else none

theorem lookup_eq (b : Board) (p q : Pose) (r : Rotation) (i : Nat) :
    lookup b q r i = some p ↔ blocked b p = false ∧ turn b p r = some (q,i+2) := by
  change _ ↔ _ ∧ scan b p (p.rot+r) ((0,0)::kicks p.piece p.rot (p.rot+r)) 0 = some (q,i+1+1)
  rw [first]
  simp only [Nat.sub_zero,List.get?_cons_succ,Nat.zero_le,true_and,inverse]
  have ang (d : Cell) : (origin q r d).rot+r = q.rot := by
    exact (show ∀ x y : Rotation, x-y+y=x by decide) q.rot r
  have same (d : Cell) : (origin q r d).piece = q.piece := rfl
  have face (d : Cell) : (origin q r d).rot = q.rot-r := rfl
  constructor
  · unfold lookup
    dsimp only
    split
    · intro h;cases h
    · rename_i d chosen
      split
      · rename_i valid
        intro eq
        have := Option.some.inj eq
        subst p
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at valid
        refine ⟨valid.1.1,d,?_,rfl,valid.1.2,?_⟩
        · rw [ang,same,face];exact chosen
        · rw [ang,same,face];exact valid.2
      · intro h;cases h
  · rintro ⟨free,d,chosen,eq,dest,prior⟩
    subst p
    rw [ang,same,face] at chosen prior
    simp only [lookup,chosen,free,dest,prior,Bool.not_false,Bool.and_self,if_true]

-- Three source angles, five positions after the in-place test. Unused
-- tests (including every O kick) contribute zero bits.
def angle (n : Fin 15) : Rotation :=
  match n.val / 5 with
  | 0 => 1
  | 1 => 3
  | _ => 2

private def pack {w : Nat} (live : Fin w → Bool) (ns : List (Fin w)) :=
  ns.foldr (fun n word => if live n then word ||| (1 <<< n.val) else word) (0 : Nat)

private theorem packed {w : Nat} (live : Fin w → Bool) (ns : List (Fin w)) (i : Nat) :
    (pack live ns).testBit i ↔ ∃ n ∈ ns, n.val = i ∧ live n = true := by
  have one (i : Nat) : Nat.testBit 1 i = true ↔ i = 0 := by
    cases i with
    | zero => decide
    | succ i => rw [Nat.testBit_succ];simp
  have atBit (j : Fin w) : ((1:Nat) <<< j.val).testBit i = true ↔ j.val = i := by
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,one,decide_eq_true_eq];omega
  induction ns with
  | nil => simp [pack]
  | cons j ns ih =>
    change (if live j then pack live ns ||| (1 <<< j.val) else pack live ns).testBit i = true ↔ _
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split <;> rename_i h
    · rw [Nat.testBit_or,Bool.or_eq_true,atBit,propext ih,or_comm];simp [h]
    · rw [propext ih];simp [h]

-- Each legal origin (x,y) is stored at bit y+8 of its collision column.
private def column (b : Board) (p : Pose) : BitVec 64 :=
  BitVec.ofNat 64 (pack (fun i => !blocked b {p with y:=coord ((i.val:Int)-8)}) (Space.values 64))

private def shift (xs : BitVec 64) (d : Int) :=
  if 0 ≤ d then xs <<< d.toNat else xs >>> (-d).toNat

private theorem row (b : Board) (p : Pose) (lo : -8 ≤ signed p.y) (hi : signed p.y < 56) :
    (column b p).getLsb (signed p.y+8).toNat = !blocked b p := by
  have pos := Int.toNat_of_nonneg (show 0 ≤ signed p.y+8 by omega)
  have read (n : Fin 64) : (column b p).getLsb n.val =
      !blocked b {p with y:=coord ((n.val:Int)-8)} := by
    apply Bool.eq_iff_iff.mpr
    simp only [column,BitVec.getLsb_ofNat,decide_eq_true n.isLt,Bool.true_and,
      packed,Space.mem_values,true_and,← Fin.ext_iff,exists_eq_left]
  rw [read ⟨_,by omega⟩]
  simp [pos,restore_coord]

private theorem shifted (xs : BitVec 64) (y d : Int) (lo : -8 ≤ y)
    (hi : y < 56) (source : -8 ≤ y-d) :
    (shift xs d).getLsb (y+8).toNat = xs.getLsb (y-d+8).toNat := by
  have dest := Int.toNat_of_nonneg (show 0 ≤ y+8 by omega)
  have src := Int.toNat_of_nonneg (show 0 ≤ y-d+8 by omega)
  unfold shift;split
  · rename_i up
    have := Int.toNat_of_nonneg up
    rw [BitVec.getLsb_shiftLeft,decide_eq_true (by omega),decide_eq_false (by omega)]
    simp [show (y+8).toNat-d.toNat = (y-d+8).toNat by omega]
  · have := Int.toNat_of_nonneg (show 0 ≤ -d by omega)
    rw [BitVec.getLsb_ushiftRight,show (-d).toNat+(y+8).toNat = (y-d+8).toNat by omega]

-- Move every earlier destination column back into source coordinates
-- before removing its legal bits. This includes the in-place test.
private def veto (b : Board) (p : Pose) (r : Rotation) (live : BitVec 64) (e : Cell) :=
  live &&& ~~~(shift (column b (place p r e)) (-e.2))

private theorem surviving (b : Board) (p : Pose) (r : Rotation) (ds : List Cell)
    (lo : -5 ≤ signed p.y) (hi : signed p.y < 41)
    (small : ∀ e ∈ ds, -2 ≤ e.2 ∧ e.2 ≤ 2) (live : BitVec 64) :
    (ds.foldl (veto b p r) live).getLsb (signed p.y+8).toNat =
      (live.getLsb (signed p.y+8).toNat && ds.all fun e => blocked b (place p r e)) := by
  induction ds generalizing live with
  | nil => simp
  | cons d ds ih =>
    have bounds := small d (List.mem_cons_self ..)
    have pos := Int.toNat_of_nonneg (show 0 ≤ signed p.y+8 by omega)
    have same : signed (place p r d).y = signed p.y+d.2 :=
      signed_coord _ (by omega) (by omega)
    rw [List.foldl_cons, ih (fun e h => small e (List.mem_cons.mpr (.inr h))), List.all_cons]
    rw [veto,BitVec.getLsb_and,BitVec.getLsb_not,decide_eq_true (by omega),
      shifted _ _ _ (by omega) (by omega) (by omega),Int.sub_neg,← same,
      row _ _ (by omega) (by omega)]
    simp [Bool.and_assoc]

def rowHit (b : Board) (q : Pose) (r : Rotation) (i : Nat) : Bool :=
  let ds := kicks q.piece (q.rot-r) q.rot
  match ds.get? i with
  | none => false
  | some d =>
    let p := origin q r d
    let live := (((0,0)::ds).take (i+1)).foldl (veto b p q.rot) (column b p)
    (shift live d.2).getLsb (signed q.y+8).toNat

theorem rowHit_eq (b : Board) (q : Pose) (free : blocked b q = false) (r : Rotation) (i : Nat) :
    rowHit b q r i = (lookup b q r i).isSome := by
  have bounds : ∀ k : Kind, ∀ a c : Rotation, (kicks k a c).all fun e => decide (-2 ≤ e.2 ∧ e.2 ≤ 2) := by
    intro k;cases k <;> decide
  let ds := kicks q.piece (q.rot-r) q.rot
  have small (e : Cell) (he : e ∈ ds) : -2 ≤ e.2 ∧ e.2 ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp (bounds _ _ _) e he)
  have prior (e : Cell) (he : e ∈ (((0,0)::ds).take (i+1))) : -2 ≤ e.2 ∧ e.2 ≤ 2 := by
    have mem := List.mem_append_of_mem_left (((0,0)::ds).drop (i+1)) he
    rw [List.take_append_drop] at mem
    rcases List.mem_cons.mp mem with rfl|h
    · decide
    · exact small e h
  unfold rowHit lookup
  dsimp only
  cases h : ds.get? i with
  | none => rfl
  | some d =>
    obtain ⟨limit,eq⟩ := List.get?_eq_some.mp h
    have bound := small d (eq ▸ List.get_mem ds i limit)
    obtain ⟨lo,hi⟩ := Dominance.clear_y b q free
    have same : signed (origin q r d).y = signed q.y-d.2 := by
      rw [Int.sub_eq_add_neg];exact signed_coord _ (by omega) (by omega)
    dsimp only
    rw [shifted _ _ _ (by omega) (by omega) (by omega),← same,
      surviving _ _ _ _ (by omega) (by omega) prior,row _ _ (by omega) (by omega),free]
    simp only [Bool.not_false,Bool.and_true]
    exact (show ∀ (v : Bool) (p : Pose), v = (if v then some p else none).isSome from
      fun v p => by cases v <;> rfl) _ _

def mask (b : Board) (q : Pose) : BitVec 16 :=
  BitVec.ofNat 16 (pack (fun n => rowHit b q (angle n) (n.val%5)) (Space.values 15))

theorem spare (b : Board) (q : Pose) : (mask b q).getLsb 15 = false := by
  rw [← Bool.not_eq_true]
  simp only [mask,BitVec.getLsb_ofNat,Bool.and_eq_true,packed]
  rintro ⟨_,n,_,eq,_⟩;omega

theorem hit (b : Board) (q : Pose) (free : blocked b q = false) (n : Fin 15) :
    (mask b q).getLsb n.val ↔
      ∃ p, blocked b p = false ∧ turn b p (angle n) = some (q,n.val%5+2) := by
  simp only [mask,BitVec.getLsb_ofNat,decide_eq_true (show n.val < 16 by omega),Bool.true_and,
    packed,Space.mem_values,true_and,← Fin.ext_iff,exists_eq_left,rowHit_eq b q free,
    Option.isSome_iff_exists,lookup_eq]

def decode (b : Board) (q : Pose) (n : Fin 15) : Option Pose :=
  if (mask b q).getLsb n.val then
    ((kicks q.piece (q.rot-angle n) q.rot).get? (n.val%5)).map (origin q (angle n))
  else none

theorem decode_eq (b : Board) (q : Pose) (free : blocked b q = false) (n : Fin 15) :
    decode b q n = lookup b q (angle n) (n.val%5) := by
  have bit : (mask b q).getLsb n.val = (lookup b q (angle n) (n.val%5)).isSome := by
    apply Bool.eq_iff_iff.mpr
    simp only [hit b q free,Option.isSome_iff_exists,lookup_eq]
  have take (p : Pose) (v : Bool) :
      (if (if v then some p else none).isSome then some p else none) =
        (if v then some p else none) := by cases v <;> rfl
  rw [decode,bit]
  cases h : (kicks q.piece (q.rot-angle n) q.rot).get? (n.val%5) with
  | none => simp [lookup,h]
  | some d => simp only [lookup,h];exact take _ _

theorem exact_sources (b : Board) (p q : Pose) (free : blocked b q = false)
    (r : Rotation) (key : r ≠ 0) (i : Nat) :
    (∃ n : Fin 15, angle n = r ∧ n.val%5 = i ∧ decode b q n = some p) ↔
      blocked b p = false ∧ turn b p r = some (q,i+2) := by
  simp only [decode_eq b q free,lookup_eq]
  constructor
  · rintro ⟨n,rfl,rfl,h⟩;exact h
  · intro h
    have width : ∀ k : Kind, ∀ a c : Rotation, (kicks k a c).length ≤ 5 := by
      intro k;cases k <;> decide
    have small : i < 5 := by
      have chosen := (lookup_eq b p q r i).mpr h
      by_cases small : i < 5
      · exact small
      · have miss := List.get?_eq_none.mpr (Nat.le_trans (width q.piece (q.rot-r) q.rot) (Nat.le_of_not_gt small))
        simp [lookup,miss] at chosen
    let slot (a : Rotation) (j : Fin 5) : Fin 15 :=
      Fin.ofNat ((if a = 1 then 0 else if a = 3 then 5 else 10) + j.val)
    have slots : ∀ a : Rotation, a ≠ 0 → ∀ j : Fin 5,
        angle (slot a j) = a ∧ (slot a j).val%5 = j.val := by dsimp only [slot];decide
    obtain ⟨ang,num⟩ := slots r key ⟨i,small⟩
    exact ⟨_,ang,num,by rw [ang,num];exact h⟩

end FirstLock.KickSources
