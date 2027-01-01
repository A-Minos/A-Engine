import JointRange

/- Count distinct targets, not physical states. A live trajectory gives a
   spin history. The reverse graph instead has a local insertion rule;
   its extra poses need not have a physical trajectory. A supported menu
   below has neither requirement, but needs support at every goal. -/
namespace FirstLock.SpinRange
open Space PoseRange

variable {g : World} {s : State} {t u : Target}

-- A supported mark borrows the blocked slot immediately below it.
-- Each shaft pays for one extra floor slot, not the whole board height.
private def maxRoom := 1368+36
private def room (k : Kind) := if k = .t then 1274+34 else maxRoom
private def rank (t : Target) := rowIndex .edge (fun _ _ => 1) t 0

private theorem rank_lt (free : blocked g.board t.pose = false) : rank t < room t.pose.piece := by
  apply Nat.lt_of_lt_of_le (rowIndex_lt (t:=t) .edge (fun _ _ => 1) free (by decide : 0 < 1))
  cases t.pose.piece <;> decide

private structure Regular (g : World) (t : Target) : Prop where
  support : t.spin ≠ .plain → grounded g.board t.pose
  full : t.spin = .full → t.pose.piece = .t

-- A second verdict at a marked pose needs its own lane only for T.
private def branchWidth := room .t + placements true
private def normal (t : Target) :=
  if t.spin = .full then room t.pose.piece + index true t.pose else rank t

private theorem normal_lt (free : blocked g.board t.pose = false) (h : Regular g t) :
    normal t < if t.pose.piece = .t then branchWidth else maxRoom := by
  unfold normal;split
  · rename_i full
    rw [h.full full]
    exact Nat.add_lt_add_left (index_lt true free) (room .t)
  · apply Nat.lt_of_lt_of_le (rank_lt (g:=g) free)
    unfold room;split <;> decide

private theorem normal_inj (kind : t.pose.piece = u.pose.piece) (held : t.held = u.held)
    (ft : blocked g.board t.pose = false) (fu : blocked g.board u.pose = false)
    (a : Regular g t) (b : Regular g u) (eq : normal t = normal u) : t = u := by
  have lt := rank_lt (g:=g) (t:=t) ft
  have rt := rank_lt (g:=g) (t:=u) fu
  simp only [normal,kind] at lt eq
  split at eq <;> split at eq
  · rename_i full other
    have same := index_inj true kind ft fu (fun _ => a.support (by rw [full];decide))
      (fun _ => b.support (by rw [other];decide)) (Nat.add_left_cancel eq)
    cases t;cases u;exact Target.mk.injEq .. |>.mpr ⟨same,full.trans other.symm,held⟩
  · omega
  · omega
  · rename_i left right
    obtain ⟨pose,plain,_⟩ := rowIndex_inj .edge (fun _ _ => 1) kind ft fu a.support b.support
      (by decide : 0 < 1) (by decide : 0 < 1) eq
    have spin (i j : Spin) : i ≠ .full → j ≠ .full → (i = .plain ↔ j = .plain) → i = j := by
      cases i <;> cases j <;> decide
    cases t;cases u;exact Target.mk.injEq .. |>.mpr ⟨pose,spin _ _ left right (plain rfl),held⟩

-- A hard drop keeps the inherited mark, even when it changes rows.
-- For non-T pieces the spare space covers the entire original column,
-- including Body::key's canonical O. For T, use the supported Full lane.
abbrev InColumn (s : State) (t : Target) :=
  t.pose.piece ≠ .t ∧ t.pose.x = s.body.pose.x ∧ t.spin = s.body.spin

private def height (t : Target) := (signed t.pose.y + 2).toNat
private def branch (s : State) (t : Target) :=
  if InColumn s t then maxRoom + (t.pose.rot.val * 40 + height t) else normal t

private theorem heightRange (free : blocked g.board t.pose = false) :
    height t < 40 ∧ (height t : Int) = signed t.pose.y + 2 := by
  have := clear_y (w:=g) free
  have := Int.toNat_of_nonneg (show 0 ≤ signed t.pose.y + 2 by omega)
  unfold height;omega

private structure Admitted (g : World) (s : State) (t : Target) : Prop where
  owned : t.pose.piece = Reach.owner g s t.held
  free : blocked g.board t.pose = false
  spin : t ≠ s.target → ¬InColumn s t → Regular g t

private theorem branch_lt (a : Admitted g s t) (new : t ≠ s.target) : branch s t < branchWidth := by
  unfold branch;split
  · have bound := pair_lt t.pose.rot.isLt (heightRange (g:=g) (t:=t) a.free).1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound maxRoom) (by decide)
  · apply Nat.lt_of_lt_of_le (normal_lt a.free (a.spin new ‹_›))
    split <;> decide

private theorem branch_inj (a : Admitted g s t) (b : Admitted g s u)
    (x : t ≠ s.target) (y : u ≠ s.target) (held : t.held = u.held)
    (eq : branch s t = branch s u) : t = u := by
  have kind : t.pose.piece = u.pose.piece := by rw [a.owned,b.owned,held]
  unfold branch at eq;split at eq <;> split at eq
  · rename_i p q
    obtain ⟨ht,yt⟩ := heightRange (g:=g) (t:=t) a.free
    obtain ⟨hu,yu⟩ := heightRange (g:=g) (t:=u) b.free
    obtain ⟨r,z⟩ := pair_inj ht hu (Nat.add_left_cancel eq)
    have vertical : t.pose.y = u.pose.y := by
      have same : signed t.pose.y = signed u.pose.y := by omega
      rw [← restore_coord t.pose.y,same,restore_coord]
    have pose : t.pose = u.pose := (Pose.mk.injEq ..).mpr
      ⟨kind,p.2.1.trans q.2.1.symm,vertical,Fin.ext r⟩
    cases t;cases u;exact Target.mk.injEq .. |>.mpr ⟨pose,p.2.2.trans q.2.2.symm,held⟩
  · rename_i p q
    have lt := normal_lt b.free (b.spin y q)
    rw [← kind,if_neg p.1] at lt;omega
  · rename_i p q
    have lt := normal_lt a.free (a.spin x p)
    rw [kind,if_neg q.1] at lt;omega
  · exact normal_inj kind held a.free b.free (a.spin x ‹_›) (b.spin y ‹_›) eq

-- One inherited target, not one per Hold branch.
def width := 2 * branchWidth + 1

private theorem held_lt : ∀ h : Bool, h.toNat < 2 := by decide
private theorem held_inj : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide

private def code (s : State) (t : Target) :=
  if t = s.target then 0 else (t.held.toNat * branchWidth + branch s t).succ

private theorem count (xs : List Target) (ok : ∀ t ∈ xs, Admitted g s t)
    (distinct : ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j) : xs.length ≤ width := by
  apply length_of_injection xs (code s)
  · intro t mem
    unfold code;split
    · decide
    · exact Nat.succ_lt_succ (pair_lt (held_lt t.held) (branch_lt (ok t mem) ‹_›))
  · intro i j eq
    have a := ok _ (List.get_mem xs i.val i.isLt)
    have b := ok _ (List.get_mem xs j.val j.isLt)
    apply distinct
    unfold code at eq;split at eq <;> split at eq
    · rename_i x y;exact x.trans y.symm
    · cases eq
    · cases eq
    · rename_i x y
      obtain ⟨held,same⟩ := pair_inj (branch_lt a x) (branch_lt b y) (Nat.succ.inj eq)
      exact branch_inj a b x y (held_inj _ _ held) same

-- No assumption about row support at the restored root. Paths can end
-- at different times or after an arbitrary number of same-cut actions.
theorem length_le (h : Lifetime.Source g s) (xs : List Target)
    (live : ∀ t ∈ xs, ∃ q, Capacity.Reachable g s q ∧ q.target = t)
    (distinct : ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j) : xs.length ≤ width := by
  apply count (s:=s) (g:=g) xs _ distinct
  intro t mem
  obtain ⟨q,⟨on,path,rfl⟩,rfl⟩ := live t mem
  have trace := Reach.trace h.valid path
  have spin := ContactHistory.trace h path on
  refine ⟨trace.owned,trace.valid.free,fun new _ => ⟨fun mark => ?_,fun full => ?_⟩⟩
  · apply Bool.not_eq_false _ |>.mp
    intro air
    exact mark ((spin.airSpin air).resolve_right new)
  · exact Classical.byContradiction fun other => new (spin.full other full)

-- An insertion may inherit the root, erase spin (shift, Hold, slam or
-- ray), or take the actual verdict of a turn. This covers both the
-- ordinary and the lowered kick table, without requiring path legality.
def Generated (g : World) (s : State) (t : Target) :=
  t = s.target ∨ t = s.square.target ∨ t.spin = .plain ∨
  ∃ test, t.spin = verdict g.board t.pose test

-- Local test on a goal representative, before sorting the four cells.
-- Plain goals require no support. The other cases include an unchanged
-- irregular root and every projected landing carrying its original spin.
def Candidate (g : World) (s : State) (t : Target) :=
  t = s.target ∨ t.spin = .plain ∨ InColumn s t ∨
    grounded g.board t.pose ∧ (t.spin = .full → t.pose.piece = .t)

theorem Generated.candidate (h : Generated g s t) : Candidate g s t := by
  rcases h with seed|square|plain|⟨test,spin⟩
  · exact .inl seed
  · rw [square]
    by_cases o : s.body.pose.piece = .o
    · exact .inr (.inr (.inl ⟨by change s.body.pose.piece ≠ .t;rw [o];decide,rfl,rfl⟩))
    · exact .inl (by simp [State.square,Body.square,Pose.square,o])
  · exact .inr (.inl plain)
  · cases air : grounded g.board t.pose
    · exact .inr (.inl (spin.trans (by simp [verdict,air])))
    refine .inr (.inr (.inr ⟨air,fun full => ?_⟩))
    apply Classical.byContradiction
    intro notT
    have bad := full.symm.trans spin
    simp [verdict,notT] at bad
    repeat' first | contradiction | split at bad

private theorem admitted (owned : t.pose.piece = Reach.owner g s t.held)
    (free : blocked g.board t.pose = false) (h : Candidate g s t) : Admitted g s t := by
  refine ⟨owned,free,fun new other => ?_⟩
  rcases h with seed|plain|column|⟨floor,full⟩
  · contradiction
  · exact ⟨fun mark => False.elim (mark plain),fun full => by cases full.symm.trans plain⟩
  · contradiction
  · exact ⟨fun _ => floor,full⟩

theorem graph_length_le (xs : List Target)
    (owned : ∀ t ∈ xs, t.pose.piece = Reach.owner g s t.held)
    (free : ∀ t ∈ xs, blocked g.board t.pose = false)
    (generated : ∀ t ∈ xs, Generated g s t)
    (distinct : ∀ i j : Fin xs.length, xs.get i = xs.get j → i = j) : xs.length ≤ width :=
  count xs (fun t m => admitted (owned t m) (free t m) (generated t m).candidate) distinct

theorem candidate_length_le (xs : List Target)
    (owned : ∀ t ∈ xs, t.pose.piece = Reach.owner g s t.held)
    (free : ∀ t ∈ xs, blocked g.board t.pose = false)
    (source : ∀ t ∈ xs, Candidate g s t)
    (distinct : ∀ i j : Fin xs.length, (xs.get i).key = (xs.get j).key → i = j) :
    xs.length ≤ width :=
  count xs (fun t m => admitted (owned t m) (free t m) (source t m))
    (fun i j eq => distinct i j (congrArg Target.key eq))

-- A geometric projection always lands on support. An irregular physical
-- slam only has this guarantee *after* its first successful probe.
private theorem landing {p : Pose} (free : blocked g.board p = false) (n : Nat)
    (enough : 40 ≤ p.row + n) :
    let q := Spatial.ray g.board n p
    q.piece = p.piece ∧ q.x = p.x ∧ grounded g.board q := by
  induction n generalizing p with
  | zero => have := clear_row free;omega
  | succ n ih =>
    rw [Spatial.ray];split
    · exact ⟨rfl,rfl,‹_›⟩
    · rename_i air
      have down := (row_below p (by have := clear_y (w:=g) free;omega)).1
      have step : blocked g.board (p.move 0 (-1)) = false := Bool.eq_false_iff.mpr air
      simpa only [Pose.move,Pose.make,Int.add_zero,restore_coord] using ih step (by omega)

private theorem Candidate.landed (h : Candidate g s t) (kind : u.pose.piece = t.pose.piece)
    (x : u.pose.x = t.pose.x) (spin : u.spin = t.spin) (floor : grounded g.board u.pose) :
    Candidate g s u := by
  by_cases full : u.spin = .full ∧ u.pose.piece ≠ .t
  · right;right;left
    rcases h with seed|plain|column|⟨_,onlyT⟩
    · rw [seed] at x spin;exact ⟨full.2,x,spin⟩
    · cases full.1.symm.trans (spin.trans plain)
    · exact ⟨full.2,x.trans column.2.1,spin.trans column.2.2⟩
    · exact False.elim (full.2 (kind.trans (onlyT (spin.symm.trans full.1))))
  · exact .inr (.inr (.inr ⟨floor,fun eq => Classical.byContradiction fun no => full ⟨eq,no⟩⟩))

theorem Candidate.bottom (h : Candidate g s t) (free : blocked g.board t.pose = false) :
    Candidate g s (Spatial.bottom g t) := by
  obtain ⟨kind,x,floor⟩ := landing (g:=g) free 41 (by have := clear_row free;omega)
  exact h.landed kind x rfl floor

variable {q : State} {b c : Body}

private theorem fall {d : Scalar} (hit : fallStep g b d = some c) :
    c.pose.x = b.pose.x ∧ c.spin = b.spin ∧ (c.pose.y = b.pose.y → c.pose = b.pose) := by
  simp only [fallStep,fallMotion] at hit
  generalize (if (b.y+1).isInt then b.y+1-Scalar.frac 2 1000000 else b.y+1) = probe at hit
  generalize Scalar.advanceY b.y d = y at hit
  split at hit
  · cases hit
  · simp only [Option.map,Option.some.injEq] at hit
    subst c
    unfold Body.recordFall;split <;> refine ⟨rfl,rfl,?_⟩ <;>
      simp only [Pose.project] <;> intro eq <;> rw [eq]

private theorem Candidate.locked (h : Candidate g s q.target) (v : Reach.Valid g q.body) :
    Candidate g s (lock g q).target := by
  unfold lock
  rw [slam];split
  · exact h
  · rename_i c hit
    obtain ⟨active,kind⟩ := Reach.enter v (by decide) (by decide) hit
    obtain ⟨side,spin,_⟩ := fall hit
    obtain ⟨ray,tag⟩ := Agenda.ray g c active 40
    obtain ⟨piece,x,floor⟩ := landing (g:=g) active.1 40 (by have := clear_row active.1;omega)
    apply h.landed
    · exact (congrArg Pose.piece ray).trans (piece.trans kind)
    · exact (congrArg Pose.x ray).trans (x.trans side)
    · exact tag.trans spin
    · change grounded g.board (slam g 40 c).pose;rw [ray];exact floor

-- During a gravity segment a row crossing erases spin, whereas the
-- final locking slam preserves it. A failed first probe may lock in air.
private theorem Candidate.descended (h : Candidate g s q.target) (v : Reach.Valid g q.body)
    (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Candidate g s (descend g dt force n d q).target := by
  induction n generalizing q d with
  | zero => exact h
  | succ n ih =>
    rw [descend];split
    · exact h
    · rename_i pos
      let step := if d < 1 then d else 1
      have small : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
        · decide
      dsimp only
      cases hit : fallStep g q.body step with
      | none =>
        dsimp only;split
        · let next := {q with body:={q.body with locking:=q.body.locking+dt}}
          exact Candidate.locked (q:=next) h ⟨v.free,v.band,v.fresh⟩
        · exact h
      | some c =>
        obtain ⟨_,_,inside,free,_⟩ := Reach.normalized v.band small.1 small.2 hit
        have valid := Reach.restored (w:=g) free inside.cell.2.1
        obtain ⟨_,spin,same⟩ := fall hit
        apply ih
        · split
          · rename_i row
            simp only [State.target,same ((beq_iff_eq ..).mp row),spin];exact h
          · exact .inr (.inl rfl)
        · split <;> exact ⟨valid.free,valid.band,valid.fresh⟩

private theorem Candidate.pressed (h : Candidate g s q.target) (v : Reach.Valid g q.body)
    (k : Key) : Candidate g s (press g q k).target := by
  have kept (b : Body) (n : Nat) : (slam g n b).spin = b.spin := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [slam];split
      · rfl
      · exact (ih _).trans (fall ‹_›).2.1
  have instant (b : Body) : (if g.instant q then slam g 41 b else b).spin = b.spin := by
    split
    · exact kept _ _
    · rfl
  unfold press;split
  · exact h
  cases k with
  | soft => exact h
  | drop =>
    dsimp only;split
    · exact h
    · exact h.locked v
  | left | right =>
    simp only [shift];split
    · exact h
    · right;left;simp only [State.target,(after_delay _).2.1,instant]
  | hold =>
    simp only [swap];split
    · exact h
    · split
      · exact h
      · right;left;simp only [State.target,instant]
  | cw | half | ccw =>
    simp only [rotate];split
    · exact h
    · rename_i p test _
      apply Generated.candidate
      exact .inr (.inr (.inr ⟨test,by simp only [State.target,Body.turn,(after_delay _).1,
        (after_delay _).2.1]⟩))

theorem play_candidate (h : Lifetime.Source g s) (l : List Action) :
    Candidate g s (Agenda.play g s l).target := by
  suffices ∀ q : State, Reach.Valid g q.body → Candidate g s q.target →
      Candidate g s (Agenda.play g q l).target from this _ h.valid (.inl rfl)
  induction l with
  | nil => exact fun _ _ a => a
  | cons k _ ih =>
    intro q v a
    apply ih _ (Reach.step v k).valid
    cases k with
    | press key => exact a.pressed v key
    | release key =>
      cases key <;> try exact a
      simp only [motion,Motion.step];split <;> exact a
    | wait d =>
      change Candidate g s (gravity g q d).target
      unfold gravity;split
      · exact a
      let start := {q with now:=Fin.ofNat' (endTick q d) (by decide),safe:=cap 7 (q.safe.val-1)}
      have run := Candidate.descended (q:=start) a v (duration q d) (TurnMask.forced g q) 41
        (fallDistance g q (duration q d) (TurnMask.forced g q))
      dsimp only;split <;> exact run

-- Any family of witnessed locks is covered; no alignment, opening,
-- successful first probe, or even final lock flag is needed here.
theorem key_length_le (h : Lifetime.Source g s) (xs : List Target)
    (played : ∀ t ∈ xs, ∃ l, (Agenda.play g s l).target = t)
    (distinct : ∀ i j : Fin xs.length, (xs.get i).key = (xs.get j).key → i = j) :
    xs.length ≤ width := by
  apply count (g:=g) (s:=s) xs _ (fun i j eq => distinct i j (congrArg Target.key eq))
  intro t mem
  obtain ⟨l,rfl⟩ := played t mem
  have trace := Reach.trace h.valid l
  exact admitted trace.owned trace.valid.free (play_candidate h l)

-- Unlike the graph, a menu can identify orientations by their sorted
-- cell key. Support is an explicit premise: a blocked probe in a
-- restored snapshot does not in general imply geometric support.
def supportedWidth := placements true * 3 * 2

theorem supported_length_le {board : Board} {owner : Bool → Kind} (xs : List Target)
    (owned : ∀ t ∈ xs, t.pose.piece = owner t.held)
    (free : ∀ t ∈ xs, blocked board t.pose = false)
    (support : ∀ t ∈ xs, grounded board t.pose)
    (distinct : ∀ i j : Fin xs.length, (xs.get i).key = (xs.get j).key → i = j) :
    xs.length ≤ supportedWidth := by
  let tag := fun t : Target => (index true t.pose * 3 + spinId t.spin) * 2 + t.held.toNat
  apply length_of_injection xs tag
  · intro t mem
    exact pair_lt (pair_lt (index_lt true (free t mem)) (spinId_lt t.spin)) (held_lt t.held)
  · intro i j eq
    have matchKey {t u : Target} (a : t ∈ xs) (b : u ∈ xs) (same : tag t = tag u) :
        t.key = u.key := by
      obtain ⟨pos,h⟩ := pair_inj (held_lt t.held) (held_lt u.held) same
      have held := held_inj _ _ h
      obtain ⟨slot,spin⟩ := pair_inj (spinId_lt t.spin) (spinId_lt u.spin) pos
      have pose := index_inj true (by rw [owned _ a,owned _ b,held]) (free _ a) (free _ b)
        (fun _ => support _ a) (fun _ => support _ b) slot
      simp only [Target.key,held,pose,spinId_inj spin]
    exact distinct i j (matchKey (List.get_mem xs i.val i.isLt) (List.get_mem xs j.val j.isLt) eq)

end FirstLock.SpinRange
