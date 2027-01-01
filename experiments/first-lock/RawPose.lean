import Agenda
import PoseRange

/- A restored pose can be exactly on the ceil boundary. Once kicks stop
   resetting the phase, an integer translation of a tiny positive fraction
   can even round to the lower endpoint. Keep both endpoints, but exclude
   the lower one while floor(y)+.1 is still available. -/
namespace FirstLock.Reach
open Scalar Dominance TurnTravel Agenda

def Band (b : Body) := (b.pose.row-1)*scale ≤ b.y.units ∧ b.y.units ≤ b.pose.row*scale

structure Valid (w : World) (b : Body) : Prop where
  free : blocked w.board b.pose = false
  band : Band b
  fresh : b.total.val ≤ 30 → (b.pose.row-1)*scale < b.y.units

variable {w : World} {b c : Body} {s q : State}

theorem restored (free : blocked w.board b.pose = false) (row : b.y.ceil = b.pose.row) :
    Valid w b := by
  change -(-b.y.units/(scale:Int)) = b.pose.row at row
  refine ⟨free,?_,?_⟩ <;> simp only [Band,scale,Nat.reducePow] at row ⊢ <;> omega

-- The first successful probe normalizes even an imported, off-grid y.
-- In particular the projected coordinate cannot wrap the signed byte.
theorem normalized {d : Scalar} (band : Band b) (pos : 0 < d) (small : d ≤ 1)
    (ok : fallStep w b d = some c) :
    let k := ((b.y+d)*1000000 + frac 1 2).floor
    (-201000000 < k ∧ k < 200000000) ∧ c.y = advanceY b.y d ∧
    Interior c ∧ blocked w.board c.pose = false ∧ c.pose.piece = b.pose.piece := by
  let p := b.pose
  let y := advanceY b.y d
  change (0:Scalar).units < d.units at pos
  change d.units ≤ (1:Scalar).units at small
  rw [unit_zero] at pos;rw [unit_one] at small
  have cast (a : Coord) : signed a = (a.val:Int)-128 := rfl
  have sum := round_interval (b.y.units+d.units) 1 ((p.row-2)*1048576+1)
    ((p.row+2)*1048576-1) (by decide)
  have range : -200 ≤ p.row-1 ∧ p.row+2 ≤ 200 := by
    simp only [Pose.row,Kind.origin,cast];split <;> omega
  have bound : (p.row-1-1)*scale+quantum ≤ (b.y+d).units ∧
      (b.y+d).units ≤ (p.row+2)*scale-quantum := by
    change _ ≤ (round (b.y.units+d.units) 1).units ∧ (round (b.y.units+d.units) 1).units ≤ _
    simp only [p,Band,scale,quantum,Nat.reducePow] at band small sum range ⊢;omega
  have digits := scaled (b.y+d) _ _ range.1 range.2 bound.1 bound.2
  intro k
  change (p.row-1-1)*1000000 < k ∧ k < (p.row+2)*1000000 at digits
  have size : -201000000 < k ∧ k < 200000000 := by omega
  have inside : Inside y (k/1000000+1) := unscale _ size.1 size.2
  let check := if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1
  have go : blocked w.board (p.project y) = false ∧ b.recordFall (p.project y) y = c := by
    by_cases no : (blocked w.board (p.project y) || blocked w.board (p.project check)) = true
    · have he : fallMotion w b.pose b.y d = none := if_pos no
      rw [fallStep,he] at ok;cases ok
    · have he : fallMotion w b.pose b.y d = some (p.project y,y) := if_neg no
      rw [fallStep,he] at ok
      change some (b.recordFall (p.project y) y) = some c at ok
      exact ⟨by simp at no;exact no.1,Option.some.inj ok⟩
  have proj : (p.project y).row = k/1000000+1 := by
    let r := k/1000000+1
    have near : p.row-1 ≤ r ∧ r ≤ p.row+2 := by dsimp only [r];omega
    have within := clear_y w.board _ go.1
    have conv := Int.toNat_of_nonneg (Int.emod_nonneg (p.piece.origin-r+128) (by decide : (256:Int) ≠ 0))
    change (↑((p.piece.origin-r+128)%256).toNat : Int) = _ at conv
    simp only [Pose.project,inside.cell.2.1,Pose.row,coord,cast,Fin.ofNat] at within near ⊢
    dsimp only [r] at conv near;omega
  have record (q : Pose) (z : Scalar) :
      (b.recordFall q z).pose = q ∧ (b.recordFall q z).y = z := by
    unfold Body.recordFall;split <;> exact ⟨rfl,rfl⟩
  rw [← go.2,Interior,(record _ _).1,(record _ _).2,proj]
  exact ⟨size,rfl,inside,go.1,rfl⟩

theorem enter (valid : Valid w b) {d : Scalar} (pos : 0 < d) (small : d ≤ 1)
    (hit : fallStep w b d = some c) : Active w c ∧ c.pose.piece = b.pose.piece := by
  obtain ⟨_,_,inside,free,kind⟩ := normalized valid.band pos small hit
  exact ⟨regular_active free (interior_regular c inside),kind⟩

theorem found {α : Type} {xs : List α} {test : α → Bool} {p : α}
    (ok : xs.find? test = some p) : p ∈ xs ∧ test p := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [List.find?_cons] at ok;split at ok
    · cases ok;exact ⟨List.mem_cons_self ..,by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih ok).1,(ih ok).2⟩

-- Test one is in-place even when all later kicks start a row lower.
theorem tests {p z : Pose} {r : Rotation} {n : Nat} {lower : Bool}
    (clear : blocked w.board p = false) (ok : turn w.board p r lower = some (z,n)) :
    blocked w.board z = false ∧ z.piece = p.piece ∧ (n ≤ 1 → z.y = p.y) ∧
    (let dy := signed p.y - signed z.y - (if lower then 1 else 0); -2 ≤ dy ∧ dy ≤ 2) := by
  unfold turn at ok
  obtain ⟨entry,free⟩ := found ok
  refine ⟨by simpa using free,?_⟩
  obtain ⟨⟨i,x,y⟩,mem,eq⟩ := List.mem_map.mp entry
  have tail (ds : List Cell) (n : Nat) (h : (i,(x,y)) ∈ ds.enumFrom n) :
      n ≤ i ∧ (x,y) ∈ ds := by
    induction ds generalizing n with
    | nil => cases h
    | cons d ds ih =>
      rcases List.mem_cons.mp h with e|t
      · cases e;exact ⟨Nat.le_refl _,List.mem_cons_self ..⟩
      · obtain ⟨le,mem⟩ := ih _ t
        exact ⟨Nat.le_trans (Nat.le_succ _) le,List.mem_cons_of_mem _ mem⟩
  cases eq
  refine ⟨rfl,?_⟩
  rcases List.mem_cons.mp mem with head|rest
  · cases head;cases lower <;> simp [Pose.move,Pose.make,restore_coord] <;> decide
  obtain ⟨index,used⟩ := tail _ 1 rest
  have bounds : ∀ k : Kind, ∀ a c : Rotation, (kicks k a c).all fun e => decide (-2 ≤ e.2 ∧ e.2 ≤ 2) := by
    intro k;cases k <;> decide
  have range : -2 ≤ y + (if lower then 1 else 0) ∧ y + (if lower then 1 else 0) ≤ 2 := by
    split at used
    · rename_i low
      obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp used
      have small : -2 ≤ v ∧ v ≤ 2 := of_decide_eq_true (List.all_eq_true.mp (bounds _ _ _) _ mem)
      cases eq;rw [if_pos low];omega
    · rw [if_neg ‹_›,Int.add_zero]
      exact of_decide_eq_true (List.all_eq_true.mp (bounds _ _ _) _ used)
  have room := clear_y w.board p clear
  have row : signed (p.move x y).y = signed p.y + y :=
    signed_coord _ (by split at range <;> omega) (by split at range <;> omega)
  exact ⟨by omega,by dsimp only;rw [row];omega⟩

-- The lower test list and integer-height correction cancel. Keep the
-- two binary64 additions in order to recover the exact raw height.
theorem reset_height (valid : Valid w b) {r : Rotation} {z : Pose} {n : Nat}
    (ok : turn w.board b.pose r b.lowerKick = some (z,n))
    (reset : (decide (n>1) && decide (b.total.val ≤ 30)) = true) :
    Interior (b.turn w z n) ∧ ∃ dy : Int, -2 ≤ dy ∧ dy ≤ 2 ∧
      (b.turn w z n).y = (int (z.row-1-dy) + frac 1 10) + int dy := by
  obtain ⟨_,kind,_,size⟩ := tests valid.free ok
  have range := row_range b.pose
  let dy := signed b.pose.y-signed z.y
  have shift : b.pose.row+dy = z.row := by simp only [Pose.row,dy,kind];omega
  have room := valid.fresh (of_decide_eq_true ((Bool.and_eq_true ..).mp reset).2)
  have top := valid.band.2
  have floor : b.y.floor = b.pose.row-1 + if b.y.isInt then 1 else 0 := by
    change b.y.units/(scale:Int) = _ + if b.y.units%(scale:Int) == 0 then 1 else 0
    simp only [beq_iff_eq,scale,Nat.reducePow] at top room ⊢;split <;> omega
  let delta := if b.y.isInt then dy-1 else dy
  have small : -2 ≤ delta ∧ delta ≤ 2 := by
    have young := ((Bool.and_eq_true ..).mp reset).2
    simp only [Body.lowerKick,young,Bool.and_true] at size
    dsimp only [delta,dy];split at size <;> split <;> first | contradiction | omega
  have atRow : b.y.floor+1+delta = z.row := by rw [floor];dsimp only [delta];split <;> omega
  have wide : -200 ≤ b.y.floor+1 ∧ b.y.floor+1 ≤ 200 := by rw [floor];split <;> omega
  have localRow := kick_inside _ wide.1 wide.2
  rw [Int.add_sub_cancel] at localRow
  have dest := row_range z
  have reached := localRow.translate delta (by omega) (by omega) (by omega) (by omega)
  rw [atRow] at reached
  simp only [Interior,Body.turn,(after_delay _).1,(after_delay _).2.2,reset,if_true,Bool.true_and]
  exact ⟨reached,delta,small.1,small.2,by rw [show z.row-1-delta = b.y.floor by omega]⟩

private theorem rotated (valid : Valid w b) {r : Rotation} {z : Pose} {n : Nat}
    (ok : turn w.board b.pose r b.lowerKick = some (z,n)) :
    Valid w (b.turn w z n) ∧ z.piece = b.pose.piece := by
  obtain ⟨free,kind,place,_⟩ := tests valid.free ok
  have range := row_range b.pose
  have dest := row_range z
  let dy := signed b.pose.y-signed z.y
  have shift : b.pose.row+dy = z.row := by simp only [Pose.row,dy,kind];omega
  have pose : (b.turn w z n).pose = z := by simp only [Body.turn,(after_delay _).1]
  refine ⟨?_,kind⟩
  by_cases reset : (decide (n>1) && decide (b.total.val ≤ 30)) = true
  · exact restored (by rwa [pose]) (reset_height valid ok reset).1.cell.2.1
  · have old := valid.band
    unfold Band at old
    have height : (b.turn w z n).y = b.y + int dy := by
      simp only [Body.turn,(after_delay _).2.2,reset,if_false,Bool.false_and,Bool.false_eq_true]
    refine ⟨by rwa [pose],?_,?_⟩
    · have rounded := round_interval (b.y.units+dy*scale) 1 ((z.row-1)*1048576)
        (z.row*1048576) (by decide)
      rw [Band,height,pose]
      change _ ≤ (round (b.y.units+(int dy).units) 1).units ∧
        (round (b.y.units+(int dy).units) 1).units ≤ _
      rw [integral _ (by omega) (by omega)]
      simp only [scale,quantum,Nat.reducePow] at old rounded ⊢;omega
    · intro live
      have young : b.total.val ≤ 30 := by
        simp only [Body.turn,Body.resetDelay,cap] at live;split at live <;> dsimp only at live <;> omega
      have inPlace : z.y = b.pose.y := place (by simp at reset;omega)
      have same : z.row = b.pose.row := by simp only [Pose.row,kind,inPlace]
      rw [height,pose,same,show dy = 0 by simp [dy,inPlace],
          zero_translation b.y (by simp only [scale,Nat.reducePow] at old;omega)]
      exact valid.fresh young

-- Every new record is a physical row in [-2,37]. A restored record
-- above this range costs one extra bucket, regardless of its byte value.
-- A record buys at most 15 resets and Hold buys one more piece.
private def credit (b : Body) :=
  min 40 (b.low.val-126) * 16 + (15-b.resets.val)

def fuel (s : State) := credit s.body + if s.held then 0 else 41*16

theorem fuel_bound (s : State) : fuel s < 2*41*16 := by
  unfold fuel credit;split <;> omega

private def Changed (w : World) (b c : Body) :=
  Valid w c ∧ c.pose.piece = b.pose.piece ∧ credit c ≤ credit b

private theorem falling (valid : Valid w b) {d : Scalar} (pos : 0 < d) (small : d ≤ 1)
    (hit : fallStep w b d = some c) : Changed w b c ∧ c.locking = b.locking := by
  obtain ⟨active,kind⟩ := enter valid pos small hit
  obtain ⟨same,record⟩ := Natural.Power.record active hit
  refine ⟨⟨restored active.1 (Window.cell active.good).2.1,kind,?_⟩,same⟩
  rcases record with ⟨below,eq,_,_⟩ | ⟨_,eq,_,resets⟩
  · have bounds := PoseRange.clear_y (w:=w) active.1
    have cast (v : Coord) : signed v = (v.val:Int)-128 := rfl
    simp only [credit,cast,eq] at below bounds ⊢;omega
  · simp only [credit,eq,resets,Nat.le_refl]

private theorem slammed (h : Valid w b) (n : Nat) :
    Changed w b (slam w n b) ∧ (slam w n b).locking = b.locking := by
  induction n generalizing b with
  | zero => exact ⟨⟨h,rfl,Nat.le_refl _⟩,rfl⟩
  | succ n ih =>
    rw [slam]
    cases e : fallStep w b 1 with
    | none => exact ⟨⟨h,rfl,Nat.le_refl _⟩,rfl⟩
    | some next =>
      obtain ⟨⟨active,kind,le⟩,timer⟩ := falling h (by decide) (by decide) e
      obtain ⟨⟨post,after,spent⟩,keep⟩ := ih active
      exact ⟨⟨post,after.trans kind,Nat.le_trans spent le⟩,keep.trans timer⟩

private def Tap (w : World) (b c : Body) :=
  Changed w b c ∧ (credit c = credit b → c.locking = b.locking)

private theorem paid (ok : Changed w b.moved c) (timer : c.locking = b.locking) :
    Tap w b c.resetDelay := by
  have le := ok.2.2
  have moved : credit b.moved ≤ credit b := by simp only [credit,Body.moved,cap];omega
  have keep : credit c = credit b → 15 ≤ c.resets.val := by
    simp only [credit,Body.moved,cap] at le ⊢;omega
  have free := ok.1
  unfold Body.resetDelay;split
  · rename_i new
    exact ⟨⟨⟨free.free,free.band,free.fresh⟩,ok.2.1,Nat.le_trans le moved⟩,
      fun eq => False.elim (Nat.not_lt_of_ge (keep eq) new)⟩
  · exact ⟨⟨free,ok.2.1,Nat.le_trans le moved⟩,fun _ => timer⟩

private theorem lateral (h : Valid w s.body) (dx : Int) :
    Tap w s.body (shift w s dx).body := by
  simp only [shift];split
  · exact ⟨⟨h,rfl,Nat.le_refl _⟩,fun _ => rfl⟩
  · rename_i clear
    let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
    have valid : Valid w b := by
      refine ⟨Bool.eq_false_iff.mpr clear,?_,?_⟩ <;>
        simp only [Band,b,Body.moved,row_side] <;> first | exact h.band | exact h.fresh
    apply paid
    · split
      · exact (slammed valid 41).1
      · exact ⟨valid,rfl,Nat.le_refl _⟩
    · split
      · exact (slammed valid 41).2
      · rfl

private theorem angular (h : Valid w s.body) (r : Rotation) :
    Tap w s.body (rotate w s r).body := by
  simp only [rotate];split
  · exact ⟨⟨h,rfl,Nat.le_refl _⟩,fun _ => rfl⟩
  · rename_i z n ok
    obtain ⟨legal,kind⟩ := rotated h ok
    have spend : credit (s.body.turn w z n) = credit s.body.moved := by
      have delay (c : Body) : credit c.resetDelay = credit c := by unfold Body.resetDelay;split <;> rfl
      simp only [Body.turn,delay];rfl
    refine ⟨⟨legal,by simp only [Body.turn,(after_delay _).1,kind],?_⟩,?_⟩
    · rw [spend];simp only [credit,Body.moved,cap];omega
    · rw [spend];intro same
      have full : 15 ≤ s.body.moved.resets.val := by
        simp only [credit,Body.moved,cap] at same ⊢;omega
      unfold Body.turn Body.resetDelay
      rw [if_neg (Nat.not_lt_of_ge full)];rfl

-- Hold may change the owner once. All other input history is irrelevant
-- to the kind of piece on a given branch.
structure Trace (w : World) (s q : State) : Prop where
  valid : Valid w q.body
  held : s.held → q.held
  kind : if s.held = q.held then q.body.pose.piece = s.body.pose.piece
    else w.replacement = some q.body.pose.piece
  cost : fuel q ≤ fuel s

private theorem same (keep : s.held = q.held) (h : Changed w s.body q.body) : Trace w s q := by
  refine ⟨h.1,fun x => keep ▸ x,by rw [if_pos keep];exact h.2.1,?_⟩
  unfold fuel;rw [keep];exact Nat.add_le_add_right h.2.2 _

private theorem unchanged (h : Valid w s.body) : Trace w s s :=
  ⟨h,id,by rw [if_pos rfl],Nat.le_refl _⟩

private theorem swapped (h : Valid w s.body) : Trace w s (swap w s) ∧
    (fuel (swap w s) = fuel s → (swap w s).body.locking = s.body.locking) := by
  unfold swap;split
  · exact ⟨unchanged h,fun _ => rfl⟩
  · rename_i first
    split
    · exact ⟨same rfl ⟨h,rfl,Nat.le_refl _⟩,fun _ => rfl⟩
    · rename_i p hit
      have spawnInfo : blocked w.board p = false ∧ w.replacement = some p.piece := by
        cases e : w.replacement with
        | none => simp [e] at hit
        | some k =>
          rw [e] at hit
          change spawn w.board k w.lastClear = some p at hit
          unfold spawn at hit
          obtain ⟨mem,free⟩ := found hit
          obtain ⟨n,_,eq⟩ := List.mem_map.mp mem
          subst p
          exact ⟨by simpa using free,rfl⟩
      let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
      have valid : Valid w b := restored spawnInfo.1 (interior_spawn p).cell.2.1
      let next := if w.instant s then slam w 41 b else b
      have change : Changed w b next := by
        dsimp only [next];split
        · exact (slammed valid 41).1
        · exact ⟨valid,rfl,Nat.le_refl _⟩
      let q := {s with body:=next,held:=true}
      have less : fuel q < fuel s := by simp only [q,fuel,credit,first,if_false,if_true];omega
      have owner : w.replacement = some next.pose.piece := by
        rw [change.2.1];exact spawnInfo.2
      exact ⟨⟨change.1,fun _ => rfl,by rw [if_neg first];exact owner,Nat.le_of_lt less⟩,
        fun eq => False.elim (Nat.ne_of_lt less eq)⟩

theorem button (h : Valid w s.body) (k : Key) : Trace w s (press w s k) ∧
    (fuel (press w s k) = fuel s → (press w s k).body.locking = s.body.locking) := by
  have tap (q : State) (held : s.held = q.held) (step : Tap w s.body q.body) :
      Trace w s q ∧ (fuel q = fuel s → q.body.locking = s.body.locking) := by
    refine ⟨same held step.1,fun eq => step.2 ?_⟩
    unfold fuel at eq;rw [held] at eq;omega
  have stay : Trace w s s ∧ (fuel s = fuel s → s.body.locking = s.body.locking) :=
    ⟨unchanged h,fun _ => rfl⟩
  unfold press;split
  · exact stay
  · cases k with
    | soft => exact ⟨same rfl ⟨h,rfl,Nat.le_refl _⟩,fun _ => rfl⟩
    | left | right =>
      apply tap
      · simp only [shift];split <;> rfl
      · exact lateral h _
    | cw | half | ccw =>
      apply tap
      · simp only [rotate];split <;> rfl
      · exact angular h _
    | hold => exact swapped h
    | drop =>
      dsimp only;split
      · exact stay
      · exact ⟨same rfl (slammed h 41).1,fun _ => (slammed h 41).2⟩

private theorem Trace.chain {r : State} (a : Trace w s q) (b : Trace w q r) : Trace w s r := by
  refine ⟨b.valid,fun h => b.held (a.held h),?_,Nat.le_trans b.cost a.cost⟩
  have h := a.held
  have g := b.held
  have x := a.kind
  have y := b.kind
  cases hs : s.held <;> cases hq : q.held <;> cases hr : r.held <;>
    simp [hs,hq,hr] at h g x y ⊢ <;> simp [x,y]

private theorem descended (h : Valid w s.body) (dt : Scalar) (force : Bool) (n : Nat) (d : Scalar) :
    Trace w s (descend w dt force n d s) := by
  induction n generalizing s d with
  | zero => exact unchanged h
  | succ n ih =>
    rw [descend];split
    · exact unchanged h
    · rename_i pos
      dsimp only
      let step := if d < 1 then d else (1:Scalar)
      have range : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge pos,Int.le_of_lt ‹_›⟩
        · decide
      cases hit : fallStep w s.body step with
      | none =>
        dsimp only;split
        · let b := {s.body with locking:=s.body.locking+dt}
          have valid : Valid w b := ⟨h.free,h.band,h.fresh⟩
          exact same rfl (slammed valid 41).1
        · exact same rfl ⟨⟨h.free,h.band,h.fresh⟩,rfl,Nat.le_refl _⟩
      | some b =>
        obtain ⟨⟨valid,kind,le⟩,_⟩ := falling h range.1 range.2 hit
        let next := {s with body:=Timed.erased s.body b}
        have move : Trace w s next := by
          apply same (s:=s) (q:=next) rfl
          dsimp only [next,Timed.erased]
          split <;> exact ⟨⟨valid.free,valid.band,valid.fresh⟩,kind,le⟩
        exact move.chain (ih move.valid _)

theorem step (h : Valid w s.body) (a : Action) : Trace w s ((motion w).step s a) := by
  cases a with
  | press k => exact (button h k).1
  | release k =>
    cases k <;> try exact unchanged h
    simp only [motion,Motion.step];split
    · exact unchanged h
    · exact same rfl ⟨h,rfl,Nat.le_refl _⟩
  | wait d =>
    change Trace w s (gravity w s d)
    unfold gravity;split
    · exact unchanged h
    let start := {s with now:=Fin.ofNat' (endTick s d) (by decide),safe:=cap 7 (s.safe.val-1)}
    have run := descended (w:=w) (s:=start) h (duration s d) (TurnMask.forced w s)
      41 (fallDistance w s (duration s d) (TurnMask.forced w s))
    dsimp only;split <;> exact ⟨run.valid,run.held,run.kind,run.cost⟩

theorem trace (h : Valid w s.body) (l : List Action) : Trace w s (play w s l) := by
  induction l generalizing s with
  | nil => exact unchanged h
  | cons a l ih =>
    have first := step h a
    exact first.chain (ih first.valid)

def owner (w : World) (s : State) (held : Bool) :=
  if s.held = held then s.body.pose.piece else w.replacement.getD s.body.pose.piece

theorem Trace.owned (h : Trace w s q) : q.body.pose.piece = owner w s q.held := by
  have kind := h.kind
  unfold owner;split at kind <;> rename_i eq
  · rwa [if_pos eq]
  · rw [if_neg eq,kind];rfl

end FirstLock.Reach
