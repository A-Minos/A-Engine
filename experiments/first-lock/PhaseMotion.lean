import PhaseRate

/- Equal microcells are a congruence for real buttons. The first
   successful probe of a wait coalesces both raw heights; after that
   probe only the unary invariant is needed, regardless of distance. -/
namespace FirstLock.Phase
open Scalar Dominance TurnTravel

structure Pair (a b : Body) : Prop where
  pose : a.pose = b.pose
  low : a.low = b.low
  spin : a.spin = b.spin
  resets : a.resets = b.resets
  turns : a.turns = b.turns
  total : a.total = b.total
  timer : a.locking = b.locking
  left : Window a.y a.pose.row
  right : Window b.y b.pose.row
  cell : ∃ m, Cell a.y m ∧ Cell b.y m

private theorem clear {y : Scalar} {r : Int} (h : Inside y r) : Window y r := by
  have l := h.lo
  have u := h.hi
  exact ⟨Int.le_trans (Int.add_le_add_left (by decide) _) l,
    Int.le_trans u (Int.sub_le_sub_left (by decide) _)⟩

namespace Pair
variable {a b : Body}

private theorem reset (h : Pair a b) : Pair a.resetDelay b.resetDelay := by
  simp only [Body.resetDelay,h.resets];split
  · exact ⟨h.pose,h.low,h.spin,rfl,h.turns,h.total,rfl,h.left,h.right,h.cell⟩
  · exact h

private theorem turned (h : Pair a b) (w : World) (r : Rotation) (q : Pose) (n : Nat)
    (ok : turn w.board b.pose r = some (q,n)) : Pair (a.turn w q n) (b.turn w q n) := by
  let row := b.pose.row
  let raw := fun y : Scalar => if n > 1 && b.total.val ≤ 30 then int y.floor + frac 1 10 else y
  let dy := signed b.pose.y - signed q.y
  have change : b.pose.row+dy = q.row := by
    simp only [dy,Pose.row,kind_turn _ _ _ _ _ ok];omega
  have range : -300 ≤ dy ∧ dy ≤ 300 := by
    simp only [dy,show ∀ c : Coord, signed c = (c.val:Int)-128 from fun _ => rfl];omega
  have bounds := row_range b.pose
  have before : Window (raw a.y) row ∧ Window (raw b.y) row ∧
      ∃ m, Cell (raw a.y) m ∧ Cell (raw b.y) m := by
    simp only [raw,h.left.cell.1,h.right.cell.1,h.pose]
    split
    · have win := clear (kick_inside (row) (by dsimp only [row];omega) (by dsimp only [row];omega))
      have kick : Cell (frac 1 10) 100000 := by unfold Cell;decide
      have shifted := kick.translate (row-1) (by dsimp only [row];omega) (by dsimp only [row];omega) (by decide)
      have eq : frac 1 10 + int (row-1) = int (row-1) + frac 1 10 := by
        change round (_+_) 1 = round (_+_) 1;rw [Int.add_comm]
      rw [eq] at shifted
      exact ⟨win,win,_,shifted,shifted⟩
    · exact ⟨by dsimp only [row];rw [← h.pose];exact h.left,h.right,h.cell⟩
  obtain ⟨wa,wb,m,l,u⟩ := before
  have shift (y : Scalar) (w : Window y row) : Window (y+int dy) q.row := by
    rw [← change];exact w.translate bounds dy range.1 range.2
  simp only [Body.turn,h.total,h.pose,h.turns,h.left.cell.2.2,h.right.cell.2.2,
    Bool.and_false,Bool.false_eq_true,if_false]
  exact reset ⟨rfl,h.low,rfl,congrArg (fun n : Fin 16 => cap 15 (n.val+1)) h.resets,rfl,rfl,
    h.timer,shift _ wa,shift _ wb,_,l.translate dy range.1 range.2 (window_bound wa bounds),
    u.translate dy range.1 range.2 (window_bound wb bounds)⟩

private theorem step (h : Pair a b) (w : World) (d : Scalar) (pos : 0 < d) (small : d ≤ 1)
    (same : a = b ∨ ∃ n, Close d n 15) :
    fallStep w a d = fallStep w b d ∧ ∀ c, fallStep w b d = some c → Pair c c := by
  have eq : advanceY a.y d = advanceY b.y d := by
    rcases same with rfl|⟨n,step⟩
    · rfl
    obtain ⟨_,l,r⟩ := h.cell
    have size : d.units.natAbs ≤ scale := by
      change (0:Scalar).units < d.units at pos
      change d.units ≤ (1:Scalar).units at small
      rw [unit_zero] at pos;rw [unit_one] at small;omega
    have raw := (coalesce l (window_bound h.left (row_range _)) step size).trans
      (coalesce r (window_bound h.right (row_range _)) step size).symm
    unfold digits at raw;simp only [advanceY,raw]
  constructor
  · have pa := (h.left.translate (row_range _) 1 (by decide) (by decide)).cell
    have pb := (h.right.translate (row_range _) 1 (by decide) (by decide)).cell
    rw [show int 1 = (1:Scalar) from rfl] at pa pb
    have motionEq : fallMotion w a.pose a.y d = fallMotion w b.pose b.y d := by
      simp only [fallMotion,eq,pa.2.2,pb.2.2,Bool.false_eq_true,if_false,Pose.project,
        pa.2.1,pb.2.1,h.pose]
    simp only [fallStep,motionEq,Body.recordFall,h.low,h.resets,h.spin,h.total,h.turns,h.timer]
  · intro c fall
    have bounds : -199 ≤ b.pose.row ∧ b.pose.row < 199 := by
      simp only [Pose.row,Kind.origin,show ∀ c : Coord, signed c = (c.val:Int)-128 from fun _ => rfl]
      split <;> omega
    obtain ⟨m,near⟩ := advance h.right bounds pos small
    simp only [fallStep] at fall
    cases e : fallMotion w b.pose b.y d with
    | none => rw [e] at fall;cases fall
    | some pair =>
      obtain ⟨p,y⟩ := pair
      have good := fall_window w b.pose p b.y d y h.right pos small e
      rw [e] at fall
      have id : b.recordFall p y = c := Option.some.inj fall
      have raw : advanceY b.y d = y := by
        simp only [fallMotion] at e
        generalize (if (b.y+1).isInt then b.y+1-frac 2 1000000 else b.y+1) = probe at e
        split at e
        · cases e
        · cases e;rfl
      rw [raw] at near
      rw [← id];unfold Body.recordFall;split <;>
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,good,good,m,near,near⟩

private theorem slammed (h : Pair a b) (w : World) (n : Nat) : Pair (slam w n a) (slam w n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨eq,good⟩ := h.step w 1 (by decide) (by decide) (.inr ⟨1000000,by unfold Close;decide⟩)
    rw [slam,slam,eq];cases e : fallStep w b 1 with
    | none => exact h
    | some c => exact ih (good c e)

private theorem instant (h : Pair a b) (w : World) (on : Bool) :
    Pair (if on then slam w 41 a else a) (if on then slam w 41 b else b) := by
  split
  · exact h.slammed w 41
  · exact h

private theorem spawnPair (p : Pose) :
    let b : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
    Pair b b := by
  have bounds := row_range p
  have good := clear (spawn_inside p.row (by omega) (by omega))
  let offset := round (-(frac 4 100).units) 1
  have near : Cell offset (-40000) := by dsimp only [offset,Cell];decide
  have shifted := near.translate p.row (by omega) (by omega) (by dsimp only [offset];decide)
  have eq : offset+int p.row = int p.row-frac 4 100 := by
    change round (offset.units+_) 1 = round (_-_) 1
    rw [show offset.units = -(frac 4 100).units by dsimp only [offset];decide,Int.add_comm,Int.sub_eq_add_neg]
  rw [eq] at shifted
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,good,good,_,shifted,shifted⟩

end Pair

structure Same (a b : State) : Prop where
  body : Pair a.body b.body
  now : a.now = b.now
  gravity : a.gravity = b.gravity
  soft : a.soft = b.soft
  held : a.held = b.held
  safe : a.safe = b.safe
  locked : a.locked = b.locked
  dead : a.dead = b.dead

namespace Same
variable {a b : State}

theorem target (h : Same a b) : a.target = b.target := by
  simp only [State.target,h.body.pose,h.body.spin,h.held]

private theorem done (h : Same a b) : a.done = b.done := by simp only [State.done,h.locked,h.dead]
private theorem instant (h : Same a b) (w : World) : w.instant a = w.instant b := by
  simp only [World.instant,h.soft,h.gravity]

private theorem replace (h : Same a b) {u v : Body} (body : Pair u v) :
    Same {a with body:=u} {b with body:=v} :=
  ⟨body,h.now,h.gravity,h.soft,h.held,h.safe,h.locked,h.dead⟩

private theorem lockedBoth (h : Same a b) (w : World) : Same (lock w a) (lock w b) :=
  ⟨h.body.slammed w 41,h.now,h.gravity,h.soft,h.held,h.safe,rfl,h.dead⟩

private theorem shifted (h : Same a b) (w : World) (dx : Int) : Same (shift w a dx) (shift w b dx) := by
  simp only [shift,h.body.pose,h.instant w]
  split
  · exact h
  · apply h.replace;apply Pair.reset;apply Pair.instant
    exact ⟨rfl,h.body.low,rfl,congrArg (fun n : Fin 16 => cap 15 (n.val+1)) h.body.resets,
      h.body.turns,h.body.total,h.body.timer,
      by dsimp only [Body.moved];rw [row_side,← h.body.pose];exact h.body.left,
      by dsimp only [Body.moved];rw [row_side];exact h.body.right,h.body.cell⟩

private theorem rotated (h : Same a b) (w : World) (r : Rotation) : Same (rotate w a r) (rotate w b r) := by
  simp only [rotate,h.body.pose,Body.lowerKick,h.body.left.cell.2.2,h.body.right.cell.2.2,Bool.false_and]
  cases e : turn w.board b.body.pose r with
  | none => exact h
  | some v => exact h.replace (h.body.turned w r v.1 v.2 e)

private theorem swapped (h : Same a b) (w : World) : Same (swap w a) (swap w b) := by
  simp only [swap,h.held,h.instant w]
  split
  · exact h
  · split
    · exact ⟨h.body,h.now,h.gravity,h.soft,rfl,h.safe,h.locked,rfl⟩
    · rename_i p _
      exact ⟨(Pair.spawnPair p).instant w _,h.now,h.gravity,h.soft,rfl,h.safe,h.locked,h.dead⟩

theorem pressed (h : Same a b) (w : World) (k : Key) : Same (press w a k) (press w b k) := by
  simp only [press,h.done]
  split
  · exact h
  · cases k with
    | left | right => exact h.shifted w _
    | cw | ccw | half => exact h.rotated w _
    | soft => exact ⟨h.body,h.now,h.gravity,rfl,h.held,h.safe,h.locked,h.dead⟩
    | hold => exact h.swapped w
    | drop =>
      change Same (if a.safe.val > 0 then a else lock w a) (if b.safe.val > 0 then b else lock w b)
      rw [h.safe];split
      · exact h
      · exact h.lockedBoth w

private theorem descended (h : Same a b) (w : World) (dt : Scalar) (forced : Bool)
    (n : Nat) (dist : Scalar) (init : a.body = b.body ∨ First dist) :
    Same (descend w dt forced n dist a) (descend w dt forced n dist b) := by
  induction n generalizing a b dist with
  | zero => exact h
  | succ n ih =>
    rw [descend,descend];split
    · exact h
    · rename_i pos
      let step := if dist < 1 then dist else (1:Scalar)
      have pos' : 0 < dist := Int.lt_of_not_ge pos
      have good : a.body = b.body ∨ ∃ j, Close step j 15 := by
        rcases init with same|ok
        · exact .inl same
        · right;dsimp only [step];split
          · rename_i lt;exact ok lt pos'
          · exact ⟨1000000,by unfold Close;decide⟩
      obtain ⟨eq,hit⟩ := h.body.step w step (by dsimp only [step];split <;> first | exact pos' | decide)
        (by dsimp only [step];split <;> first | apply Int.le_of_lt;assumption | decide) good
      dsimp only;rw [eq];cases e : fallStep w b.body step with
      | none =>
        have later := h.replace (u:={a.body with locking:=a.body.locking+dt})
          (v:={b.body with locking:=b.body.locking+dt})
          ⟨h.body.pose,h.body.low,h.body.spin,h.body.resets,h.body.turns,h.body.total,
            by dsimp only;rw [h.body.timer],h.body.left,h.body.right,h.body.cell⟩
        dsimp only
        rw [show (a.body.locking+dt > 30 || forced || a.body.resets.val ≥ 15) =
              (b.body.locking+dt > 30 || forced || b.body.resets.val ≥ 15) by rw [h.body.timer,h.body.resets]]
        split
        · exact later.lockedBoth w
        · exact later
      | some c =>
        have next := hit c e
        dsimp only;rw [h.body.pose]
        refine ih ?_ _ (.inl rfl)
        apply h.replace;split
        · exact next
        · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,next.left,next.right,next.cell⟩

theorem waited (h : Same a b) (w : World) (d : Fin 10) (sdf : Sdf w.handling.sdf)
    (ready : b.done = false → legalCut b d → Rate b.gravity ∧ b.now.val%5 = 0) :
    Same (FirstLock.gravity w a d) (FirstLock.gravity w b d) := by
  have cut : legalCut a d = legalCut b d := by simp only [legalCut,endTick,h.now]
  have stop : endTick a d = endTick b d := by simp only [endTick,h.now]
  have time : duration a d = duration b d := by simp only [duration,stop,h.now]
  let force := b.body.resets.val ≥ 15 && grounded w.board b.body.pose
  let tick := duration b d
  have dist : fallDistance w a tick force = fallDistance w b tick force := by
    simp only [fallDistance,h.gravity,h.soft,h.body.turns]
  simp only [FirstLock.gravity,h.done,cut,h.body.resets,h.body.pose,time,stop,dist]
  split
  · exact h
  · rename_i active
    simp at active
    obtain ⟨rate,grid⟩ := ready active.1 active.2
    let update := fun s : State => {s with now:=Fin.ofNat' (endTick b d) (by decide),safe:=cap 7 (s.safe.val-1)}
    have moved : Same (update a) (update b) :=
      ⟨h.body,rfl,h.gravity,h.soft,h.held,by dsimp only [update];rw [h.safe],h.locked,h.dead⟩
    have arrived := moved.descended w tick force 41 _ (.inr (first w b d force rate sdf grid active.2))
    split
    · exact ⟨arrived.body,arrived.now,by dsimp only;rw [h.gravity],arrived.soft,arrived.held,
        arrived.safe,arrived.locked,arrived.dead⟩
    · exact arrived

theorem step (h : Same a b) (w : World) (action : Action) (sdf : Sdf w.handling.sdf)
    (ready : ∀ d, action = .wait d → b.done = false → legalCut b d → Rate b.gravity ∧ b.now.val%5 = 0) :
    Same ((motion w).step a action) ((motion w).step b action) := by
  cases action with
  | wait d => exact h.waited w d sdf (ready d rfl)
  | press k => exact h.pressed w k
  | release k =>
    cases k <;> try exact h
    simp only [motion,Motion.step,h.done];split
    · exact h
    · exact ⟨h.body,h.now,h.gravity,rfl,h.held,h.safe,h.locked,h.dead⟩

end Same
end FirstLock.Phase
