import TurnRows

/- With only one gravity segment and more than one safety step left,
   an earlier forced lock cannot preempt further input: both successes
   have to be natural locks at the very same end of that segment. -/
namespace FirstLock.Natural
open Scalar Dominance TurnTravel

-- The record low is in board coordinates (positive up). A lower
-- record retains both local counters on more of the downward probes.
structure Power (a b : Body) : Prop where
  pose : a.pose = b.pose
  spin : a.spin = b.spin
  low : signed a.low ≤ signed b.low
  turns : b.turns.val ≤ a.turns.val
  resets : b.resets.val ≤ a.resets.val
  nonneg : 0 ≤ b.locking.units
  timer : b.locking.units ≤ a.locking.units

namespace Power
variable {w : World} {a b c : Body}

private theorem reset (h : Power a b) : Power a.resetDelay b.resetDelay := by
  have order := h.resets
  unfold Body.resetDelay;split <;> split
  · exact ⟨h.pose,h.spin,h.low,h.turns,order,by dsimp only;decide,Int.le_refl _⟩
  · omega
  · exact ⟨h.pose,h.spin,h.low,h.turns,order,by dsimp only;decide,
      by change (0:Scalar).units ≤ a.locking.units;rw [unit_zero];exact Int.le_trans h.nonneg h.timer⟩
  · exact h

private theorem turned (h : Power a b) (w : World) (p : Pose) (test : Nat) :
    Power (a.turn w p test) (b.turn w p test) := by
  unfold Body.turn;apply reset
  have charge := h.turns
  have count := h.resets
  exact ⟨rfl,rfl,h.low,by simp only [cap];omega,by simp only [Body.moved,cap];omega,h.nonneg,h.timer⟩

-- Use the actual recordFall comparison, not just a pose-change test:
-- a downward kick need not have moved the record. The step's
-- *destination* has a nonintegral regular height.
theorem record {d : Scalar} (win : Active w c) (ok : fallStep w b d = some c) :
    c.locking = b.locking ∧
    ((signed c.pose.y < signed b.low ∧ c.low = c.pose.y ∧ c.turns = 0 ∧ c.resets = 0) ∨
     (signed b.low ≤ signed c.pose.y ∧ c.low = b.low ∧ c.turns = b.turns ∧ c.resets = b.resets)) := by
  unfold fallStep at ok
  cases e : fallMotion w b.pose b.y d with
  | none => rw [e] at ok;cases ok
  | some pair =>
    obtain ⟨p,y⟩ := pair
    rw [e] at ok
    have id : b.recordFall p y = c := Option.some.inj ok
    have ceil : -((-y.units)/(scale:Int)) = p.piece.origin-signed p.y := by
      have row := (Window.cell win.good).2.1
      rw [← id] at row;unfold Body.recordFall at row;split at row <;> exact row
    have bounds : -300 ≤ p.piece.origin - signed b.low ∧ p.piece.origin - signed b.low ≤ 300 := by
      simp only [Kind.origin,show signed b.low = (b.low.val:Int)-128 from rfl];split <;> omega
    have below : y > int (p.piece.origin - signed b.low) ↔ signed p.y < signed b.low := by
      change (int _).units < y.units ↔ _
      rw [integral _ (by omega) (by omega)]
      simp only [scale,Nat.reducePow] at ceil ⊢;omega
    rw [← id];unfold Body.recordFall;split
    · rename_i low;exact ⟨rfl,.inl ⟨below.mp low,rfl,rfl,rfl⟩⟩
    · rename_i high;exact ⟨rfl,.inr ⟨Int.not_lt.mp (mt below.mpr high),rfl,rfl,rfl⟩⟩

private theorem row (h : Power a b) (pa : Active w a) (pb : Active w b)
    (air : grounded w.board b.pose = false) :
    ∃ x y, fallStep w a 1 = some x ∧ fallStep w b 1 = some y ∧
    Active w x ∧ Active w y ∧ Power x y ∧ x.pose.y ≠ a.pose.y ∧ y.pose.y ≠ b.pose.y := by
  obtain ⟨x,ex,hx,sx,⟨bad,_⟩|⟨px,mx⟩⟩ := clear_step pa (by rwa [h.pose]) 1 (by decide) (by decide)
  · exact False.elim (bad rfl)
  obtain ⟨y,ey,hy,sy,⟨bad,_⟩|⟨py,my⟩⟩ := clear_step pb air 1 (by decide) (by decide)
  · exact False.elim (bad rfl)
  have same : x.pose = y.pose := by rw [px,h.pose,py]
  obtain ⟨tx,cx⟩ := record hx ex
  obtain ⟨ty,cy⟩ := record hy ey
  have counters : signed x.low ≤ signed y.low ∧ y.turns.val ≤ x.turns.val ∧
      y.resets.val ≤ x.resets.val := by
    have low := h.low
    have turns := h.turns
    have resets := h.resets
    rw [same] at cx
    rcases cx with ⟨_,l,t,r⟩|⟨_,l,t,r⟩ <;> rcases cy with ⟨_,k,u,s⟩|⟨_,k,u,s⟩ <;>
      rw [l,t,r,k,u,s] <;> omega
  refine ⟨x,y,ex,ey,hx,hy,?_,mx,my⟩
  exact ⟨same,sx.trans (h.spin.trans sy.symm),counters.1,counters.2.1,counters.2.2,
    by rw [ty];exact h.nonneg,by rw [ty,tx];exact h.timer⟩

private theorem slammed (h : Power a b) (pa : Active w a) (pb : Active w b) (n : Nat) :
    Power (slam w n a) (slam w n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [slam,slam];cases floor : grounded w.board b.pose with
    | true =>
      rw [supported w a pa.good (by rwa [h.pose]),supported w b pb.good floor];exact h
    | false =>
      obtain ⟨x,y,ex,ey,hx,hy,next,_⟩ := row h pa pb floor
      rw [ex,ey];exact ih next hx hy

private theorem erased (h : Power a b) : Power {a with spin:=.plain} {b with spin:=.plain} :=
  ⟨h.pose,rfl,h.low,h.turns,h.resets,h.nonneg,h.timer⟩

end Power

structure Leads (a b : State) : Prop where
  power : Power a.body b.body
  now : a.now = b.now
  gravity : a.gravity = b.gravity
  soft : a.soft = b.soft
  held : a.held = b.held
  locked : a.locked = b.locked
  dead : a.dead = b.dead
  left : 1 < a.safe.val
  right : 1 < b.safe.val

namespace Leads
variable {w : World} {a b : State}

theorem done (h : Leads a b) : a.done = b.done := by simp only [State.done,h.locked,h.dead]
theorem target (h : Leads a b) : a.target = b.target := by
  simp only [State.target,h.power.pose,h.power.spin,h.held]

private theorem instant (h : Leads a b) (w : World) : w.instant a = w.instant b := by
  simp only [World.instant,h.gravity,h.soft]

private theorem replace (h : Leads a b) {x y : Body} (p : Power x y) :
    Leads {a with body:=x} {b with body:=y} :=
  ⟨p,h.now,h.gravity,h.soft,h.held,h.locked,h.dead,h.left,h.right⟩

private theorem rotate (h : Leads a b) (pa : Active w a.body) (pb : Active w b.body) (r : Rotation) :
    Leads (FirstLock.rotate w a r) (FirstLock.rotate w b r) := by
  simp only [FirstLock.rotate,h.power.pose,pa.good.kick,pb.good.kick];split
  · exact h
  · exact h.replace (h.power.turned w _ _)

private theorem shift (h : Leads a b) (pa : Active w a.body) (pb : Active w b.body) (dx : Int) :
    Leads (FirstLock.shift w a dx) (FirstLock.shift w b dx) := by
  simp only [FirstLock.shift,h.power.pose,h.instant w];split
  · exact h
  · rename_i free
    let moved := fun c : Body => {c.moved with spin:=Spin.plain,pose:=b.body.pose.move dx 0}
    have valid (c : Body) (hc : Active w c) (pos : c.pose = b.body.pose) : Active w (moved c) := by
      refine ⟨(Bool.not_eq_true ..).mp free,?_⟩
      simp only [moved,Body.moved,row_side,← pos];exact hc.2
    have power : Power (moved a.body) (moved b.body) :=
      ⟨rfl,rfl,h.power.low,h.power.turns,
        by have := h.power.resets;simp only [moved,Body.moved,cap];omega,h.power.nonneg,h.power.timer⟩
    apply h.replace;apply Power.reset;split
    · exact power.slammed (valid _ pa h.power.pose) (valid _ pb rfl) 41
    · exact power

private theorem swap (h : Leads a b) (w : World) : Leads (FirstLock.swap w a) (FirstLock.swap w b) := by
  simp only [FirstLock.swap,h.held,h.instant w];split
  · exact h
  · split
    · exact ⟨h.power,h.now,h.gravity,h.soft,rfl,h.locked,rfl,h.left,h.right⟩
    · rename_i p _
      let fresh : Body := ⟨p,int p.row-frac 4 100,p.y,.plain,0,0,0,0⟩
      let q := if w.instant b then slam w 41 fresh else fresh
      have zero : q.locking = 0 := by
        dsimp only [q];split
        · exact (TurnMask.slam_history w fresh 41
            (regular_window fresh (interior_regular _ (interior_spawn p)))).timer
        · rfl
      have power : Power q q := ⟨rfl,rfl,Int.le_refl _,Nat.le_refl _,Nat.le_refl _,
        by rw [zero];decide,Int.le_refl _⟩
      exact ⟨power,h.now,h.gravity,h.soft,rfl,h.locked,h.dead,h.left,h.right⟩

theorem pressed (h : Leads a b) (pa : Active w a.body) (pb : Active w b.body) (k : Key) :
    Leads (press w a k) (press w b k) := by
  simp only [press,h.done];split
  · exact h
  · cases k with
    | left | right => exact h.shift pa pb _
    | cw | ccw | half => exact h.rotate pa pb _
    | hold => exact h.swap w
    | soft => exact ⟨h.power,h.now,h.gravity,rfl,h.held,h.locked,h.dead,h.left,h.right⟩
    | drop => simp only [if_pos (Nat.lt_trans (by decide : 0 < 1) h.left),
        if_pos (Nat.lt_trans (by decide : 0 < 1) h.right)];exact h

theorem released (h : Leads a b) (w : World) (k : Key) :
    Leads ((motion w).step a (.release k)) ((motion w).step b (.release k)) := by
  cases k <;> try exact h
  simp only [motion,Motion.step,h.done];split
  · exact h
  · exact ⟨h.power,h.now,h.gravity,rfl,h.held,h.locked,h.dead,h.left,h.right⟩

end Leads

private theorem rounded {m n : Int} (order : m ≤ n) :
    (round m 1).units ≤ (round n 1).units := by
  by_cases positive : 0 ≤ m
  · exact round_le positive order (by decide)
  by_cases negative : n < 0
  · have flip := round_le (by omega : 0 ≤ -n) (Int.neg_le_neg order) (by decide : 0 < 1)
    rw [round_value,round_value,if_neg (by omega),if_neg (by omega),Int.natAbs_neg,Int.natAbs_neg] at flip
    rw [round_value,round_value,if_pos (by omega),if_pos negative];exact Int.neg_le_neg flip
  · rw [round_value,round_value,if_pos (by omega),if_neg negative];omega

variable {w : World} {a b : State}

-- The rate depends on the departure counter, not on the counter
-- after a new low. Compare before entering the descent, and thereafter
-- only compare the two residual distances.
private theorem flight (h : Leads a b) (w : World) (d : Fin 10) :
    (fallDistance w b (duration b d) false).units ≤ (fallDistance w a (duration b d) false).units := by
  let dt := duration b d
  have extra : 0 ≤ (frac 1 2*dt).units := by
    have z := Int.mul_nonneg (by decide : 0 ≤ (frac 1 2).units) (elapsed b d)
    change 0 ≤ (round ((frac 1 2).units*(duration b d).units) scale).units
    rw [round_value,if_neg (by omega)];omega
  have charge : (int (Int.ofNat (b.body.turns.val-30))).units ≤
      (int (Int.ofNat (a.body.turns.val-30))).units := by
    have := h.power.turns
    change (int ↑(b.body.turns.val-30)).units ≤ (int ↑(a.body.turns.val-30)).units
    rw [integral _ (by omega) (by omega),integral _ (by omega) (by omega)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have pos : 0 ≤ (int (Int.ofNat (b.body.turns.val-30))).units := by
    change 0 ≤ (int ↑(b.body.turns.val-30)).units
    rw [integral _ (by omega) (by omega)]
    exact Int.mul_nonneg (by omega) (by decide)
  have added := round_le (Int.mul_nonneg extra pos) (Int.mul_le_mul_of_nonneg_left charge extra)
    (by decide : 0 < scale)
  simp only [fallDistance,h.soft,h.gravity]
  exact rounded (Int.add_le_add_left added _)

private def Claims (a b : State) := b.locked = true → a.locked = true ∧ a.target = b.target

private def contact (w : World) (s : State) (dt : Scalar) (forced : Bool) :=
  let t := s.body.locking+dt
  let next := {s with body:={s.body with locking:=t}}
  if t > 30 || forced || s.body.resets.val ≥ 15 then lock w next else next

private theorem supported_target (p : Active w a.body) (floor : grounded w.board a.body.pose)
    (dt : Scalar) : (lock w {a with body:={a.body with locking:=a.body.locking+dt}}).target = a.target := by
  let next := {a.body with locking:=a.body.locking+dt}
  have stop : slam w 41 next = next := by rw [slam,supported w next p.good floor]
  simp only [State.target,lock,stop]

private theorem blocked_lock (order : Power a.body b.body) (held : a.held = b.held)
    (live : b.locked = false) (pa : Active w a.body) (pb : Active w b.body)
    (floor : grounded w.board b.body.pose) (dt : Scalar) (u v : Bool) (force : v → u) :
    Claims (contact w a dt u) (contact w b dt v) := by
  have timer : (b.body.locking+dt).units ≤ (a.body.locking+dt).units :=
    rounded (Int.add_le_add_right order.timer _)
  have lockBoth : (b.body.locking+dt > 30 || v || b.body.resets.val ≥ 15) = true →
      (a.body.locking+dt > 30 || u || a.body.resets.val ≥ 15) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact Or.imp (Or.imp (fun lt => Int.lt_of_lt_of_le lt timer) force)
      (fun cap => Nat.le_trans cap order.resets)
  have target : a.target = b.target := by simp only [State.target,order.pose,order.spin,held]
  unfold contact;dsimp only
  split <;> split
  · intro _
    exact ⟨rfl,(supported_target pa (by rwa [order.pose]) dt).trans
      (target.trans (supported_target pb floor dt).symm)⟩
  · intro locked;rw [show b.locked = true from locked] at live;cases live
  · rename_i no yes;exact False.elim (no (lockBoth yes))
  · intro locked;rw [show b.locked = true from locked] at live;cases live

private theorem exhausted (s : State) (live : s.locked = false) (w : World) (n : Nat)
    (dt d : Scalar) (forced : Bool) : (descend w dt forced n (d-d) s).locked = false := by
  have zero : d-d ≤ 0 := by
    change (round (d.units-d.units) 1).units ≤ (0:Scalar).units
    rw [Int.sub_self];decide
  cases n with
  | zero => exact live
  | succ n => rw [descend,if_pos zero];exact live

-- A partial probe in open air can change rows, but it consumes the
-- whole remaining distance. It cannot produce a lock. Every successful
-- probe on the way to a natural lock is therefore a whole-row probe.
private theorem descent (order : Power a.body b.body) (held : a.held = b.held)
    (live : b.locked = false) (pa : Active w a.body) (pb : Active w b.body)
    (dt : Scalar) (n : Nat) (x y : Scalar) (faster : y.units ≤ x.units) :
    Claims (descend w dt false n x a) (descend w dt false n y b) := by
  induction n generalizing a b x y with
  | zero => intro yes;rw [show b.locked = true from yes] at live;cases live
  | succ n ih =>
    by_cases stopped : y ≤ 0
    · conv => arg 2;rw [descend,if_pos stopped]
      intro yes;rw [yes] at live;cases live
    have running : ¬ x ≤ 0 := fun bad => stopped (Int.le_trans faster bad)
    rw [descend,if_neg running,descend,if_neg stopped]
    dsimp only
    cases floor : grounded w.board b.body.pose with
    | true =>
      rw [supported w a.body pa.good (by rwa [order.pose]),supported w b.body pb.good floor]
      exact blocked_lock order held live pa pb floor dt false false id
    | false =>
      by_cases short : y < 1
      · obtain ⟨c,e,_⟩ := clear_step pb floor y (Int.lt_of_not_ge stopped) (Int.le_of_lt short)
        rw [if_pos short,e]
        intro locked
        have off := exhausted {b with body:=Timed.erased b.body c} live w n dt y false
        rw [show (descend w dt false n (y-y) {b with body:=Timed.erased b.body c}).locked = true
          from locked] at off;cases off
      have full : ¬ x < 1 := fun lt => short (Int.lt_of_le_of_lt faster lt)
      obtain ⟨p,q,hp,hq,pp,pq,next,fell,fell'⟩ := order.row pa pb floor
      simp only [if_neg short,if_neg full,hp,hq,(beq_eq_false_iff_ne ..).mpr fell,
        (beq_eq_false_iff_ne ..).mpr fell',Bool.false_eq_true,if_false]
      have distance : (y-1).units ≤ (x-1).units := rounded (Int.sub_le_sub_right faster _)
      exact ih (a:={a with body:={p with spin:=.plain}}) (b:={b with body:={q with spin:=.plain}})
        next.erased held live pp pq _ _ distance

theorem Leads.waited (h : Leads a b) (pa : Active w a.body) (pb : Active w b.body)
    (d : Fin 10) (active : b.done = false) (legal : legalCut b d) (locked : (FirstLock.gravity w b d).locked) :
    (FirstLock.gravity w a d).locked = true ∧ (FirstLock.gravity w a d).now = (FirstLock.gravity w b d).now ∧
    (FirstLock.gravity w a d).target = (FirstLock.gravity w b d).target := by
  have live : b.locked = false := by simp [State.done] at active;exact active.1
  have tick : endTick a d = endTick b d := by simp only [endTick,h.now]
  have same : legalCut a d = legalCut b d := by simp only [legalCut,tick,h.now]
  have time : duration a d = duration b d := by simp only [duration,tick,h.now]
  have clock : (FirstLock.gravity w a d).now = (FirstLock.gravity w b d).now := by
    apply Fin.ext
    rw [gravity_clock _ _ _ (h.done.trans active) (same.trans legal),gravity_clock _ _ _ active legal,tick]
  let advance := fun s : State => {s with now:=Fin.ofNat' (endTick b d) (by decide),safe:=cap 7 (s.safe.val-1)}
  let force := fun s : State => s.body.resets.val ≥ 15 && grounded w.board s.body.pose
  let travel := fun s : State => fallDistance w s (duration b d) (force s)
  have hit : Claims (descend w (duration b d) (force a) 41 (travel a) (advance a))
      (descend w (duration b d) (force b) 41 (travel b) (advance b)) := by
    by_cases must : force a = true
    · have floor := ((Bool.and_eq_true ..).mp must).2
      have floor' : grounded w.board b.body.pose := by rw [← h.power.pose];exact floor
      have pos : ¬travel a ≤ 0 := by dsimp only [travel];rw [must,← time];exact forced_positive w a d
      rw [descend,if_neg pos,descend]
      by_cases stop : travel b ≤ 0
      · rw [if_pos stop];intro yes;rw [show b.locked = true from yes] at live;cases live
      rw [if_neg stop];dsimp only
      rw [supported w a.body pa.good floor,supported w b.body pb.good floor']
      exact blocked_lock (a:=advance a) (b:=advance b) h.power h.held live pa pb floor' _
        (force a) (force b) (fun _ => must)
    · have low : force b = false := by
        apply Bool.eq_false_iff.mpr;intro bad
        obtain ⟨enough,floor⟩ := (Bool.and_eq_true ..).mp bad
        exact must ((Bool.and_eq_true ..).mpr ⟨decide_eq_true
          (Nat.le_trans (of_decide_eq_true enough) h.power.resets),by rwa [h.power.pose]⟩)
      dsimp only [travel];rw [low,(Bool.eq_false_iff ..).mpr must]
      exact descent (a:=advance a) (b:=advance b) h.power h.held live pa pb _ 41 _ _ (flight h w d)
  have result : Claims (FirstLock.gravity w a d) (FirstLock.gravity w b d) := by
    simp only [FirstLock.gravity,h.done,active,same,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,
      if_false,tick,time]
    split <;> exact hit
  exact ⟨(result locked).1,clock,(result locked).2⟩

theorem still_safe (s : State) (w : World) (d : Fin 10) (safe : 1 < s.safe.val)
    (active : s.done = false) (legal : legalCut s d) : 0 < (gravity w s d).safe.val := by
  simp only [gravity,active,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split <;> simp only [(Timed.fixed_clock ..).2,cap] <;> omega

-- A synchronized agenda layer also synchronizes gravity. The frame
-- boundary is unavoidable and applies the increment after its fall.
private def frame (s : State) := max (s.now.val/50) 7200
private def rate (g : Scalar) : Nat → Scalar
  | 0 => g
  | n+1 => rate g n + increment

private theorem rate_at (w : World) (s : State) (l : List Action) :
    let q := l.foldl (motion w).step s
    q.gravity = rate s.gravity (frame q-frame s) := by
  have inv (p : State) (lo : frame s ≤ frame p)
      (old : p.gravity = rate s.gravity (frame p-frame s)) (a : Action) :
      let q := (motion w).step p a
      frame s ≤ frame q ∧ q.gravity = rate s.gravity (frame q-frame s) := by
    cases a with
    | press k =>
      have same : (press w p k).gravity = p.gravity := by
        unfold press;split
        · rfl
        · cases k <;> simp only [shift,rotate,swap,lock] <;> repeat' first | rfl | split
      simp only [motion,Motion.step,frame,press_clock,same];exact ⟨lo,old⟩
    | release k =>
      cases k <;> try exact ⟨lo,old⟩
      simp only [motion,Motion.step];split <;> exact ⟨lo,old⟩
    | wait d =>
      change frame s ≤ frame (gravity w p d) ∧
        (gravity w p d).gravity = rate s.gravity (frame (gravity w p d)-frame s)
      cases active : p.done with
      | true => simp [gravity,active,lo,old]
      | false =>
        cases legal : legalCut p d with
        | false => simp [gravity,legal,lo,old]
        | true =>
          have upper := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
          have later := endTick_later p d
          unfold frame at lo old ⊢
          rw [gravity_clock _ _ _ active legal]
          refine ⟨by omega,?_⟩
          simp only [gravity,active,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
          split
          · rename_i yes
            simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
            rw [show max (endTick p d/50) 7200-max (s.now.val/50) 7200 =
              max (p.now.val/50) 7200-max (s.now.val/50) 7200+1 by omega,rate]
            exact congrArg (·+increment) old
          · rename_i no
            simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at no
            rw [(Timed.fixed_clock ..).1,show max (endTick p d/50) 7200 = max (p.now.val/50) 7200 by omega]
            exact old
  suffices ∀ p : State, frame s ≤ frame p → p.gravity = rate s.gravity (frame p-frame s) →
      (l.foldl (motion w).step p).gravity = rate s.gravity (frame (l.foldl (motion w).step p)-frame s) from
    this s (Nat.le_refl _) (by rw [Nat.sub_self,rate])
  induction l with
  | nil => exact fun _ _ eq => eq
  | cons a tail ih =>
    intro p lo old
    obtain ⟨next,ok⟩ := inv p lo old a
    exact ih _ next ok

theorem same_rate (w : World) (root : State) (left right : List Action)
    (x : left.foldl (motion w).step root = a) (y : right.foldl (motion w).step root = b)
    (now : a.now = b.now) : a.gravity = b.gravity := by
  subst a b
  rw [rate_at,rate_at w root right]
  simp only [frame,now]

end FirstLock.Natural
