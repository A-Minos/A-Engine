import FreeRow
import Phase

/- A sweep fixes the outstanding signatures and the last admissible cut.
   Priorities are absolute beats; subtracting the root beat gives the
   Rust bucket index. The physical clock stays on each state. -/
namespace FirstLock.Agenda
open Dominance TurnTravel

structure Window where
  world : World
  root : Game
  goals : Spatial.Signature → Bool
  first : Nat
  last : Nat
  allows : State → Nat → Bool
  holdOnly : Nat → Bool
  knownColumn : State → Bool
  freeRows : FreeRow.Rows world := FreeRow.empty world

def here (s : State) := s.now.val / 5

def play (w : World) (s : State) (l : List Action) := l.foldl (motion w).step s

def Window.Earned (u : Window) (s : State) (t : Nat) :=
  s.locked = true ∧ u.goals s.target.key ∧ here s = t

def Window.Win (u : Window) (s : State) (l : List Action) (t : Nat) := u.Earned (play u.world s l) t

open Window

-- Proof measure, not a scheduling cost. Soft selection is part of an
-- edge; the final hard drop is a test at the vertex. Thus replacing a
-- natural lock by a wait and a drop does not lengthen a continuation.
def price : Action → Nat
  | .press .drop | .press .soft | .release _ => 0
  | _ => 1

def cost : List Action → Nat
  | [] => 0
  | a::l => price a + cost l

variable {u : Window} {a b : State} {l : List Action} {t : Nat}

theorem lower (w : World) (s : State) (xs : List Action) : here s ≤ here (play w s xs) := by
  have h := clock_lower w s xs
  unfold here play;omega

theorem Window.Win.after (h : u.Win b l t) : here b ≤ t :=
  Nat.le_trans (lower u.world b l) (Nat.le_of_eq h.2.2)

private theorem square_win (u : Window) (s : State) (l : List Action) (t : Nat) :
    u.Win s.square l t ↔ u.Win s l t := by
  have same (x : State) : u.Earned x.square t ↔ u.Earned x t := by
    simp only [Earned,square_key];rfl
  unfold Win play
  rw [← same,square_run,same]

private theorem ahead_win (u : Window) (a b : State) (h : Ahead a b)
    (gate : b.safe.val = 0 → a.safe.val = 0) (l : List Action) (win : u.Win b l t) :
    ∃ k, cost k ≤ cost l ∧ u.Win a k t := by
  induction l generalizing a b with
  | nil =>
    refine ⟨[],Nat.le_refl _,?_⟩
    change u.Earned a t
    change u.Earned b t at win
    simpa only [Earned,h.locked,h.target,here,h.now] using win
  | cons action tail ih =>
    have matchNow {x y : State} (z : Ahead x y) (paid : u.Earned y t) : u.Earned x t := by
      simpa only [Earned,z.locked,z.target,here,z.now] using paid
    cases active : b.done with
    | true =>
      unfold Win play at win;rw [stopped _ _ _ active] at win
      exact ⟨[],Nat.zero_le _,matchNow h win⟩
    | false =>
      have step (same : Ahead ((motion u.world).step a action) ((motion u.world).step b action))
          (ok : ((motion u.world).step b action).safe.val = 0 →
            ((motion u.world).step a action).safe.val = 0) :
          ∃ k, cost k ≤ cost (action::tail) ∧ u.Win a k t := by
        obtain ⟨k,le,paid⟩ := ih _ _ same ok win
        exact ⟨action::k,Nat.add_le_add_left le _,paid⟩
      cases action with
      | release k =>
        apply step (h.released u.world k)
        cases k <;> try exact gate
        simp only [motion,Motion.step,h.done,active,Bool.false_eq_true,if_false];exact gate
      | press k =>
        by_cases drop : k = .drop
        · subst k
          change u.Earned (play u.world (press u.world b .drop) tail) t at win
          by_cases off : b.safe.val > 0
          · rw [show press u.world b .drop = b by simp [press,active,off]] at win
            obtain ⟨k,le,paid⟩ := ih a b h gate win
            exact ⟨k,by simpa [cost,price] using le,paid⟩
          · have safe := gate (by omega)
            unfold play at win
            rw [show press u.world b .drop = lock u.world b by simp [press,active,off],
              stopped u.world (lock u.world b) tail rfl] at win
            refine ⟨[.press .drop],Nat.zero_le _,?_⟩
            change u.Earned (press u.world a .drop) t
            rw [show press u.world a .drop = lock u.world a by simp [press,h.done,active,safe]]
            exact matchNow (h.lockedBoth u.world) win
        · apply step (h.pressed u.world k drop)
          simp only [motion,Motion.step,(Timed.press_safety _ a (h.done.trans active) k).1,
            (Timed.press_safety _ b active k).1]
          exact gate
      | wait d =>
        cases ok : legalCut b d with
        | false =>
          have cut : legalCut a d = false := by simpa only [legalCut,endTick,h.now] using ok
          apply step <;> simp only [motion,Motion.step,gravity,cut,ok,Bool.not_false,
            Bool.or_true,if_true] <;> assumption
        | true =>
          obtain ⟨ready,next|⟨on,locked,time,target⟩⟩ := waited h u.world d active ok
          · exact step next (fun _ => ready)
          · change u.Earned (tail.foldl (motion u.world).step (gravity u.world b d)) t at win
            rw [stopped _ _ _ (by simp [State.done,locked])] at win
            refine ⟨[.wait d,.press .drop],by simp [cost,price];omega,?_⟩
            change u.Earned (press u.world (gravity u.world a d) .drop) t
            rw [show press u.world (gravity u.world a d) .drop = lock u.world (gravity u.world a d)
                by simp [press,on,ready]]
            exact ⟨rfl,by rw [target];exact win.2.1,
              (congrArg (fun n : Word => n.val/5) time).trans win.2.2⟩

-- At the window end only same-time actions remain. Boundary nodes keep
-- y and total, hence use Terminal.instant_trim. Two regular nodes can
-- also differ in phase and kick count: their whole probes follow the
-- same ray, and the chosen kick and Spin depend only on geometry.
private structure View (a b : State) : Prop where
  pose : a.body.pose = b.body.pose
  spin : a.body.spin = b.body.spin
  now : a.now = b.now
  gravity : a.gravity = b.gravity
  soft : a.soft = b.soft
  held : a.held = b.held
  safe : a.safe = b.safe
  locked : a.locked = b.locked
  dead : a.dead = b.dead

private theorem View.done (h : View a b) : a.done = b.done := by simp only [State.done,h.locked,h.dead]

private theorem View.earned (h : View a b) (paid : u.Earned b t) : u.Earned a t := by
  simpa only [Earned,State.target,h.pose,h.spin,h.held,h.locked,here,h.now] using paid

theorem ray (w : World) (x : Body) (h : Active w x) (n : Nat) :
    (slam w n x).pose = Spatial.ray w.board n x.pose ∧ (slam w n x).spin = x.spin := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [slam,Spatial.ray]
    cases floor : grounded w.board x.pose with
    | true =>
      rw [supported w x h.good floor 1,if_pos rfl];exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨y,e,valid,spin,⟨bad,_⟩|⟨pos,_⟩⟩ := clear_step h floor 1 (by decide) (by decide)
      · exact False.elim (bad rfl)
      rw [e,if_neg (by decide)]
      obtain ⟨p,s⟩ := ih y valid
      rw [pos] at p
      exact ⟨p,s.trans spin⟩

variable {w : World}

private theorem View.instant (h : View a b) (w : World) : w.instant a = w.instant b := by
  simp only [World.instant,h.gravity,h.soft]

private theorem View.rotate (h : View a b) (p : Active w a.body) (q : Active w b.body) (r : Rotation) :
    View (rotate w a r) (rotate w b r) := by
  simp only [FirstLock.rotate,h.pose,p.good.kick,q.good.kick]
  split
  · exact h
  · refine ⟨?_,?_,h.now,h.gravity,h.soft,h.held,h.safe,h.locked,h.dead⟩ <;>
      simp only [Body.turn,(after_delay _).1,(after_delay _).2.1]

private theorem View.shift (h : View a b) (p : Active w a.body) (q : Active w b.body) (dx : Int) :
    View (shift w a dx) (shift w b dx) := by
  simp only [FirstLock.shift,h.pose,h.instant w]
  split
  · exact h
  · rename_i free
    let dest := b.body.pose.move dx 0
    let moved (c : Body) := {c.moved with spin:=Spin.plain,pose:=dest}
    have valid (c : Body) (hc : Active w c) (pos : c.pose = b.body.pose) : Active w (moved c) := by
      refine ⟨(Bool.not_eq_true ..).mp free,?_⟩
      simp only [moved,dest,Body.moved,row_side,← pos]
      exact hc.2
    have x := ray w _ (valid a.body p h.pose) 41
    have y := ray w _ (valid b.body q rfl) 41
    refine ⟨?_,?_,h.now,h.gravity,h.soft,h.held,h.safe,h.locked,h.dead⟩
    · simp only [(after_delay _).1];split
      · exact x.1.trans y.1.symm
      · rfl
    · simp only [(after_delay _).2.1];split
      · exact x.2.trans y.2.symm
      · rfl

private theorem View.press (h : View a b) (p : Active w a.body) (q : Active w b.body) (k : Key) :
    View (press w a k) (press w b k) := by
  simp only [FirstLock.press,h.done];split
  · exact h
  · cases k with
    | left | right => exact h.shift p q _
    | cw | half | ccw => exact h.rotate p q _
    | soft => exact ⟨h.pose,h.spin,h.now,h.gravity,rfl,h.held,h.safe,h.locked,h.dead⟩
    | hold =>
      simp only [swap,h.held,h.instant w];split
      · exact h
      · split
        · exact ⟨h.pose,h.spin,h.now,h.gravity,h.soft,rfl,h.safe,h.locked,rfl⟩
        · exact ⟨rfl,rfl,h.now,h.gravity,h.soft,rfl,h.safe,h.locked,h.dead⟩
    | drop =>
      simp only [h.safe];split
      · exact h
      · have x := ray w a.body p 41
        have y := ray w b.body q 41
        rw [h.pose,h.spin] at x
        exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm,h.now,h.gravity,h.soft,h.held,h.safe,rfl,h.dead⟩

private def Twin (w : World) (a b : State) :=
  a.trim = b.trim ∨ (View a b ∧ Active w a.body ∧ Active w b.body)

private theorem Twin.view (h : Twin w a b) : View a b := by
  rcases h with eq | ⟨v,_⟩
  · exact ⟨congrArg (fun s => s.body.pose) eq,congrArg (fun s => s.body.spin) eq,
      congrArg (fun s => s.now) eq,congrArg (fun s => s.gravity) eq,congrArg (fun s => s.soft) eq,
      congrArg (fun s => s.held) eq,congrArg (fun s => s.safe) eq,
      congrArg (fun s => s.locked) eq,congrArg (fun s => s.dead) eq⟩
  · exact v

private theorem instant_wait (w : World) (s : State) (d : Fin 10)
    (bound : here (gravity w s d) ≤ here s) : gravity w s d = s := by
  cases on : s.done
  · cases ok : legalCut s d
    · simp [gravity,ok]
    · unfold here at bound;rw [gravity_clock w s d on ok] at bound
      unfold endTick at bound;omega
  · simp [gravity,on]

private theorem terminal (h : Twin u.world a b) (win : u.Win b l t) (now : t = here b) :
    u.Win a l t ∧ (b.done = false → b.safe.val = 0) := by
  induction l generalizing a b with
  | nil =>
    refine ⟨h.view.earned win,fun live => ?_⟩
    have yes : b.locked = true := win.1
    simp [State.done,yes] at live
  | cons x l ih =>
    let p := (motion u.world).step a x
    let q := (motion u.world).step b x
    have tail : u.Win q l t := win
    have same : t = here q := by
      have up := tail.after
      have low : here b ≤ here q := lower u.world b [x]
      omega
    have valid : Twin u.world p q := by
      have v := h.view
      cases x with
      | wait d =>
        have stayed : gravity u.world b d = b := instant_wait _ _ _ (Nat.le_of_eq (same.symm.trans now))
        have also : gravity u.world a d = a := by
          cases on : b.done
          · cases ok : legalCut b d
            · have cut : legalCut a d = false := by simpa only [legalCut,endTick,v.now] using ok
              simp [gravity,cut]
            · have later := endTick_later b d
              rw [← gravity_clock u.world b d on ok,stayed] at later;omega
          · simp [gravity,v.done,on]
        dsimp only [p,q,motion,Motion.step];rw [stayed,also];exact h
      | press k =>
        rcases h with eq|⟨_,ha,hb⟩
        · left
          change (press u.world a k).trim = (press u.world b k).trim
          rw [← instant_trim,eq,instant_trim]
        · exact Or.inr ⟨v.press ha hb k,(path u.world a [.press k] ha).1,(path u.world b [.press k] hb).1⟩
      | release k =>
        cases k <;> try exact h
        dsimp only [p,q,motion,Motion.step];rw [v.done];split
        · exact h
        · rcases h with eq|⟨_,ha,hb⟩
          · exact Or.inl (congrArg (fun s : State => {s with soft:=false}) eq)
          · exact Or.inr ⟨⟨v.pose,v.spin,v.now,v.gravity,rfl,v.held,v.safe,v.locked,v.dead⟩,ha,hb⟩
    obtain ⟨finish,gate⟩ := ih valid tail same
    refine ⟨finish,fun live => ?_⟩
    have locked : q.locked = true ∨ q.done = false := by
      cases eq : q.done
      · exact .inr rfl
      · have done : u.Earned q t := by
          unfold Win play at tail;rw [stopped _ _ _ eq] at tail;exact tail
        exact .inl done.1
    cases x with
    | press k =>
      obtain ⟨safe,hard⟩ := Timed.press_safety u.world b live k
      rcases locked with yes|on
      · exact hard yes
      · rw [← safe];exact gate on
    | wait d =>
      have stayed : gravity u.world b d = b := instant_wait _ _ _ (Nat.le_of_eq (same.symm.trans now))
      dsimp only [q,motion,Motion.step] at gate;rw [stayed] at gate;exact gate live
    | release k =>
      cases k <;> try exact gate live
      dsimp only [q,motion,Motion.step] at gate
      rw [if_neg (by simp [live])] at gate
      exact gate live

theorem Window.Win.same_time_safe (win : u.Win b l (here b)) (live : b.done = false) :
    b.safe.val = 0 :=
  (terminal (a:=b) (.inl rfl) win rfl).2 live

-- The final positive wait has to lock on its own. Otherwise a
-- successful terminal suffix would require the expired safety count
-- ruled out by still_safe. All preceding keys are replayed unchanged.
theorem natural (h : Natural.Leads a b) (pa : Active u.world a.body) (pb : Active u.world b.body)
    (win : u.Win b l t) (bound : t ≤ here b+1) :
    (play u.world a l).locked = true ∧ (play u.world a l).now = (play u.world b l).now ∧
    (play u.world a l).target = (play u.world b l).target := by
  induction l generalizing a b with
  | nil => exact ⟨h.locked.trans win.1,h.now,h.target⟩
  | cons action tail ih =>
    have paid : u.Win ((motion u.world).step b action) tail t := win
    have step (next : Natural.Leads ((motion u.world).step a action) ((motion u.world).step b action)) :
        (play u.world a (action::tail)).locked = true ∧
        (play u.world a (action::tail)).now = (play u.world b (action::tail)).now ∧
        (play u.world a (action::tail)).target = (play u.world b (action::tail)).target := by
      have later : here b ≤ here ((motion u.world).step b action) := lower u.world b [action]
      exact ih next (path u.world a [action] pa).1 (path u.world b [action] pb).1 paid (by omega)
    cases action with
    | press k => exact step (h.pressed pa pb k)
    | release k => exact step (h.released u.world k)
    | wait d =>
      cases live : b.done with
      | true => apply step;simpa [motion,Motion.step,gravity,h.done,live] using h
      | false =>
        cases legal : legalCut b d with
        | false =>
          have bad : legalCut a d = false := by simpa only [legalCut,endTick,h.now] using legal
          apply step;simpa [motion,Motion.step,gravity,bad,legal] using h
        | true =>
          let q := gravity u.world b d
          have arrive : here q = here b+d.val+1 := by
            simp only [q,here,gravity_clock _ _ _ live legal,endTick];omega
          have later : here q ≤ t := paid.after
          have atEnd : t = here q := by omega
          have locked : q.locked = true := by
            cases off : q.done with
            | false =>
              have zero := (terminal (a:=q) (.inl rfl) paid atEnd).2 off
              have safe : 0 < q.safe.val := Natural.still_safe b u.world d h.right live legal
              omega
            | true =>
              change u.Win q tail t at paid
              unfold Win play at paid;rw [stopped _ _ _ off] at paid
              exact paid.1
          obtain ⟨lockA,time,target⟩ := h.waited pa pb d live legal locked
          have endA : play u.world a (.wait d::tail) = gravity u.world a d :=
            stopped u.world (gravity u.world a d) tail (by simp [State.done,lockA])
          have endB : play u.world b (.wait d::tail) = q :=
            stopped u.world q tail (by simp [State.done,locked])
          rw [endA,endB]
          exact ⟨lockA,time,target⟩

def sync (soft : Bool) : Action := if soft then .press .soft else .release .soft

private theorem sync_step (w : World) (s : State) (live : s.done = false) (v : Bool) :
    (motion w).step s (sync v) = {s with soft:=v} := by
  cases v <;> simp [sync,motion,Motion.step,press,live]

private theorem sync_free (v : Bool) : price (sync v) = 0 := by cases v <;> rfl

private instance (x : Body) : Decidable (Regular x) := by unfold Regular;dsimp only;infer_instance

private def Window.naturalOnly (u : Window) (s : State) :=
  here s+1 = u.last ∧ 1 < s.safe.val ∧ Regular s.body

private instance (u : Window) (s : State) : Decidable (u.naturalOnly s) := by
  unfold naturalOnly;infer_instance

-- Natural-only arrivals share a separate Pareto table by pose, Spin
-- and Hold. The ordinary exact table still requires equal safety and
-- uses the upper 40 height bits only at grid-eligible roots.
def Window.shadows (u : Window) (a b : State) :=
  let x := {a.square with soft:=b.soft}
  let y := b.square
  if here b = u.last then
    x.trim = y.trim ∨ (x.now = y.now ∧ x.gravity = y.gravity ∧ x.safe = y.safe ∧
      x.target = y.target ∧ Regular x.body ∧ Regular y.body)
  else if u.naturalOnly a ∨ u.naturalOnly b then
    u.naturalOnly a ∧ u.naturalOnly b ∧ x.now = y.now ∧ x.target = y.target ∧
    signed x.body.low ≤ signed y.body.low ∧ y.body.turns.val ≤ x.body.turns.val ∧
    y.body.resets.val ≤ x.body.resets.val ∧ y.body.locking.units ≤ x.body.locking.units
  else
    {x with body:={x.body with y:=y.body.y,resets:=y.body.resets}} = y ∧
    Phase.matchKey u.world u.last u.root.1 x.body.y y.body.y ∧
    (x.body.resets = y.body.resets ∨ (y.safe.val ≤ 1 ∧ Regular y.body ∧
      x.body.resets.val ≤ y.body.resets.val) ∨
    (1 < y.safe.val ∧ here b+2 ≤ u.last ∧ Regular y.body ∧ y.body.low = y.body.pose.y ∧
      y.body.locking.units = 0 ∧ u.freeRows.free y.target ∧ (u.freeRows.mandatory → 20 ≤ y.gravity) ∧
      x.body.resets.val ≤ y.body.resets.val))

instance (u : Window) (a b : State) : Decidable (u.shadows a b) := by
  if h : here b = u.last then
    simp only [shadows,h,if_true];infer_instance
  else if n : u.naturalOnly a ∨ u.naturalOnly b then
    simp only [shadows,h,n,if_false,if_true];infer_instance
  else
    simp only [shadows,h,n,if_false];infer_instance

-- The scheduler keeps old items for expansion. The separate visit
-- index can forget an item dominated by a new arrival without changing
-- the answer to any subsequent lookup in the natural-only table.
private theorem natural_trans {c : State} (last : u.naturalOnly c)
    (ab : u.shadows a b) (bc : u.shadows b c) : u.shadows a c := by
  have before : here c ≠ u.last := by have := last.1;omega
  simp only [shadows,before,last,or_true,if_false,if_true] at bc ⊢
  obtain ⟨old,_,t,cells,low,turns,resets,timer⟩ := bc
  have first : here b ≠ u.last := by have := old.1;omega
  simp only [shadows,first,old,or_true,if_false,if_true] at ab
  obtain ⟨new,_,t',cells',low',turns',resets',timer'⟩ := ab
  exact ⟨new,trivial,t'.trans t,cells'.trans cells,Int.le_trans low' low,
    Nat.le_trans turns turns',Nat.le_trans resets resets',Int.le_trans timer timer'⟩

theorem natural_retain (row : List State) (fresh query : State)
    (last : here query+1 = u.last) (safe : 1 < query.safe.val) (reg : Regular query.body) :
    let kept := row.filter fun old => !decide (u.shadows fresh old)
    (fresh::kept).any (fun s => decide (u.shadows s query)) =
      (fresh::row).any (fun s => decide (u.shadows s query)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_cons,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨s,eq|⟨mem,_⟩,h⟩
    · exact ⟨s,.inl eq,h⟩
    · exact ⟨s,.inr mem,h⟩
  · rintro ⟨s,eq|mem,h⟩
    · exact ⟨s,.inl eq,h⟩
    · by_cases better : u.shadows fresh s
      · exact ⟨fresh,.inl rfl,natural_trans ⟨last,safe,reg⟩ better h⟩
      · exact ⟨s,.inr ⟨mem,by simp [better]⟩,h⟩

def Window.reached (u : Window) (s : State) := ∃ l, play u.world u.root.1 l = s

def Window.paid (u : Window) (s : State) := s.locked && u.goals s.target.key

-- Only times not already beaten by another real tape must survive.
-- No candidate is postulated: frontier below descends to such a tape
-- from any given witness, by well-founded induction on its time.
def Window.Need (u : Window) (t : Nat) :=
  ∀ l r, u.Win u.root.1 l r → t ≤ r

def Window.mustHold (u : Window) (s : State) :=
  !s.held && u.holdOnly (u.last-here s)

def departure (s : State) : Action → Prop
  | .press .drop => s.safe.val = 0
  | .wait d => legalCut s d
  | _ => False

-- Independent obligations of the physics, earlier windows and reverse
-- labels. The starting floor comes from prior misses and next_cut;
-- it can be strictly earlier than every actual hit. Zero remaining time
-- covers same-cut taps and a hard drop, not a mandatory positive fall.
-- Neither monotonic labels nor a witness at the window end are assumed.
structure Sound (u : Window) : Prop where
  live : u.root.1.done = false
  aligned : u.root.1.now.val % 5 = 0
  range : here u.root.1 ≤ u.first ∧ u.first ≤ u.last
  floor : ∀ l t, u.Win u.root.1 l t → u.first ≤ t
  legal : ∀ s, u.reached s → s.done = false → here s ≤ u.last →
    blocked u.world.board s.body.pose = false ∧ 0 ≤ s.body.locking.units
  now : ∀ s, u.reached s → s.done = false → here s ≤ u.last →
    ∀ l, u.Win s l (here s) → u.Need (here s) → u.allows s 0
  later : ∀ s, u.reached s → s.done = false → ∀ l t, u.Win s l t → u.Need t → here s < t →
    ∀ c, t ≤ c → c ≤ u.last → u.allows s (c-here s)
  hold : ∀ s, u.reached s → s.done = false → u.mustHold s →
    ∀ a l t, departure s a → u.Win s (a::l) t → u.Need t → t ≤ u.last → False

private theorem free_square (w : World) (s : State) (h : blocked w.board s.body.pose = false) :
    blocked w.board s.square.body.pose = false := by
  change blocked w.board s.body.pose.square = false
  simp only [blocked,square_cells];exact h

-- Exact duplicate, reset improvement or terminal projection: each
-- replacement preserves the remaining beat AND does not increase cost.
-- This last fact prevents circular reasoning about already-popped nodes.
theorem replace (ok : Sound u) (prior : u.reached a) (active : a.done = false)
    (arrived : u.reached b) (live : b.done = false) (seen : u.shadows a b)
    (win : u.Win b l t) (endOk : t ≤ u.last) :
    ∃ k, cost k ≤ cost l ∧ u.Win a k t := by
  let x := {a.square with soft:=b.soft}
  let y := b.square
  have goal : u.Win y l t := (square_win ..).mpr win
  have within := Nat.le_trans win.after endOk
  have main : ∃ k, cost k ≤ cost l ∧ u.Win x k t := by
    unfold shadows at seen;dsimp only at seen
    split at seen
    · rename_i last
      have pair : Twin u.world x y := by
        rcases seen with eq|⟨time,g,safe,target,reg,reg'⟩
        · exact .inl eq
        · have a0 : a.locked = false ∧ a.dead = false := by simpa [State.done] using active
          have b0 : b.locked = false ∧ b.dead = false := by simpa [State.done] using live
          have before : here a ≤ u.last := by
            unfold here;rw [show a.now = b.now from time];exact within
          exact Or.inr ⟨⟨congrArg Target.pose target,congrArg Target.spin target,time,g,rfl,
            congrArg Target.held target,safe,a0.1.trans b0.1.symm,a0.2.trans b0.2.symm⟩,
            regular_active (free_square _ a (ok.legal _ prior active before).1) reg,
            regular_active (free_square _ b (ok.legal _ arrived live within).1) reg'⟩
      have same : t = here b := by have := win.after;omega
      exact ⟨l,Nat.le_refl _,(terminal pair goal same).1⟩
    · split at seen
      · obtain ⟨⟨lastA,safeA,regA⟩,⟨lastB,safeB,regB⟩,time,target,low,turns,resets,timer⟩ := seen
        have a0 : a.locked = false ∧ a.dead = false := by simpa [State.done] using active
        have b0 : b.locked = false ∧ b.dead = false := by simpa [State.done] using live
        have g : a.gravity = b.gravity := by
          obtain ⟨p,left⟩ := prior
          obtain ⟨q,right⟩ := arrived
          exact Natural.same_rate u.world u.root.1 p q left right time
        have power : Natural.Power x.body y.body :=
          ⟨congrArg Target.pose target,congrArg Target.spin target,low,turns,resets,
            (ok.legal _ arrived live within).2,timer⟩
        have ahead : Natural.Leads x y :=
          ⟨power,time,g,rfl,congrArg Target.held target,a0.1.trans b0.1.symm,
            a0.2.trans b0.2.symm,safeA,safeB⟩
        have pa : Active u.world x.body :=
          regular_active (free_square _ a (ok.legal _ prior active (by omega)).1) regA
        have pb : Active u.world y.body :=
          regular_active (free_square _ b (ok.legal _ arrived live within).1) regB
        obtain ⟨locked,clock,hit⟩ := natural ahead pa pb goal
          (by change t ≤ here b+1;omega)
        exact ⟨l,Nat.le_refl _,locked,by rw [hit];exact goal.2.1,
          by unfold here;rw [clock];exact goal.2.2⟩
      obtain ⟨eq,key,count⟩ := seen
      let z := {x with body:={x.body with y:=y.body.y}}
      have recover (paid : ∃ k, cost k ≤ cost l ∧ u.Win z k t) :
          ∃ k, cost k ≤ cost l ∧ u.Win x k t := by
        obtain ⟨k,le,run⟩ := paid
        have time : a.now = b.now := congrArg (fun s => s.now) eq
        have row : a.body.pose.row = b.body.pose.row := congrArg (fun s => s.body.pose.row) eq
        have same := Phase.replay u.world u.last u.root.1 a b ok.aligned prior arrived time row key k
          (Nat.le_trans (Nat.le_of_eq run.2.2) endOk)
        change (play u.world x k).now = (play u.world z k).now ∧
          (play u.world x k).locked = (play u.world z k).locked ∧
          (play u.world x k).target = (play u.world z k).target at same
        exact ⟨k,le,by simpa only [Win,Earned,here,same.1,same.2.1,same.2.2] using run⟩
      apply recover
      rcases count with resets|⟨safe,reg,le⟩|⟨_,_,reg,low,timer,free,fast,_⟩
      · have ident : z = y := by
          change ({z with body:={z.body with resets:=y.body.resets}} : State) = y at eq
          change z.body.resets = y.body.resets at resets
          rw [← resets] at eq;exact eq
        exact ⟨l,Nat.le_refl _,by rwa [ident]⟩
      · have timer : a.body.locking = b.body.locking := congrArg (fun s => s.body.locking) eq
        have body : Better z.body y.body :=
          ⟨congrArg (fun s => s.body.pose) eq,congrArg (fun s => s.body.y) eq,
            congrArg (fun s => s.body.low) eq,congrArg (fun s => s.body.spin) eq,
            congrArg (fun s => s.body.turns) eq,congrArg (fun s => s.body.total) eq,le,
            by change 0 ≤ a.body.locking.units;rw [timer];exact (ok.legal _ arrived live within).2,
            by change a.body.locking.units ≤ b.body.locking.units;rw [timer];exact Int.le_refl _,
            regular_window _ reg⟩
        have gate : z.safe = y.safe := congrArg (fun s => s.safe) eq
        have ahead : Ahead z y :=
          ⟨body,congrArg (fun s => s.now) eq,congrArg (fun s => s.gravity) eq,rfl,
            congrArg (fun s => s.held) eq,congrArg (fun s => s.locked) eq,
            congrArg (fun s => s.dead) eq,by rw [gate];exact safe⟩
        exact ahead_win u z y ahead (by rw [gate];exact id) l goal
      · -- Compare the reset counts at y's raw height, then use recover
        -- to lift the tape to x's physical height (possibly a masked hit).
        have valid : Active u.world y.body :=
          regular_active (free_square _ b (ok.legal _ arrived live within).1) reg
        have same := FreeRow.replay u.freeRows z y eq valid low timer free fast l
        change (play u.world z l).now = (play u.world y l).now ∧
          (play u.world z l).locked = (play u.world y l).locked ∧
          (play u.world z l).target = (play u.world y l).target at same
        exact ⟨l,Nat.le_refl _,by simpa only [Win,Earned,here,same.1,same.2.1,same.2.2] using goal⟩
  obtain ⟨k,le,paid⟩ := main
  refine ⟨sync b.soft::k,by simpa [cost,sync_free] using le,(square_win ..).mp ?_⟩
  unfold Win play
  rw [List.foldl_cons,sync_step u.world a.square active];exact paid

-- Two probes exactly as in Slice::earliest, written in absolute beats.
def Window.rank (u : Window) (s : State) (parent : Nat) :=
  let cut := max (here s) parent
  if u.allows s (cut-here s) then some cut
  else if cut < u.last && u.allows s (u.last-here s) then some (cut+1)
  else none

theorem two_probes (u : Window) (b : State) (parent t : Nat) (time : here b ≤ t)
    (endOk : t ≤ u.last) (inherited : parent ≤ t)
    (same : here b = t → u.allows b 0)
    (future : here b < t → ∀ c, t ≤ c → c ≤ u.last → u.allows b (c-here b)) :
    ∃ r, u.rank b parent = some r ∧ parent ≤ r ∧ here b ≤ r ∧ r ≤ t := by
  let cut := max (here b) parent
  have range : here b ≤ cut ∧ parent ≤ cut ∧ cut ≤ t := by dsimp only [cut];omega
  unfold rank;dsimp only
  split
  · exact ⟨cut,rfl,range.2.1,range.1,range.2.2⟩
  · rename_i rejected
    have strict : cut < t := by
      by_cases now : here b = t
      · have hit := same now
        have diff : max (here b) parent - here b = 0 := by dsimp only [cut] at range;omega
        rw [diff,hit] at rejected;contradiction
      · have after := future (by omega) t (Nat.le_refl _) endOk
        by_cases eq : cut = t
        · exact False.elim (rejected (by rw [← eq] at after;exact after))
        · omega
    have check := future (by omega) u.last endOk (Nat.le_refl _)
    rw [if_pos ((Bool.and_eq_true ..).mpr ⟨decide_eq_true (by change cut < u.last;omega),check⟩)]
    exact ⟨cut+1,rfl,by omega,by omega,by omega⟩

private theorem ranked (ok : Sound u) (atNode : u.reached b) (live : b.done = false)
    (win : u.Win b l t) (need : u.Need t) (endOk : t ≤ u.last) (parent : Nat) (inherited : parent ≤ t) :
    ∃ r, u.rank b parent = some r ∧ parent ≤ r ∧ here b ≤ r ∧ r ≤ t :=
  two_probes u b parent t win.after endOk inherited
    (fun now => ok.now b atNode live (by rwa [now]) l (by rwa [now]) (by rwa [now]))
    (ok.later b atNode live l t win need)

-- Soft is selectable before each tap or gravity edge. Failed taps and
-- disabled waits need no separate special case: they revisit the same
-- physical key. Hard drop is tested at the popped node, never enqueued.
abbrev Edge := Bool × Action

def edges : List Edge :=
  let work := actions.filter (fun x => decide (0 < price x))
  work.map (Prod.mk false) ++ work.map (Prod.mk true)

def tape (e : Edge) := [sync e.1,e.2]

private theorem member (v : Bool) (x : Action) (h : 0 < price x) : (v,x) ∈ edges := by
  have included : x ∈ actions := by
    cases x with
    | press k => cases k <;> decide
    | wait d => exact (by decide : ∀ i, Action.wait i ∈ actions) d
    | release k => cases h
  have mem : x ∈ actions.filter (fun a => decide (0 < price a)) :=
    List.mem_filter.mpr ⟨included,decide_eq_true h⟩
  cases v
  · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem (Prod.mk false) mem)
  · exact List.mem_append_of_mem_right _ (List.mem_map_of_mem (Prod.mk true) mem)

private theorem lead (u : Window) (s : State) (on : s.done = false) (l : List Action)
    (win : u.Win s l t) :
    (s.safe.val = 0 ∧ u.Earned (lock u.world s) t) ∨
    ∃ e ∈ edges, ∃ k, cost k < cost l ∧ u.Win (play u.world s (tape e)) k t := by
  suffices ∀ v : Bool, u.Win {s with soft:=v} l t →
      (s.safe.val = 0 ∧ u.Earned (lock u.world s) t) ∨
      ∃ e ∈ edges, ∃ k, cost k < cost l ∧ u.Win (play u.world s (tape e)) k t from this s.soft win
  clear win
  induction l with
  | nil =>
    intro v h
    have yes : s.locked = true := h.1
    simp [State.done,yes] at on
  | cons a l ih =>
    intro v h
    let q := {s with soft:=v}
    have live : q.done = false := on
    by_cases pay : 0 < price a
    · refine .inr ⟨(v,a),member v a pay,l,by rw [cost];omega,?_⟩
      have step : play u.world s (tape (v,a)) = (motion u.world).step q a := by
        simp only [play,tape,List.foldl_cons,List.foldl_nil,sync_step _ s on]
      rw [step];exact h
    · have same : cost (a::l) = cost l := by rw [cost];omega
      rw [same]
      change u.Win ((motion u.world).step q a) l t at h
      cases a with
      | wait => exact False.elim (pay (by simp [price]))
      | release k =>
        cases k <;> try exact ih v h
        simp only [motion,Motion.step,live,Bool.false_eq_true,if_false] at h
        exact ih false h
      | press k =>
        cases k with
        | soft =>
          simp only [motion,Motion.step,press,live,Bool.false_eq_true,if_false] at h
          exact ih true h
        | drop =>
          simp only [motion,Motion.step,press,live,Bool.false_eq_true,if_false] at h
          split at h
          · exact ih v h
          · rename_i gate
            unfold Win play at h
            rw [stopped _ _ _ (by rfl)] at h
            exact .inl ⟨Nat.eq_zero_of_not_pos gate,h⟩
        | _ => exact False.elim (pay (by decide))

theorem Window.reached.extend (h : u.reached a) (l : List Action) :
    u.reached (play u.world a l) := by
  obtain ⟨path,rfl⟩ := h
  exact ⟨path++l,by simp only [play,List.foldl_append]⟩

private theorem lift (u : Window) (s : State) (l k : List Action)
    (h : u.Win (play u.world s l) k t) : u.Win s (l++k) t := by
  simpa only [Win,play,List.foldl_append] using h

def holds : List Edge := [(false,.press .hold),(true,.press .hold)]

def Window.moves (u : Window) (s : State) := if u.mustHold s then holds else edges

-- A successful replacement discards the entire old body. Synchronize
-- soft first, so this covers both normal and instant Hold. A blocked
-- spawn retains the old body but cannot start a winning suffix.
private theorem hold_transfer (on : a.done = false) (live : b.done = false)
    (unheld : a.held = false) (free : b.held = false)
    (clock : b.now = a.now) (rate : b.gravity = a.gravity) (safety : b.safe = a.safe)
    (paid : u.Win (press u.world b .hold) l t) :
    u.Win (play u.world a (tape (b.soft,.press .hold))) l t := by
  have bv : b.locked = false ∧ b.dead = false := by simpa [State.done] using live
  have av : a.locked = false ∧ a.dead = false := by simpa [State.done] using on
  cases init : u.world.replacement.bind (fun k => spawn u.world.board k u.world.lastClear) with
  | none =>
    have dead : press u.world b .hold = {b with dead:=true} := by
      simp [press,live,swap,free,init]
    unfold Win play at paid
    rw [dead,stopped _ _ _ (by simp [State.done])] at paid
    exact False.elim (Bool.false_ne_true (bv.1.symm.trans paid.1))
  | some p =>
    have same : play u.world a (tape (b.soft,.press .hold)) = press u.world b .hold := by
      simp only [play,tape,List.foldl_cons,List.foldl_nil,sync_step _ a on]
      change press u.world {a with soft:=b.soft} .hold = _
      have ready : ({a with soft:=b.soft} : State).done = false := on
      simp only [press,live,ready,Bool.false_eq_true,if_false]
      simp only [swap,free,unheld,init,Bool.false_eq_true,if_false,
        World.instant,rate,clock,safety,bv.1,bv.2,av.1,av.2]
    rwa [same]

-- The Hold-only label rules out a productive departure, not the taps
-- leading to it. Remove the entire prefix before the first Hold by
-- using the same soft mode on the replacement at the original vertex.
private theorem hold_first (ok : Sound u) (s : State) (on : s.done = false)
    (reach : u.reached s) (only : u.mustHold s) (win : u.Win s l t)
    (need : u.Need t) (last : t ≤ u.last) :
    ∃ e ∈ holds, ∃ k, cost k < cost l ∧ u.Win (play u.world s (tape e)) k t := by
  have unheld : s.held = false := by simpa using ((Bool.and_eq_true ..).mp only).1
  suffices ∀ b : State, u.reached b → b.done = false → b.held = false →
      b.now = s.now → b.gravity = s.gravity → b.safe = s.safe → u.Win b l t →
      ∃ e ∈ holds, ∃ k, cost k < cost l ∧ u.Win (play u.world s (tape e)) k t from
    this s reach on unheld rfl rfl rfl win
  clear win
  induction l with
  | nil =>
    intro b _ live _ _ _ _ yes
    have locked : b.locked = true := yes.1
    simp [State.done,locked] at live
  | cons a tail ih =>
    intro b there live free clock gravity' safety yes
    have must : u.mustHold b := by simpa only [mustHold,free,unheld,here,clock] using only
    have stay : ¬departure b a := fun gone => ok.hold b there live must a tail t gone yes need last
    by_cases hold : a = .press .hold
    · subst a
      exact ⟨(b.soft,.press .hold),by cases b.soft <;> decide,tail,by simp [cost,price];omega,
        hold_transfer on live unheld free clock gravity' safety yes⟩
    · let q := (motion u.world).step b a
      have keep : q.done = false ∧ q.held = false ∧ q.now = b.now ∧
          q.gravity = b.gravity ∧ q.safe = b.safe := by
        have bv : b.locked = false ∧ b.dead = false := by simpa [State.done] using live
        cases a with
        | wait d =>
          have cut : legalCut b d = false := (Bool.not_eq_true ..).mp stay
          simp only [q,motion,Motion.step,gravity,cut,Bool.not_false,Bool.or_true,if_true,
            live,free,and_self]
        | release k => cases k <;> simp [q,motion,Motion.step,State.done,bv.1,bv.2,free]
        | press k =>
          cases k with
          | hold => contradiction
          | drop =>
            have gate : b.safe.val > 0 := Nat.pos_of_ne_zero stay
            simp [q,motion,Motion.step,press,live,gate,free]
          | _ =>
            simp only [q,motion,Motion.step,press,live,Bool.false_eq_true,if_false,shift,rotate]
            all_goals repeat' split
            all_goals simp [State.done,bv.1,bv.2,free]
      obtain ⟨live',free',time,g,safe⟩ := keep
      obtain ⟨e,mem,k,lt,paid⟩ := ih q (there.extend [a]) live' free' (time.trans clock)
        (g.trans gravity') (safe.trans safety) yes
      exact ⟨e,mem,k,by rw [cost];omega,paid⟩

private theorem Window.Win.instant (h : u.Win b l t) (live : b.done = false)
    (same : t = here b) : b.safe.val = 0 :=
  (terminal (a:=b) (Or.inl rfl) h same).2 live

structure Item where
  state : State
  bucket : Nat

-- The slots list also serves as the visit log. Entries remain in it
-- after expansion; the minimum is taken only over the unexpanded ones.
structure Bins where
  slots : List Item
  forced : Option State

def Window.hit (u : Window) (s : State) :=
  u.reached s ∧ u.paid s = true ∧ u.first ≤ here s ∧ here s ≤ u.last

structure Pinned (u : Window) (x : Item) : Prop where
  reached : u.reached x.state
  live : x.state.done = false
  first : u.first ≤ x.bucket
  now : here x.state ≤ x.bucket
  last : x.bucket ≤ u.last
  estimate : ∀ l t, u.Win x.state l t → u.Need t → t ≤ u.last → x.bucket ≤ t

def Bins.due (q : Bins) (t : Nat) := ∃ v, q.forced = some v ∧ here v ≤ t

structure Valid (u : Window) (q : Bins) : Prop where
  items : ∀ x ∈ q.slots, Pinned u x
  saved : ∀ v, q.forced = some v → u.hit v

-- During a batch no previous slot disappears, and an uncut forced lock
-- can only be displaced by another candidate with an earlier real clock.
private structure Grows (parent : Nat) (q r : Bins) : Prop where
  old : ∀ x ∈ q.slots, x ∈ r.slots
  late : ∀ x ∈ r.slots, x ∈ q.slots ∨ parent ≤ x.bucket
  due : ∀ t, q.due t → r.due t

variable {q r p : Bins} {x : Item} {n : Nat}

private theorem Grows.refl (n : Nat) (q : Bins) : Grows n q q :=
  ⟨fun _ h => h,fun _ h => .inl h,fun _ h => h⟩

private theorem Grows.trans (h : Grows n q r) (g : Grows n r p) : Grows n q p := by
  refine ⟨fun x hx => g.old x (h.old x hx),?_,fun t e => g.due t (h.due t e)⟩
  intro x hx
  rcases g.late x hx with old|late
  · exact h.late x old
  · exact .inr late

def Bins.covers (q : Bins) (u : Window) (t n : Nat) :=
  q.due t ∨ ∃ x ∈ q.slots, ∃ k, cost k ≤ n ∧ u.Win x.state k t

private theorem Grows.keep (h : Grows n q r) {j : Nat} (old : q.covers u t j) : r.covers u t j := by
  rcases old with saved|⟨x,mem,rest⟩
  · exact Or.inl (h.due t saved)
  · exact Or.inr ⟨x,h.old x mem,rest⟩

def remember (q : Bins) (s : State) : Bins :=
  match q.forced with
  | none => {q with forced:=some s}
  | some old => if here s < here old then {q with forced:=some s} else q

private theorem remembered (valid : Valid u q) (hit : u.hit b) (n : Nat) :
    Valid u (remember q b) ∧ Grows n q (remember q b) ∧ (remember q b).due (here b) := by
  have store (best : ∀ s, q.forced = some s → here b ≤ here s) :
      let r := {q with forced:=some b}
      Valid u r ∧ Grows n q r ∧ r.due (here b) := by
    refine ⟨⟨valid.items,?_⟩,⟨fun _ h => h,fun _ h => .inl h,?_⟩,⟨b,rfl,Nat.le_refl _⟩⟩
    · intro v e;cases e;exact hit
    · rintro t ⟨v,e,le⟩;exact ⟨b,rfl,Nat.le_trans (best v e) le⟩
  unfold remember
  cases f : q.forced with
  | none => exact store (by simp [f])
  | some old =>
    dsimp only;split
    · exact store (by intro s e;rw [f] at e;cases e;omega)
    · exact ⟨valid,Grows.refl ..,old,f,by omega⟩

-- A known support column and unchanged Spin let Rust detect this
-- equality without replaying the lock. A safety step or a distinct
-- signature must not be discarded by this rule.
def redundant (u : Window) (a b : State) :=
  u.knownColumn a &&
    decide (a.safe.val = 0 ∧ here a < here b ∧ (lock u.world a).target.key = b.target.key)

-- An optimistic rejection is checked before the visit table. A terminal
-- projection cannot be admitted with safety steps remaining.
def offer (u : Window) (parent : Item) (q : Bins) (s : State) : Bins :=
  if u.last < here s then q else
  if u.paid s then (if redundant u parent.state s then q else remember q s) else
  if s.done || (here s == u.last && s.safe.val != 0) then q else
  match u.rank s parent.bucket with
  | none => q
  | some bucket =>
    if q.slots.any (fun x => decide (u.shadows x.state s)) then q
    else {q with slots:=⟨s,bucket⟩::q.slots}

private theorem in_range {bucket : Nat} (last : n ≤ u.last) (room : here b ≤ u.last)
    (r : u.rank b n = some bucket) : n ≤ bucket ∧ here b ≤ bucket ∧ bucket ≤ u.last := by
  simp only [rank] at r
  split at r
  · cases r;omega
  · split at r
    · rename_i next
      have lt := of_decide_eq_true ((Bool.and_eq_true ..).mp next).1
      cases r;omega
    · cases r

private def Handled (u : Window) (q : Bins) (b : State) :=
  ∀ l t, u.Win b l t → u.Need t → t ≤ u.last → q.covers u t (cost l)

private theorem offered (ok : Sound u) (valid : Valid u q) (parent : Pinned u x)
    (e : Edge) :
    let b := play u.world x.state (tape e)
    let r := offer u x q b
    Valid u r ∧ Grows x.bucket q r ∧ Handled u r b := by
  let b := play u.world x.state (tape e)
  have source : u.reached b := parent.reached.extend _
  have inherit (l t) (win : u.Win b l t) (need : u.Need t) (limit : t ≤ u.last) : x.bucket ≤ t :=
    parent.estimate _ _ (lift _ _ _ _ win) need limit
  change Valid u (offer u x q b) ∧ Grows x.bucket q (offer u x q b) ∧ Handled u (offer u x q b) b
  unfold offer
  split
  · exact ⟨valid,Grows.refl ..,fun l t win _ limit => False.elim (by have := win.after;omega)⟩
  · rename_i timely
    split
    · rename_i paid
      obtain ⟨locked,goal⟩ := (Bool.and_eq_true ..).mp paid
      split
      · rename_i skip
        obtain ⟨safe,earlier,same⟩ := of_decide_eq_true ((Bool.and_eq_true ..).mp skip).2
        have direct : u.Win x.state [.press .drop] (here x.state) := by
          change u.Earned (press u.world x.state .drop) _
          rw [show press u.world x.state .drop = lock u.world x.state by simp [press,parent.live,safe]]
          exact ⟨rfl,by rwa [same],rfl⟩
        obtain ⟨path,reach⟩ := parent.reached
        rw [← reach] at direct
        have before := lift _ _ _ _ direct
        refine ⟨valid,Grows.refl ..,fun l t win need _ => ?_⟩
        have lower := need _ _ before
        rw [reach] at lower
        have := win.after;omega
      · have settled : u.hit b := by
          obtain ⟨path,eq⟩ := source
          have got : u.Win u.root.1 path (here b) := by
            unfold Win;rw [eq];exact ⟨locked,goal,rfl⟩
          exact ⟨⟨path,eq⟩,paid,ok.floor _ _ got,by omega⟩
        obtain ⟨saved,growth,soon⟩ := remembered valid settled x.bucket
        refine ⟨saved,growth,fun l t win _ _ => Or.inl ?_⟩
        obtain ⟨v,mark,le⟩ := soon
        exact ⟨v,mark,Nat.le_trans le win.after⟩
    · rename_i notPaid
      split
      · rename_i blocked
        refine ⟨valid,Grows.refl ..,fun l t win _ limit => ?_⟩
        have live : b.done = false := by
          cases hd : b.done
          · rfl
          · unfold Win play at win;rw [stopped _ _ _ hd] at win
            exact False.elim (notPaid ((Bool.and_eq_true ..).mpr ⟨win.1,win.2.1⟩))
        simp only [live,Bool.false_or,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at blocked
        exact False.elim (blocked.2 (win.instant live (by have := win.after;omega)))
      · rename_i regular
        have live : b.done = false := by cases hd : b.done <;> simp [hd] at regular ⊢
        cases value : u.rank b x.bucket with
        | none =>
          refine ⟨valid,Grows.refl ..,fun l t win need limit => ?_⟩
          obtain ⟨v,yes,_⟩ := ranked ok source live win need limit _ (inherit _ _ win need limit)
          rw [value] at yes;cases yes
        | some bucket =>
          dsimp only;split
          · rename_i old
            obtain ⟨v,mem,dom⟩ := List.any_eq_true.mp old
            have item := valid.items _ mem
            refine ⟨valid,Grows.refl ..,fun l t win _ limit => Or.inr ⟨v,mem,?_⟩⟩
            exact replace ok item.reached item.live source live (of_decide_eq_true dom) win limit
          · obtain ⟨min,now,last⟩ := in_range parent.last (Nat.le_of_not_gt timely) value
            have pin : Pinned u ⟨b,bucket⟩ := by
              refine ⟨source,live,Nat.le_trans parent.first min,now,last,fun l t win need limit => ?_⟩
              obtain ⟨v,yes,_,_,le⟩ := ranked ok source live win need limit _ (inherit _ _ win need limit)
              rw [value] at yes;cases yes;exact le
            refine ⟨⟨?_,valid.saved⟩,⟨fun _ mem => List.mem_cons.mpr (.inr mem),?_,fun _ h => h⟩,
              fun l t win _ _ => Or.inr ⟨_,List.mem_cons_self ..,l,Nat.le_refl _,win⟩⟩
            · intro i mem;rcases List.mem_cons.mp mem with rfl|prior
              · exact pin
              · exact valid.items i prior
            · intro i mem;rcases List.mem_cons.mp mem with rfl|prior
              · exact .inr min
              · exact .inl prior

def batch (u : Window) (x : Item) (q : Bins) (todo : List Edge) :=
  todo.foldl (fun r e => offer u x r (play u.world x.state (tape e))) q

private theorem expanded (ok : Sound u) (valid : Valid u q) (parent : Pinned u x) (todo : List Edge) :
    let r := batch u x q todo
    Valid u r ∧ Grows x.bucket q r ∧
    ∀ e ∈ todo, Handled u r (play u.world x.state (tape e)) := by
  induction todo generalizing q with
  | nil => exact ⟨valid,Grows.refl ..,by simp⟩
  | cons e tail ih =>
    obtain ⟨next,one,first⟩ := offered ok valid parent e
    obtain ⟨done,rest,others⟩ := ih next
    refine ⟨done,one.trans rest,fun a mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact fun l t win need last => rest.keep (first l t win need last)
    · exact others _ inTail

-- The first unheld item at this clock and safety count already offered
-- every useful Hold continuation, even if the two items' ranks differ.
-- Grows.keep carries this coverage through subsequent batches.
theorem hold_reuse (ok : Sound u) (valid : Valid u q) (first : Pinned u x)
    (unheld : x.state.held = false) (live : b.done = false) (free : b.held = false)
    (clock : b.now = x.state.now) (rate : b.gravity = x.state.gravity) (safety : b.safe = x.state.safe)
    (win : u.Win (press u.world b .hold) l t) (need : u.Need t) (last : t ≤ u.last) :
    (batch u x q (u.moves x.state)).covers u t (cost l) := by
  have mem : (b.soft,Action.press .hold) ∈ u.moves x.state := by
    unfold moves;split
    · cases b.soft <;> decide
    · exact member _ _ (by decide)
  exact (expanded ok valid first _).2.2 _ mem l t
    (hold_transfer first.live live unheld free clock rate safety win) need last

def Window.drop (u : Window) (s : State) :=
  decide (u.first ≤ here s ∧ s.safe.val = 0) && u.goals (lock u.world s).target.key

-- If an expanded vertex still has a successful continuation, it left
-- either a forced candidate or a strictly shorter obligation in a slot.
-- The slot need not be pending. In particular a same-time cycle may
-- revisit an already expanded representative whose search rank differs.
private def Scanned (u : Window) (q : Bins) (s : State) :=
  ∀ l t, u.Win s l t → u.Need t → t ≤ u.last → ∃ n, n < cost l ∧ q.covers u t n

private structure Inv (u : Window) (q : Bins) (past : List State) : Prop where
  valid : Valid u q
  start : ∃ x ∈ q.slots, x.state = u.root.1
  done : ∀ s ∈ past, Scanned u q s

def pending (q : Bins) (past : List State) (x : Item) := x ∈ q.slots ∧ x.state ∉ past

def minimum (q : Bins) (past : List State) (x : Item) :=
  pending q past x ∧ ∀ y, pending q past y → x.bucket ≤ y.bucket

variable {past : List State}

private theorem scanned (ok : Sound u) (inv : Inv u q past) (next : minimum q past x)
    (miss : u.drop x.state = false) :
    let r := batch u x q (u.moves x.state)
    Inv u r (x.state::past) ∧ ∀ y, pending r (x.state::past) y → x.bucket ≤ y.bucket := by
  have parent := inv.valid.items _ next.1.1
  obtain ⟨valid,grow,children⟩ := expanded ok inv.valid parent (u.moves x.state)
  obtain ⟨root,inside,eq⟩ := inv.start
  refine ⟨⟨valid,⟨root,grow.old _ inside,eq⟩,?_⟩,?_⟩
  · intro s seen l t win need last
    rcases List.mem_cons.mp seen with rfl|old
    · have step : (x.state.safe.val = 0 ∧ u.Earned (lock u.world x.state) t) ∨
          ∃ e ∈ u.moves x.state, ∃ k, cost k < cost l ∧ u.Win (play u.world x.state (tape e)) k t := by
        unfold moves;split
        · exact .inr (hold_first ok _ parent.live parent.reached (by assumption) win need last)
        · exact lead _ _ parent.live l win
      rcases step with ⟨safe,hard⟩|⟨e,mem,k,less,tail⟩
      · have bound := Nat.le_trans parent.first (parent.estimate _ _ win need last)
        have time : here x.state = t := hard.2.2
        have yes : u.drop x.state = true :=
          (Bool.and_eq_true ..).mpr ⟨decide_eq_true ⟨by omega,safe⟩,hard.2.1⟩
        rw [yes] at miss;cases miss
      · exact ⟨_,less,children _ mem k t tail need last⟩
    · obtain ⟨n,less,covered⟩ := inv.done _ old l t win need last
      exact ⟨n,less,grow.keep covered⟩
  · rintro y ⟨mem,fresh⟩
    rcases grow.late _ mem with old|le
    · exact next.2 _ ⟨old,fun h => fresh (List.mem_cons.mpr (.inr h))⟩
    · exact le

-- Chase the work left by expanded nodes, decreasing the number of
-- useful actions, never relying on a presumed order among equal ranks.
private theorem frontier_at (inv : Inv u q past) (win : u.Win u.root.1 l t)
    (need : u.Need t) (last : t ≤ u.last) :
    q.due t ∨ ∃ y, pending q past y ∧ y.bucket ≤ t := by
  have go (n : Nat) (covered : q.covers u t n) :
      q.due t ∨ ∃ y, pending q past y ∧ y.bucket ≤ t := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      rcases covered with saved|⟨x,mem,k,le,suffix⟩
      · exact .inl saved
      by_cases popped : x.state ∈ past
      · obtain ⟨m,less,task⟩ := inv.done _ popped k t suffix need last
        exact ih m (by omega) task
      · exact .inr ⟨x,⟨mem,popped⟩,(inv.valid.items _ mem).estimate _ _ suffix need last⟩
  obtain ⟨root,mem,eq⟩ := inv.start
  exact go (cost l) (Or.inr ⟨root,mem,l,Nat.le_refl _,by rwa [eq]⟩)

private theorem best_tape (win : u.Win u.root.1 l t) :
    ∃ path r, u.Win u.root.1 path r ∧ u.Need r ∧ r ≤ t := by
  induction t using Nat.strongInductionOn generalizing l with
  | ind t ih =>
    by_cases earliest : u.Need t
    · exact ⟨l,t,win,earliest,Nat.le_refl _⟩
    · simp only [Window.Need,Classical.not_forall,Classical.not_imp,Nat.not_le] at earliest
      obtain ⟨path,r,better,lt⟩ := earliest
      obtain ⟨k,n,paid,need,le⟩ := ih r lt better
      exact ⟨k,n,paid,need,by omega⟩

private theorem frontier (inv : Inv u q past) (win : u.Win u.root.1 l t) (last : t ≤ u.last) :
    q.due t ∨ ∃ y, pending q past y ∧ y.bucket ≤ t := by
  obtain ⟨k,n,paid,need,better⟩ := best_tape win
  rcases frontier_at inv paid need (by omega) with ⟨v,eq,le⟩|⟨y,mem,le⟩
  · exact .inl ⟨v,eq,by omega⟩
  · exact .inr ⟨y,mem,by omega⟩

-- A forced lock is not a live vertex. It competes at its own timestamp,
-- not at the bucket of its parent, even if its uncut wait spans a frame.
def Window.Answer (u : Window) : Option State → Prop
  | none => ∀ l t, u.Win u.root.1 l t → u.last < t
  | some v => u.hit v ∧ ∀ l t, u.Win u.root.1 l t → here v ≤ t

private theorem commit (inv : Inv u q past)
    (ready : ∀ y, pending q past y → q.due y.bucket) : u.Answer q.forced := by
  have better (l t) (win : u.Win u.root.1 l t) (last : t ≤ u.last) : q.due t := by
    rcases frontier inv win last with h|⟨y,fresh,le⟩
    · exact h
    · obtain ⟨s,eq,when⟩ := ready y fresh
      exact ⟨s,eq,Nat.le_trans when le⟩
  cases f : q.forced with
  | none =>
    intro l t win
    apply Nat.lt_of_not_ge;intro inside
    obtain ⟨s,eq,_⟩ := better l t win inside
    rw [f] at eq;cases eq
  | some v =>
    have valid := inv.valid.saved _ f
    refine ⟨valid,fun l t win => ?_⟩
    by_cases late : t ≤ u.last
    · obtain ⟨s,eq,le⟩ := better l t win late
      rw [f] at eq;cases eq;exact le
    · have := valid.2.2.2;omega

private theorem manual (inv : Inv u q past) (next : minimum q past x)
    (notDue : ¬q.due x.bucket) (hit : u.drop x.state) :
    u.Answer (some (lock u.world x.state)) := by
  have parent := inv.valid.items _ next.1.1
  obtain ⟨gate,goal⟩ := (Bool.and_eq_true ..).mp hit
  obtain ⟨active,safe⟩ := of_decide_eq_true gate
  have witness : u.reached (lock u.world x.state) := by
    have h := parent.reached.extend [.press .drop]
    simpa only [play,List.foldl_cons,List.foldl_nil,motion,Motion.step,press,parent.live,
      Bool.false_eq_true,if_false,safe,Nat.lt_irrefl] using h
  have room := Nat.le_trans parent.now parent.last
  refine ⟨⟨witness,(Bool.and_eq_true ..).mpr ⟨rfl,goal⟩,active,room⟩,fun l t win => ?_⟩
  change here x.state ≤ t
  by_cases late : t ≤ u.last
  · rcases frontier inv win late with due|⟨y,fresh,le⟩
    · obtain ⟨v,f,when⟩ := due
      have after : x.bucket < here v := Nat.lt_of_not_ge (fun le => notDue ⟨v,f,le⟩)
      have := parent.now;omega
    · exact Nat.le_trans parent.now (Nat.le_trans (next.2 _ fresh) le)
  · omega

-- A simple executable view of buckets: choose any minimum pending slot.
-- The tie function may vary at every pop; it is irrelevant to the bound.
abbrev Tie := List State → Item → Item → Bool

def pick (tie : Tie) (past : List State) : List Item → Option Item
  | [] => none
  | x::xs =>
    let other := pick tie past xs
    if x.state ∈ past then other else
    match other with
    | none => some x
    | some y => if x.bucket < y.bucket || (x.bucket == y.bucket && tie past x y)
                then some x else some y

private def Picked (q : Bins) (past : List State) : Option Item → Prop
  | none => ∀ y, ¬pending q past y
  | some x => minimum q past x

private theorem picked (tie : Tie) (past : List State) (q : Bins) :
    Picked q past (pick tie past q.slots) := by
  obtain ⟨xs,forced⟩ := q
  induction xs with
  | nil => exact fun _ mem => List.not_mem_nil _ mem.1
  | cons x xs ih =>
    let r : Bins := ⟨xs,forced⟩
    let q : Bins := ⟨x::xs,forced⟩
    have tail (v : Item) (mem : pending r past v) : pending q past v :=
      ⟨List.mem_cons.mpr (.inr mem.1),mem.2⟩
    have parts (v : Item) (mem : pending q past v) : v = x ∨ pending r past v := by
      rcases List.mem_cons.mp mem.1 with eq|inTail
      · exact .inl eq
      · exact .inr ⟨inTail,mem.2⟩
    dsimp only at ih ⊢
    rw [pick]
    cases e : pick tie past xs with
    | none =>
      rw [e] at ih
      split
      · rename_i old
        intro v mem
        rcases parts v mem with rfl|prev
        · exact mem.2 old
        · exact ih _ prev
      · refine ⟨⟨List.mem_cons_self ..,by assumption⟩,fun v mem => ?_⟩
        rcases parts v mem with rfl|prev
        · exact Nat.le_refl _
        · exact False.elim (ih _ prev)
    | some y =>
      rw [e] at ih
      change minimum r past y at ih
      have choose (le : y.bucket ≤ x.bucket ∨ x.state ∈ past) : minimum q past y := by
        refine ⟨tail _ ih.1,fun v mem => ?_⟩
        rcases parts v mem with rfl|prev
        · exact le.resolve_right mem.2
        · exact ih.2 _ prev
      split
      · exact choose (.inr (by assumption))
      · rename_i fresh
        dsimp only;split
        · rename_i test
          have le : x.bucket ≤ y.bucket := by
            simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test;omega
          refine ⟨⟨List.mem_cons_self ..,fresh⟩,fun v mem => ?_⟩
          rcases parts v mem with rfl|prev
          · exact Nat.le_refl _
          · exact Nat.le_trans le (ih.2 _ prev)
        · rename_i no
          have le : y.bucket ≤ x.bucket := by
            simp only [Bool.or_eq_true,decide_eq_true_eq] at no;omega
          exact choose (.inl le)

-- Skipping empty buckets is equivalent to comparing the pending forced
-- time with the next minimum. The order of ties never enters the proof.
def due (q : Bins) (n : Nat) :=
  match q.forced with
  | none => false
  | some s => decide (here s ≤ n)

private theorem due_eq (q : Bins) (n : Nat) : due q n = true ↔ q.due n := by
  cases f : q.forced <;> simp [due,Bins.due,f]

def run (u : Window) (tie : Tie) : Nat → Bins → List State → Option State
  | 0,q,_ => q.forced
  | n+1,q,past =>
    match pick tie past q.slots with
    | none => q.forced
    | some x =>
      if due q x.bucket then q.forced
      else if u.drop x.state then some (lock u.world x.state)
      else run u tie n (batch u x q (u.moves x.state)) (x.state::past)

-- Proof-only universe. The reference scheduler never enumerates it.
private def left (past : List State) : List State → Nat
  | [] => 0
  | s::ss => left past ss + if s ∈ past then 0 else 1

private theorem left_bound (ss : List State) : left [] ss ≤ ss.length := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih => simp only [left,List.length_cons];split <;> omega

private theorem progress (ss : List State) (past : List State) (s : State) (fresh : s ∉ past) :
    left (s::past) ss ≤ left past ss ∧ (s ∈ ss → left (s::past) ss < left past ss) := by
  induction ss with
  | nil => simp [left]
  | cons v ss ih =>
    simp only [left,List.mem_cons]
    by_cases eq : v = s
    · subst v;rw [if_pos (Or.inl rfl),if_neg fresh];omega
    · simp only [eq,Ne.symm eq,false_or]
      exact ⟨Nat.add_le_add_right ih.1 _,fun mem => Nat.add_lt_add_right (ih.2 mem) _⟩

private theorem finishes (ok : Sound u) (inv : Inv u q past) (tie : Tie)
    (ss : List State) (all : ∀ s, s ∈ ss) (fuel : Nat) (enough : left past ss ≤ fuel) :
    u.Answer (run u tie fuel q past) := by
  induction fuel generalizing q past with
  | zero =>
    apply commit inv
    intro y mem
    have := (progress ss past y.state mem.2).2 (all _)
    omega
  | succ n ih =>
    have order := picked tie past q
    rw [run]
    cases sel : pick tie past q.slots with
    | none =>
      rw [sel] at order
      exact commit inv (fun y mem => False.elim (order y mem))
    | some x =>
      rw [sel] at order
      change minimum q past x at order
      dsimp only
      split
      · rename_i yes
        apply commit inv
        intro y mem
        obtain ⟨v,eq,le⟩ := (due_eq ..).mp yes
        exact ⟨v,eq,Nat.le_trans le (order.2 _ mem)⟩
      · rename_i late
        split
        · rename_i hit
          exact manual inv order (fun h => late ((due_eq ..).mpr h)) hit
        · rename_i miss
          have fresh := (progress ss past x.state order.1.2).2 (all _)
          exact ih (scanned ok inv order ((Bool.not_eq_true ..).mp miss)).1 (by omega)

def initial (u : Window) : Bins := ⟨[⟨u.root.1,u.first⟩],none⟩

def sweep (u : Window) (tie : Tie) := run u tie stateSpace.count (initial u) []

theorem correct (ok : Sound u) (tie : Tie) : u.Answer (sweep u tie) := by
  have root : Pinned u ⟨u.root.1,u.first⟩ :=
    ⟨⟨[],rfl⟩,ok.live,Nat.le_refl _,ok.range.1,ok.range.2,fun l t h _ _ => ok.floor l t h⟩
  have started : Inv u (initial u) [] := by
    refine ⟨⟨?_,by simp [initial]⟩,⟨_,List.mem_cons_self ..,rfl⟩,by simp⟩
    intro x mem
    simp [initial] at mem
    subst x;exact root
  obtain ⟨ss,len,all⟩ := stateSpace.cover
  exact finishes ok started tie ss all stateSpace.count (Nat.le_trans (left_bound ss) len)

theorem aligned (start : u.root.1.now.val%5 = 0) (r : u.reached b) : b.now.val%5 = 0 := by
  obtain ⟨l,rfl⟩ := r
  suffices ∀ s : State, s.now.val%5 = 0 → (play u.world s l).now.val%5 = 0 from
    this _ start
  induction l with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro s grid
    apply ih ((motion u.world).step s a)
    cases a with
    | press k => simp only [motion,Motion.step,press_clock,grid]
    | release k =>
      cases k <;> try exact grid
      simp only [motion,Motion.step];split <;> exact grid
    | wait d =>
      change (gravity u.world s d).now.val%5 = 0
      cases active : s.done
      · cases cut : legalCut s d
        · simpa [gravity,cut] using grid
        · rw [gravity_clock _ _ _ active cut,endTick,Nat.mul_mod_left]
      · simpa [gravity,active] using grid

private theorem observed {z : Target} (goal : u.goals z.key) {keys : List Action}
    (path : Run u.world u.root z keys t) :
    ∃ l, u.Win u.root.1 l (t/5) := by
  refine ⟨normalize (motion u.world) (repeatController u.world) u.root keys,?_⟩
  unfold Win play;rw [normalize_exact]
  unfold Run Executes score at path
  split at path
  · rename_i result
    obtain ⟨locked,key⟩ := (Bool.and_eq_true ..).mp result
    exact ⟨locked,by rwa [of_decide_eq_true key],by unfold here;rw [Option.some.inj path]⟩
  · cases path

-- The answer has an actual controller tape, with the same cells, Spin
-- and Hold used for lookup. It is earliest among *all* outstanding goals.
theorem earliest (ok : Sound u) (tie : Tie) (found : sweep u tie = some a) :
    u.goals a.target.key ∧ u.first*5 ≤ a.now.val ∧ a.now.val ≤ u.last*5 ∧
    (∃ l, Allowed u.world u.root a.target l a.now.val) ∧
    ∀ z, u.goals z.key → ∀ l t, Run u.world u.root z l t → a.now.val ≤ t := by
  have result := correct ok tie
  rw [found,Window.Answer] at result
  obtain ⟨⟨reach,paid,start,last⟩,best⟩ := result
  have grid := aligned ok.aligned reach
  obtain ⟨locked,goal⟩ := (Bool.and_eq_true ..).mp paid
  unfold here at start last
  refine ⟨goal,by omega,by omega,?_,?_⟩
  · obtain ⟨l,eq⟩ := reach
    refine ⟨realize l,[],by simp [openings,ok.aligned],realize l,rfl,?_⟩
    change Run u.world u.root a.target (realize l) a.now.val
    unfold Run Executes
    rw [realize_exact,show l.foldl (motion u.world).step u.root.1 = a from eq]
    simp [score,locked]
  · intro z wanted l t path
    obtain ⟨trace,h⟩ := observed wanted path
    have lower := best _ _ h
    unfold here at lower;omega

theorem empty (ok : Sound u) (tie : Tie) (miss : sweep u tie = none) :
    ∀ z, u.goals z.key → ∀ l t, Run u.world u.root z l t → u.last * 5 < t := by
  have result := correct ok tie
  rw [miss,Window.Answer] at result
  intro z wanted l t path
  obtain ⟨trace,h⟩ := observed wanted path
  have later := result _ _ h
  omega

-- Slice::next probes the start vertex at successive candidate cuts.
-- These need not be the same labels as the later through(end) sweep.
-- A previous exact miss supplies the floor for the next such scan.
def seek (probe : Nat → Bool) : Nat → Nat → Option Nat
  | 0,_ => none
  | n+1,start => if probe start then some start else seek probe n (start+1)

theorem next_cut (u : Window) (probe : Nat → Bool) (n start : Nat)
    (prior : ∀ l t, u.Win u.root.1 l t → start ≤ t)
    (sound : ∀ l t, u.Win u.root.1 l t → u.Need t → start ≤ t → t < start+n → probe t) :
    ∀ l t, u.Win u.root.1 l t →
      match seek probe n start with
      | some cut => cut ≤ t
      | none => start+n ≤ t := by
  induction n generalizing start with
  | zero => intro l t h;exact prior l t h
  | succ n ih =>
    rw [seek]
    by_cases hit : probe start = true
    · rw [if_pos hit];intro l t h;exact prior l t h
    · rw [if_neg hit]
      have next (l t) (h : u.Win u.root.1 l t) : start+1 ≤ t := by
        have le := prior l t h
        by_cases equal : start = t
        · have need : u.Need t := by rw [← equal];exact prior
          exact False.elim (hit (by rw [equal];exact sound l t h need le (by omega)))
        · omega
      intro l t h
      have proof := ih (start+1) next (fun k s path need lo hi =>
        sound k s path need (by omega) (by omega)) l t h
      rw [show start+n.succ = start+1+n by omega];exact proof

-- For a fixed target set, charge each check for all layers 0..check,
-- even if no candidate is admitted. After a miss the next lower bound
-- is check+1. Only the last interval can be clipped by the window.
def layers (limit : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,start =>
    if start > limit then 0 else
    let check := min limit (start*2)
    check + 1 + layers limit n (check+1)

private theorem layer_sum (limit fuel start : Nat) :
    layers limit fuel start ≤ 3*(limit+1) - 2*start := by
  induction fuel generalizing start with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [layers];split
    · exact Nat.zero_le _
    · dsimp only
      by_cases clipped : limit ≤ start*2
      · have done : layers limit n (limit+1) = 0 := by
          cases n <;> simp [layers]
        rw [Nat.min_eq_left clipped,done];omega
      · rw [Nat.min_eq_right (by omega)]
        have := ih (start*2+1)
        omega

-- Two attempts (tight then sweep), each at most a sample and an exact
-- pass. B bounds expansions in one physical layer of one pass, not
-- hashes or priority-queue operations. New targets restart the bound.
theorem doubling (limit fuel start B : Nat) :
    4 * layers limit fuel start * B ≤ 12 * (limit+1) * B := by
  apply Nat.mul_le_mul_right
  have := layer_sum limit fuel start;omega

end FirstLock.Agenda
