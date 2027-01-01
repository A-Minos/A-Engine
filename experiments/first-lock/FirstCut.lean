import Agenda
import Boundary

/- The first-boundary table is reusable across deadlines. It stops on
   the first regular tap, or after exactly one legal gravity segment.
   No subrow or geometric approximation is used on the prefix. -/
namespace FirstLock.FirstCut
open Agenda Dominance
open Agenda.Window

variable {u : Window} {p q : State} {t : Nat} {l : List Action}

-- The full deadline, unlike an individual Exact probe, includes a
-- second cut. Only the first cut is needed for the factorization.
structure Guard (u : Window) : Prop where
  live : u.root.1.done = false
  boundary : ¬Regular u.root.1.body
  safe : 1 < u.root.1.safe.val
  ninth : u.root.1.now.val % 50 = 45
  room : u.root.1.now.val + 10 < 2^64
  slow : ∀ soft, u.world.instant {u.root.1 with soft} = false

def button (w : World) (s : State) (k : Key) := press w {s with soft:=false} k
def wait (w : World) (s : State) (v : Bool) := gravity w {s with soft:=v} 0

-- Only nonregular live states are expanded. These are path witnesses,
-- not hypotheses about the contents of any deadline's visit table.
inductive Prefix (u : Window) : State → Prop
  | root : Prefix u u.root.1
  | tap {s : State} (prev : Prefix u s) (k : Key)
      (on : (button u.world s k).done = false) (outside : ¬Regular (button u.world s k).body) :
      Prefix u (button u.world s k)

inductive Seed (u : Window) : State → Prop
  | tap {s : State} (prev : Prefix u s) (k : Key)
      (on : (button u.world s k).done = false) (inside : Regular (button u.world s k).body) :
      Seed u (button u.world s k)
  | fall {s : State} (prev : Prefix u s) (v : Bool) (on : (wait u.world s v).done = false) :
      Seed u (wait u.world s v)

def Early (u : Window) (q : State) :=
  ∃ p, Prefix u p ∧ ∃ v, wait u.world p v = q ∧ q.locked = true

private theorem select (h : u.reached p) (on : p.done = false) (v : Bool) :
    u.reached {p with soft:=v} := by
  have path := h.extend [sync v]
  cases v <;> simpa [play,sync,motion,Motion.step,press,on] using path

structure Before (u : Window) (s : State) : Prop where
  reach : u.reached s
  now : s.now = u.root.1.now
  safe : s.safe = u.root.1.safe
  live : s.done = false

-- At subframe nine the only legal positive edge ends this frame. In
-- particular there is no uncut wait that can bypass the first frontier.
theorem only_cut (g : Guard u) (now : p.now = u.root.1.now) (d : Fin 10) :
    legalCut p d ↔ d = 0 := by
  have := g.ninth
  have := g.room
  simp only [legalCut,endTick,now,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h;apply Fin.ext;change d.val = 0;omega
  · rintro rfl;change (u.root.1.now.val/5+0+1)*5 ≤ _ ∧ (u.root.1.now.val/5+0+1)*5 < _;omega

private theorem waited (g : Guard u) (a : Before u p) (v : Bool) :
    let s := wait u.world p v
    u.reached s ∧ s.now.val = u.root.1.now.val+5 ∧ s.safe.val = u.root.1.safe.val-1 := by
  let x := {p with soft:=v}
  have on : x.done = false := a.live
  have cut := (only_cut (p:=x) g a.now 0).mpr rfl
  refine ⟨(select a.reach a.live v).extend [.wait 0],?_,?_⟩
  · change (gravity u.world x 0).now.val = _
    rw [gravity_clock _ _ _ on cut,endTick,show x.now = u.root.1.now from a.now]
    have := g.ninth;change (u.root.1.now.val/5+0+1)*5 = _;omega
  · change (gravity u.world x 0).safe.val = _
    simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> simp only [(Timed.fixed_clock ..).2,cap,a.safe] <;> omega

structure Live (u : Window) (s : State) : Prop where
  reach : u.reached s
  on : s.done = false
  clock : (s.now = u.root.1.now ∧ s.safe = u.root.1.safe) ∨
    (s.now.val = u.root.1.now.val+5 ∧ s.safe.val = u.root.1.safe.val-1)

private theorem Before.liveAt (a : Before u p) : Live u p :=
  ⟨a.reach,a.live,.inl ⟨a.now,a.safe⟩⟩

private theorem tapped (a : Before u p) (k : Key) (on : (button u.world p k).done = false) :
    Before u (button u.world p k) :=
  ⟨(select a.reach a.live false).extend [.press k],(press_clock ..).trans a.now,
    (Timed.press_safety u.world {p with soft:=false} a.live k).1.trans a.safe,on⟩

theorem Prefix.before (h : Prefix u p) (g : Guard u) : Before u p ∧ ¬Regular p.body := by
  induction h with
  | root => exact ⟨⟨⟨[],rfl⟩,rfl,rfl,g.live⟩,g.boundary⟩
  | tap _ k on outside ih => exact ⟨tapped ih.1 k on, outside⟩

theorem Seed.live (g : Guard u) (s : Seed u p) : Live u p ∧ (p.now = u.root.1.now → Regular p.body) := by
  cases s with
  | tap prev k on inside => exact ⟨(tapped (prev.before g).1 k on).liveAt,fun _ => inside⟩
  | fall prev v on =>
    obtain ⟨reach,time,safe⟩ := waited g (prev.before g).1 v
    exact ⟨⟨reach,on,.inr ⟨time,safe⟩⟩,fun eq => by rw [eq] at time;omega⟩

theorem Live.safe (g : Guard u) (a : Live u p) : 0 < p.safe.val := by
  have := g.safe
  rcases a.clock with ⟨_,eq⟩|⟨_,eq⟩ <;> omega

-- The prefix set does not hash the clock. The safety byte separates
-- both possible clock values; gravity then agrees by the actual path.
def key (s : State) := (s.body.square,s.held,s.safe)

theorem same_key (g : Guard u) (a : Live u p) (b : Live u q) (eq : key p = key q) (v : Bool) :
    ({p with soft:=v} : State).square = ({q with soft:=v} : State).square := by
  obtain ⟨body,held,safe⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have time : p.now = q.now := by
    have := g.safe
    apply Fin.ext
    rcases a.clock with ⟨t,s⟩|⟨t,s⟩ <;> rcases b.clock with ⟨r,d⟩|⟨r,d⟩ <;> rw [t,r] <;> omega
  obtain ⟨left,x⟩ := a.reach
  obtain ⟨right,y⟩ := b.reach
  have rate := Natural.same_rate u.world u.root.1 left right x y time
  have on : p.locked = false ∧ p.dead = false := by simpa [State.done] using a.on
  have live : q.locked = false ∧ q.dead = false := by simpa [State.done] using b.on
  simp only [State.square,body,held,safe,time,rate,on.1,on.2,live.1,live.2]

private theorem Before.rate (a : Before u p) : p.gravity = u.root.1.gravity := by
  obtain ⟨path,eq⟩ := a.reach
  exact Natural.same_rate u.world u.root.1 path [] eq rfl a.now

private theorem Before.slow (a : Before u p) (g : Guard u) (v : Bool) :
    u.world.instant {p with soft:=v} = false := by
  simpa only [World.instant,a.rate] using g.slow v

-- One successful Hold at the first unheld node supplies all Hold
-- successors of the prefix. Failure retains the body but ends play.
theorem hold (a : Before u p) (b : Before u q) (free : p.held = false) (other : q.held = false)
    (ok : (button u.world p .hold).done = false) :
    button u.world p .hold = button u.world q .hold := by
  have left : p.locked = false ∧ p.dead = false := by simpa [State.done] using a.live
  have right : q.locked = false ∧ q.dead = false := by simpa [State.done] using b.live
  simp only [button,press,State.done,left.1,left.2,right.1,right.2,Bool.or_self,Bool.false_eq_true,
    if_false,swap,free,other] at ok ⊢
  split at ok
  · contradiction
  · simp only [World.instant,a.rate,b.rate,a.now,b.now,a.safe,b.safe]

theorem earliest (g : Guard u) (e : Early u p) :
    u.reached p ∧ p.locked ∧ p.now.val = u.root.1.now.val+5 ∧ u.Need (here p) := by
  obtain ⟨s,pre,v,rfl,locked⟩ := e
  obtain ⟨reach,time,_⟩ := waited g (pre.before g).1 v
  refine ⟨reach,locked,time,?_⟩
  intro path t win
  have after := win.after
  have later : here u.root.1 ≠ t := by
    rintro rfl
    have := win.same_time_safe g.live
    have := g.safe;omega
  unfold here at *;omega

private theorem synced (on : p.done = false) (v : Bool) (win : u.Win {p with soft:=v} l t) :
    u.Win p (sync v::l) t := by
  cases v <;> simpa [play,Win,sync,motion,Motion.step,press,on] using win

private theorem square (eq : p.square = q.square) (win : u.Win p l t) : u.Win q l t := by
  have same : (play u.world p l).square = (play u.world q l).square := by
    unfold play;rw [← square_run,eq,square_run]
  have win' : u.Earned (play u.world p l).square t := by
    simp only [Earned,square_key];exact win
  rw [same] at win'
  simp only [Earned,square_key] at win'
  exact win'

def inputs (s : State) : List Key :=
  [.left,.right,.cw,.hold] ++ if s.body.pose.piece == .o then [] else [.half,.ccw]

private theorem pick_button (g : Guard u) (a : Before u p) (v : Bool) (k : Key)
    (soft : k ≠ .soft) (drop : k ≠ .drop) :
    ∃ j ∈ inputs p, (press u.world {p with soft:=v} k).square =
      ({button u.world p j with soft:=v} : State).square := by
  have same : press u.world {p with soft:=v} k = {button u.world p k with soft:=v} := by
    have live (b : Bool) : ({p with soft:=b} : State).done = false := a.live
    simp only [button,press,live,Bool.false_eq_true,if_false]
    cases k <;> try contradiction
    all_goals simp only [shift,rotate,swap,a.slow g,Bool.false_eq_true,if_false]
    all_goals repeat' first | rfl | split
  rw [same]
  by_cases mem : k ∈ inputs p
  · exact ⟨k,mem,rfl⟩
  have o : p.body.pose.piece = .o := by
    apply Classical.byContradiction;intro other
    cases k <;> simp [inputs,other] at mem soft drop
  have key : k = .half ∨ k = .ccw := by
    cases k <;> simp [inputs,o] at mem soft drop ⊢
  refine ⟨.cw,by simp [inputs],?_⟩
  let x := {p with soft:=false}
  have live : x.done = false := a.live
  have eq (r : Rotation) : (rotate u.world x r).square = (rotate u.world x 1).square :=
    (o_rotation u.world x o 1 r).symm.trans (o_rotation u.world x o 1 1)
  rcases key with rfl|rfl
  · change ({press u.world x .half with soft:=v} : State).square =
      ({press u.world x .cw with soft:=v} : State).square
    simp only [press,live,Bool.false_eq_true,if_false]
    exact congrArg (fun s => {s with soft:=v}) (eq 2)
  · change ({press u.world x .ccw with soft:=v} : State).square =
      ({press u.world x .cw with soft:=v} : State).square
    simp only [press,live,Bool.false_eq_true,if_false]
    exact congrArg (fun s => {s with soft:=v}) (eq 3)

-- As in Boundary, check only local outgoing edges of the finite exact
-- prefix. A failed button can match its own key. The two wait modes
-- start at the same clock; there are no outgoing waits from seeds here.
structure Table where
  pre : List State
  seeds : List State
  locks : List State

structure Closed (u : Window) (f : Table) : Prop where
  root : u.root.1 ∈ f.pre
  paths : ∀ p ∈ f.pre, Prefix u p
  frontier : ∀ q ∈ f.seeds, Seed u q
  early : ∀ q ∈ f.locks, Early u q
  taps : ∀ p ∈ f.pre, ∀ k ∈ inputs p, let q := button u.world p k
    q.done = false → (∃ r ∈ f.pre, key q = key r) ∨ (∃ r ∈ f.seeds, key q = key r)
  falls : ∀ p ∈ f.pre, ∀ v, let q := wait u.world p v
    (q.done = false → ∃ r ∈ f.seeds, key q = key r) ∧
    (q.locked → ∃ r ∈ f.locks, q.target.key = r.target.key)

variable {f : Table}

-- No cutoff, priority or goal choice enters this certificate. In
-- particular, settling one signature does not invalidate the table.
theorem reuse {v : Window} (ok : Closed u f) (world : u.world = v.world)
    (root : u.root.1 = v.root.1) : Closed v f := by
  have pre (s : State) (path : Prefix u s) : Prefix v s := by
    induction path with
    | root => rw [root];exact .root
    | tap _ k live outside ih =>
      rw [world] at live outside ⊢
      exact .tap ih k live outside
  refine ⟨by rw [← root];exact ok.root,fun s mem => pre s (ok.paths s mem),?_,?_,?_,?_⟩
  · intro s mem
    cases ok.frontier s mem with
    | tap path k live reg =>
      rw [world] at live reg ⊢
      exact .tap (pre _ path) k live reg
    | fall path soft live =>
      rw [world] at live ⊢
      exact .fall (pre _ path) soft live
  · intro s mem
    obtain ⟨p,path,soft,eq,locked⟩ := ok.early s mem
    exact ⟨p,pre p path,soft,by rwa [← world],locked⟩
  · rw [← world];exact ok.taps
  · rw [← world];exact ok.falls

def Result (u : Window) (f : Table) (t : Nat) :=
  (∃ q ∈ f.locks, u.Earned q t) ∨ (∃ q ∈ f.seeds, ∃ l, u.Win q l t)

private theorem via_seed (g : Guard u) (ok : Closed u f) (live : Live u p)
    (mem : ∃ r ∈ f.seeds, key p = key r) (v : Bool) (win : u.Win {p with soft:=v} l t) :
    Result u f t := by
  obtain ⟨r,inside,eq⟩ := mem
  have ready := ((ok.frontier r inside).live g).1
  exact Or.inr ⟨r,inside,sync v::l,synced ready.on v (square (same_key g live ready eq v) win)⟩

private theorem follows (g : Guard u) (ok : Closed u f) (mem : p ∈ f.pre)
    (v : Bool) (win : u.Win {p with soft:=v} l t) : Result u f t := by
  have a := ((ok.paths p mem).before g).1
  have safe : 0 < p.safe.val := a.liveAt.safe g
  induction l generalizing p v with
  | nil =>
    have locked : p.locked = true := win.1
    have := a.live
    simp [State.done,locked] at this
  | cons action tail ih =>
    let s := {p with soft:=v}
    have on : s.done = false := a.live
    have stay (b : Bool) (yes : u.Win {p with soft:=b} tail t) : Result u f t := ih mem b yes a safe
    cases action with
    | release k =>
      change u.Win ((motion u.world).step s (.release k)) tail t at win
      cases k <;> try exact stay v win
      simp only [motion,Motion.step,on,Bool.false_eq_true,if_false] at win;exact stay false win
    | press k =>
      change u.Win (press u.world s k) tail t at win
      by_cases soft : k = .soft
      · subst k;simp only [press,on,Bool.false_eq_true,if_false] at win;exact stay true win
      by_cases drop : k = .drop
      · subst k
        rw [show press u.world s .drop = s by simp [press,on,show 0 < s.safe.val from safe]] at win
        exact stay v win
      obtain ⟨j,listed,same⟩ := pick_button g a v k soft drop
      let b := button u.world p j
      have paid : u.Win {b with soft:=v} tail t := square same win
      have live : b.done = false := by
        cases done : b.done with
        | false => rfl
        | true =>
          have stoppedAt : ({b with soft:=v} : State).done = true := done
          unfold Win play at paid;rw [stopped _ _ _ stoppedAt] at paid
          have off := (Timed.press_safety u.world {p with soft:=false} a.live j).2 paid.1
          exact False.elim ((Nat.ne_of_gt safe) off)
      have next := tapped a j live
      rcases ok.taps p mem j listed live with ⟨r,inside,eq⟩|seed
      · have ready := ((ok.paths r inside).before g).1
        exact ih inside v (square (same_key g next.liveAt ready.liveAt eq v) paid) ready
          (ready.liveAt.safe g)
      · exact via_seed g ok next.liveAt seed v paid
    | wait d =>
      change u.Win (gravity u.world s d) tail t at win
      cases cut : legalCut s d with
      | false =>
        rw [show gravity u.world s d = s by simp [gravity,cut]] at win
        exact stay v win
      | true =>
        have eq := (only_cut (p:=s) g a.now d).mp cut
        subst d
        let b := wait u.world p v
        change u.Win b tail t at win
        obtain ⟨reach,time,safety⟩ := waited g a v
        cases done : b.done with
        | false =>
          have next : Live u b := ⟨reach,done,.inr ⟨time,safety⟩⟩
          exact via_seed g ok next ((ok.falls p mem v).1 done) b.soft win
        | true =>
          unfold Win play at win;rw [stopped _ _ _ done] at win
          obtain ⟨r,inside,keyEq⟩ := (ok.falls p mem v).2 win.1
          obtain ⟨_,locked,time',_⟩ := earliest g (ok.early r inside)
          refine Or.inl ⟨r,inside,locked,by rw [← keyEq];exact win.2.1,?_⟩
          rw [← win.2.2,here,here,time',show b.now.val = _ from time]

private theorem prepend (r : u.reached q) (win : u.Win q l t) : ∃ path, u.Win u.root.1 path t := by
  obtain ⟨path,rfl⟩ := r
  exact ⟨path++l,by simpa only [Win,play,List.foldl_append] using win⟩

-- Equality at every absolute beat, not just inclusion of signatures.
-- The goal predicate is unrestricted, so it may be a single key.
theorem partition (g : Guard u) (ok : Closed u f) (t : Nat) :
    (∃ l, u.Win u.root.1 l t) ↔ Result u f t := by
  constructor
  · rintro ⟨l,win⟩;exact follows g ok ok.root u.root.1.soft win
  · rintro (⟨r,mem,earned⟩|⟨r,mem,l,win⟩)
    · exact prepend (earliest g (ok.early r mem)).1 (l:=[]) earned
    · exact prepend ((ok.frontier r mem).live g).1.reach win

-- Return to the actual controller, including presses/releases and the
-- absolute tick rather than a beat relative to a chosen frontier node.
theorem physical (g : Guard u) (ok : Closed u f) (ticks : Nat) :
    (∃ z, u.goals z.key ∧ ∃ keys, Allowed u.world u.root z keys ticks) ↔
      ticks%5 = 0 ∧ Result u f (ticks/5) := by
  have grid : u.root.1.now.val%5 = 0 := by have := g.ninth;omega
  rw [← partition g ok]
  constructor
  · rintro ⟨z,goal,keys,allowed⟩
    have path := allowed_run _ _ _ _ _ allowed
    let trace := normalize (motion u.world) (repeatController u.world) u.root keys
    have time := aligned (u:=u) (b:=play u.world u.root.1 trace) grid ⟨trace,rfl⟩
    refine ⟨?_,trace,?_⟩
    all_goals
      unfold Run Executes score at path
      simp only [play,trace,normalize_exact,Win] at time ⊢
      split at path
      · rename_i result
        obtain ⟨locked,key⟩ := (Bool.and_eq_true ..).mp result
        rw [← Option.some.inj path]
        first | exact time | exact ⟨locked,by rwa [of_decide_eq_true key],rfl⟩
      · cases path
  · rintro ⟨exactTick,path,win⟩
    let q := play u.world u.root.1 path
    have reach : u.reached q := ⟨path,rfl⟩
    have time := aligned grid reach
    have yes : u.Earned q (ticks/5) := win
    have beat : q.now.val/5 = ticks/5 := yes.2.2
    refine ⟨q.target,yes.2.1,realize path,[],by simp [openings,grid],realize path,rfl,?_⟩
    change Run u.world u.root q.target (realize path) ticks
    unfold Run Executes
    rw [realize_exact]
    change score q.target q = some ticks
    simp [score,yes.1,show q.now.val = ticks by omega]

-- Reuse the same offer, rank and dominance rules as the Exact agenda.
-- The parent supplies only the initial lower bound: each seed keeps
-- its own actual clock. Since the seeds are live, none is a forced hit.
def load (u : Window) (seeds : List State) (q : Bins) :=
  seeds.foldl (offer u ⟨u.root.1,u.first⟩) q

def initial (u : Window) (f : Table) := load u f.seeds ⟨[],none⟩

-- A single-deadline pass admits exactly the same probes. The common
-- finish bound does not require a particular order of the two clocks.
theorem single (one : u.first = u.last) (inside : here p ≤ u.last) :
    u.rank p u.first = if u.allows p (u.last-here p) then some u.last else none := by
  simp [rank,one,Nat.max_eq_right inside]

private theorem ranked (ok : Sound u) (a : Live u p) (win : u.Win p l t)
    (need : u.Need t) (last : t ≤ u.last) :
    ∃ r, u.rank p u.first = some r ∧ u.first ≤ r ∧ here p ≤ r ∧ r ≤ t := by
  obtain ⟨path,yes⟩ := prepend a.reach win
  exact two_probes u p u.first t win.after last (ok.floor path t yes)
    (fun now => ok.now p a.reach a.on (by rwa [now]) l (by rwa [now]) (by rwa [now]))
    (ok.later p a.reach a.on l t win need)

private def Kept (u : Window) (q : Bins) (p : State) :=
  ∀ l t, u.Win p l t → u.Need t → t ≤ u.last →
    ∃ x ∈ q.slots, ∃ k, u.Win x.state k t

variable {bins : Bins}

private theorem one (g : Guard u) (ok : Sound u) (valid : Valid u bins) (a : Live u p) :
    let next := offer u ⟨u.root.1,u.first⟩ bins p
    Valid u next ∧ (∀ x ∈ bins.slots, x ∈ next.slots) ∧ Kept u next p := by
  have safe := a.safe g
  have off : p.locked = false := by have := a.on;simp [State.done] at this;exact this.1
  have paid : u.paid p = false := by simp [Window.paid,off]
  have strict (l t) (win : u.Win p l t) (last : t ≤ u.last) : here p < u.last := by
    have le := win.after
    by_cases eq : here p = t
    · rw [← eq] at win;have := win.same_time_safe a.on;omega
    · omega
  simp only [offer,paid,Bool.false_eq_true,if_false,a.on,Bool.false_or,show p.safe.val != 0 by
    exact (bne_iff_ne ..).mpr (Nat.ne_of_gt safe),Bool.and_true,beq_iff_eq]
  split
  · exact ⟨valid,fun _ h => h,fun l t win _ last => by have := strict l t win last;omega⟩
  · rename_i timely
    split
    · exact ⟨valid,fun _ h => h,fun l t win _ last => by have := strict l t win last;omega⟩
    · cases r : u.rank p u.first with
      | none =>
        refine ⟨valid,fun _ h => h,fun l t win need last => ?_⟩
        obtain ⟨_,yes,_⟩ := ranked ok a win need last
        rw [r] at yes;cases yes
      | some bucket =>
        dsimp only;split
        · rename_i seen
          obtain ⟨x,mem,dom⟩ := List.any_eq_true.mp seen
          have prior := valid.items x mem
          refine ⟨valid,fun _ h => h,fun l t win _ last => ?_⟩
          obtain ⟨k,_,yes⟩ := replace ok prior.reached prior.live a.reach a.on
            (of_decide_eq_true dom) win last
          exact ⟨x,mem,k,yes⟩
        · have limits : u.first ≤ bucket ∧ here p ≤ bucket ∧ bucket ≤ u.last := by
            have := ok.range.2
            simp only [rank] at r
            split at r
            · cases r;omega
            · split at r
              · rename_i later
                have lt := of_decide_eq_true ((Bool.and_eq_true ..).mp later).1
                cases r;omega
              · cases r
          have pin : Pinned u ⟨p,bucket⟩ := by
            refine ⟨a.reach,a.on,limits.1,limits.2.1,limits.2.2,fun l t win need last => ?_⟩
            obtain ⟨_,yes,_,_,le⟩ := ranked ok a win need last
            rw [r] at yes;cases yes;exact le
          refine ⟨⟨?_,valid.saved⟩,fun _ h => List.mem_cons.mpr (.inr h),
            fun l _ win _ _ => ⟨_,List.mem_cons_self ..,l,win⟩⟩
          intro x h
          rcases List.mem_cons.mp h with rfl|old
          · exact pin
          · exact valid.items _ old

private theorem loaded (g : Guard u) (ok : Sound u) (valid : Valid u bins)
    (xs : List State) (live : ∀ x ∈ xs, Live u x) :
    let next := load u xs bins
    Valid u next ∧ (∀ x ∈ bins.slots, x ∈ next.slots) ∧ ∀ x ∈ xs, Kept u next x := by
  induction xs generalizing bins with
  | nil => exact ⟨valid,fun _ h => h,by simp⟩
  | cons s tail ih =>
    obtain ⟨v,add,step⟩ := one g ok valid (live s (List.mem_cons_self ..))
    obtain ⟨done,keep,others⟩ := ih v (fun x mem => live x (List.mem_cons.mpr (.inr mem)))
    refine ⟨done,fun x mem => keep _ (add x mem),fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|later
    · intro l t win need last
      obtain ⟨x,inside,k,paid⟩ := step l t win need last
      exact ⟨x,keep x inside,k,paid⟩
    · exact others x later

-- Only after the natural locks are recorded and removed from the
-- outstanding goals do the queued seeds alone replace the old root.
def Queued (u : Window) (f : Table) (t : Nat) :=
  ∃ x ∈ (initial u f).slots, ∃ k, u.Win x.state k t

theorem seeded (g : Guard u) (ok : Sound u) (checked : Closed u f)
    (settled : ∀ s ∈ f.locks, u.goals s.target.key = false) :
    Valid u (initial u f) ∧
    (∀ t, Queued u f t → ∃ l, u.Win u.root.1 l t) ∧
    ∀ l t, u.Win u.root.1 l t → u.Need t → t ≤ u.last → Queued u f t := by
  have empty : Valid u ⟨[],none⟩ := by constructor <;> simp
  obtain ⟨valid,_,keep⟩ := loaded g ok empty f.seeds (fun x mem => ((checked.frontier x mem).live g).1)
  refine ⟨valid,?_,?_⟩
  · rintro t ⟨x,mem,k,win⟩
    exact prepend (valid.items x mem).reached win
  · intro l t win need last
    rcases (partition g checked t).mp ⟨l,win⟩ with ⟨s,mem,_,goal,_⟩|⟨s,mem,k,paid⟩
    · rw [settled s mem] at goal;cases goal
    · exact keep s mem k t paid need last

-- Compare the minimum over all queued suffixes with the public
-- single-root Agenda sweep, including an empty window and any ties.
theorem optimal (g : Guard u) (ok : Sound u) (checked : Closed u f)
    (settled : ∀ s ∈ f.locks, u.goals s.target.key = false) (tie : Tie) :
    match Agenda.sweep u tie with
    | none => ∀ t, Queued u f t → u.last < t
    | some s => Queued u f (here s) ∧ ∀ t, Queued u f t → here s ≤ t := by
  obtain ⟨_,back,all⟩ := seeded g ok checked settled
  have ref := Agenda.correct ok tie
  cases e : Agenda.sweep u tie with
  | none =>
    rw [e,Window.Answer] at ref
    intro t h;obtain ⟨l,win⟩ := back t h;exact ref l t win
  | some s =>
    rw [e,Window.Answer] at ref
    obtain ⟨⟨⟨path,eq⟩,paid,_,last⟩,best⟩ := ref
    have win : u.Win u.root.1 path (here s) := by
      unfold Win;rw [eq]
      obtain ⟨locked,goal⟩ := (Bool.and_eq_true ..).mp paid
      exact ⟨locked,goal,rfl⟩
    refine ⟨all path _ win best last,?_⟩
    intro t h;obtain ⟨l,yes⟩ := back t h;exact best l t yes

end FirstLock.FirstCut
