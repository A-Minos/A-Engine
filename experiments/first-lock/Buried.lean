import Approach

/- A goal with no incoming vertical edge cannot be entered from the air
   during its locking wait. Spend at least one beat after arriving live. -/
namespace FirstLock.Buried
open Agenda TurnTravel

-- Only membership of a predecessor is relevant, not its index or Spin.
-- The destination of a one-row fall is always the plain Spin vertex.
structure Cover (u : Window) (d : Suffix.Slice) (above : Target → List Target) : Prop where
  regular : Dominance.Regular u.root.1.body
  free : blocked u.world.board u.root.1.body.pose = false
  held : u.root.1.held
  still : ∀ s, u.reached s → s.done = false → here s ≤ u.last → u.world.instant s = false
  start : u.root.1.target ∈ d.net.vertices
  edge : ∀ z ∈ d.net.vertices, ∀ k, k ≠ .hold → Spatial.edge u.world z k ∈ d.net.vertices
  down : ∀ z ∈ d.net.vertices, grounded u.world.board z.pose = false → above (below z) ≠ []
  hit : ∀ z ∈ d.net.vertices, grounded u.world.board z.pose → u.goals z.key → d.graph.goal z
  buried : ∀ z ∈ d.net.vertices, d.graph.goal z → above z = []

variable {u : Window} {d : Suffix.Slice} {above : Target → List Target}
  {s : State} {l : List Action} {t cut : Nat}

private def Exit (u : Window) (d : Suffix.Slice) (start : Target) (q : State) :=
  q.target ∈ d.net.vertices ∧ (q.locked → grounded u.world.board q.body.pose ∧
    (u.goals q.target.key → q.target = start))

private theorem descent (g : Cover u d above) (v : Active u.world s.body)
    (mem : s.target ∈ d.net.vertices) (on : s.locked = false)
    (dt : Scalar) (force : Bool) (n : Nat) (x : Scalar) :
    Exit u d s.target (descend u.world dt force n x s) := by
  induction n generalizing s x with
  | zero => rw [descend];exact ⟨mem,by simp [on]⟩
  | succ n ih =>
    by_cases stop : x ≤ 0
    · rw [descend,if_pos stop];exact ⟨mem,by simp [on]⟩
    rw [descend,if_neg stop];dsimp only
    cases floor : grounded u.world.board s.body.pose with
    | true =>
      let b := {s.body with locking:=s.body.locking+dt}
      have same : slam u.world 41 b = b := by
        rw [slam,Dominance.supported u.world b v.good floor 1]
      have stays (q : State) (eq : q.target = s.target) : Exit u d s.target q := by
        have place : q.body.pose = s.body.pose := congrArg Target.pose eq
        exact ⟨by rwa [eq],fun _ => ⟨by rwa [place],fun _ => eq⟩⟩
      rw [Dominance.supported _ _ v.good floor];dsimp only;split
      · apply stays;simp only [lock,State.target,same]
      · exact stays _ rfl
    | false =>
      let step := if x < 1 then x else (1:Scalar)
      have size : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge stop,Int.le_of_lt ‹_›⟩
        · decide
      obtain ⟨b,fall,active,spin,loc⟩ := clear_step v floor step size.1 size.2
      let next := {s with body:=Timed.erased s.body b}
      have valid : Active u.world next.body := by
        dsimp only [next,Timed.erased];split <;> exact active
      rw [fall];change Exit u d s.target (descend u.world dt force n (x-step) next)
      rcases loc with ⟨_,eq⟩|⟨place,diff⟩
      · have same : next.target = s.target := by simp [next,Timed.erased,State.target,eq,spin]
        rw [←same];exact ih valid (by rwa [same]) on _
      · have moved : next.target = below s.target := by
          rw [place] at diff
          simp only [next,State.target,Timed.erased,(beq_eq_false_iff_ne ..).mpr diff,
            Bool.false_eq_true,if_false,place,below]
        have indexed : next.target ∈ d.net.vertices := by
          have atRow := g.edge _ mem .soft (by decide)
          rw [Spatial.edge,if_neg (by exact Bool.eq_false_iff.mp floor)] at atRow
          rw [moved];exact atRow
        let q := descend u.world dt force n (x-step) next
        obtain ⟨member,arrived⟩ := ih valid indexed on (x-step)
        refine ⟨member,fun locked => ?_⟩
        obtain ⟨ground,eq⟩ := arrived locked
        refine ⟨ground,fun goal => ?_⟩
        have empty : above q.target = [] := g.buried _ member (g.hit _ member ground goal)
        rw [eq goal,moved] at empty
        exact False.elim (g.down _ mem floor empty)

private theorem wait (g : Cover u d above) (v : Active u.world s.body)
    (mem : s.target ∈ d.net.vertices) (live : s.done = false) (a : Fin 10) :
    Exit u d s.target (gravity u.world s a) := by
  have on : s.locked = false := by simp [State.done] at live;exact live.1
  cases legal : legalCut s a with
  | false => rw [show gravity u.world s a = s by simp [gravity,legal]];exact ⟨mem,by simp [on]⟩
  | true =>
    let next := {s with now:=Fin.ofNat' (endTick s a) (by decide),safe:=cap 7 (s.safe.val-1)}
    let force := s.body.resets.val ≥ 15 && grounded u.world.board s.body.pose
    let dt := duration s a
    have pass := descent (s:=next) g v mem on dt force 41 (fallDistance u.world s dt force)
    simp only [gravity,live,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
    split <;> exact pass

private theorem press_mem (g : Cover u d above) (mem : s.target ∈ d.net.vertices)
    (v : Active u.world s.body) (held : s.held) (live : s.done = false)
    (still : u.world.instant s = false) (k : Key) (on : (press u.world s k).done = false) :
    (press u.world s k).target ∈ d.net.vertices := by
  have side (dx : Int) : (shift u.world s dx).target = Spatial.side u.world s.target dx := by
    simp only [shift,still,Bool.false_eq_true,if_false,Spatial.side,State.target]
    split
    · rfl
    · simp only [(after_delay _).1,(after_delay _).2.1]
  have turnAt (r : Rotation) : (rotate u.world s r).target = Spatial.twist u.world s.target r := by
    simp only [rotate,v.good.kick,Spatial.twist,State.target]
    cases turn u.world.board s.body.pose r with
    | none => rfl
    | some pair => simp only [Body.turn,(after_delay _).1,(after_delay _).2.1]
  simp only [press,live,Bool.false_eq_true,if_false] at on ⊢
  cases k with
  | hold => simp only [swap,held,if_true];exact mem
  | soft => exact mem
  | drop =>
    dsimp only at on ⊢
    split at on
    · rw [if_pos ‹_›];exact mem
    · cases on
  | left => rw [side];exact g.edge _ mem .left (by decide)
  | right => rw [side];exact g.edge _ mem .right (by decide)
  | cw => rw [turnAt];exact g.edge _ mem .cw (by decide)
  | half => rw [turnAt];exact g.edge _ mem .half (by decide)
  | ccw => rw [turnAt];exact g.edge _ mem .ccw (by decide)

private theorem covered (g : Cover u d above) (reach : u.reached s) (live : s.done = false)
    (time : here s ≤ u.last) : Active u.world s.body ∧ s.target ∈ d.net.vertices := by
  have initial := regular_active g.free g.regular
  obtain ⟨l,rfl⟩ := reach
  refine ⟨(path u.world u.root.1 l initial).1,?_⟩
  suffices ∀ x, u.reached x → Active u.world x.body → x.target ∈ d.net.vertices →
      (play u.world x l).done = false → here (play u.world x l) ≤ u.last →
      (play u.world x l).target ∈ d.net.vertices from this _ ⟨[],rfl⟩ initial g.start live time
  clear live time
  induction l with
  | nil => exact fun _ _ _ mem _ _ => mem
  | cons a l ih =>
    intro x reached active mem on date
    let q := (motion u.world).step x a
    have clock := Nat.le_trans (Agenda.lower u.world x (a::l)) date
    have wasLive : x.done = false := by
      apply Bool.eq_false_iff.mpr;intro done
      rw [play,Dominance.stopped _ _ _ done,done] at on;cases on
    have next : q.done = false := by
      apply Bool.eq_false_iff.mpr;intro done
      change (l.foldl (motion u.world).step q).done = false at on
      rw [Dominance.stopped _ _ _ done,done] at on;cases on
    apply ih q (reached.extend [a]) (path u.world x [a] active).1 _ on date
    cases a with
    | wait a => exact (wait g active mem wasLive a).1
    | release k =>
      cases k <;> try exact mem
      simp only [q,motion,Motion.step,wasLive,Bool.false_eq_true,if_false];exact mem
    | press k =>
      have held : x.held := by obtain ⟨p,rfl⟩ := reached;exact Approach.held_forever _ _ p g.held
      exact press_mem g mem active held wasLive (g.still x reached wasLive clock) k next

-- Split the original tape at the first lock. Failed taps, illegal waits
-- and releases stay in the prefix; the absorbed suffix is not discarded.
theorem reserve (g : Cover u d above) (reach : u.reached s) (live : s.done = false)
    (win : u.Win s l t) (time : t ≤ cut) (hi : cut ≤ u.last) (safe : cut-here s < s.safe.val) :
    ∃ pre a tail, l = pre ++ Action.wait a :: tail ∧
      let q := play u.world s pre
      q.done = false ∧ legalCut q a ∧ here q + a.val + 1 = t ∧
      gravity u.world q a = play u.world s l ∧
      q.target = (play u.world s l).target ∧ grounded u.world.board q.body.pose ∧
      q.target ∈ d.net.vertices ∧ d.graph.goal q.target := by
  induction l generalizing s with
  | nil =>
    have locked : s.locked := win.1
    simp [State.done,locked] at live
  | cons act l ih =>
    let q := (motion u.world).step s act
    have child : u.Win q l t := win
    have earlier := win.after
    have stamp := child.after
    cases done : q.done with
    | false =>
      have decay : here s+s.safe.val ≤ here q+q.safe.val := Suffix.safety u.world s [act]
      obtain ⟨pre,a,tail,eq,ok⟩ := ih (s:=q) (reach.extend [act]) done child (by omega)
      exact ⟨act::pre,a,tail,by rw [eq];rfl,ok⟩
    | true =>
      have absorbed : play u.world s (act::l) = q := Dominance.stopped _ _ _ done
      have earn : u.Earned q t := by rw [←absorbed];exact win
      have later : here s < here q := by
        have now := earn.2.2
        by_cases same : here s = t
        · have zero := (show u.Win s (act::l) (here s) by rwa [same]).same_time_safe live
          omega
        · omega
      have change : q.now ≠ s.now := by intro eq;unfold here at later;rw [eq] at later;omega
      cases act with
      | press k => exact False.elim (change (press_clock ..))
      | release k =>
        apply False.elim;apply change
        cases k <;> try rfl
        simp only [q,motion,Motion.step];split <;> rfl
      | wait a =>
        have legal : legalCut s a := by
          cases ok : legalCut s a
          · exact False.elim (change (by simp [q,motion,Motion.step,gravity,ok]))
          · rfl
        obtain ⟨valid,mem⟩ := covered g reach live (by omega)
        obtain ⟨floor,stay⟩ := (wait g valid mem live a).2 earn.1
        have same : q.target = s.target := stay earn.2.1
        have place : q.body.pose = s.body.pose := congrArg Target.pose same
        have ground : grounded u.world.board s.body.pose := by rwa [←place]
        have goal : u.goals s.target.key := by rw [←same];exact earn.2.1
        have elapsed : here s + a.val + 1 = t := by
          have date : here (gravity u.world s a) = t := earn.2.2
          rw [here,gravity_clock _ _ _ live legal,endTick] at date
          unfold here;omega
        exact ⟨[],a,l,rfl,live,legal,elapsed,absorbed.symm,same.symm.trans
          (congrArg State.target absorbed.symm),ground,mem,g.hit _ mem ground goal⟩

open Suffix

variable {r : Suffix.Rows} {clock : Nat → Age} {inside : State → Bool}

-- A live supported goal has a fixed ANY offer at zero, then at every
-- longer budget via the dt=1 test of the preceding level.
private theorem offer (hard : d.hard u) (hit : d.graph.goal s.target)
    (floor : grounded u.world.board s.body.pose) (k : Nat)
    (cap : d.cap k s.target = some 63)
    (prior : 0 < k → (r (k-1)).cost s.target = Suffix.any) :
    Offer.fixed Suffix.any ∈ proposals d u r k s.target := by
  cases k with
  | zero => simp [proposals,hard,hit]
  | succ k =>
    have last : (r k).cost s.target = Suffix.any := prior (by omega)
    have empty : Timed.clearance u.world 41 s.target.pose = 0 := by
      rw [Timed.clearance,if_pos (show grounded u.world.board s.target.pose from floor)]
    rw [proposals,if_neg (by omega),cap]
    dsimp only
    apply List.mem_append_of_mem_right
    rw [show Space.values 10 = 0 :: (Space.values 9).map Fin.succ from rfl,List.map_cons,List.join]
    apply List.mem_append_of_mem_left
    simp [empty,show (0:Fin 10).val = 0 from rfl,last]

-- Local checking must include earlier deadlines, not just accepted win
-- times. In particular cut-1 can precede the first queried deadline.
def allCuts (u : Window) := {u with first:=0}

private theorem terminal (ok : Local (allCuts u) d r clock inside)
    (hard : d.hard u) (reach : u.reached s) (on : s.done = false)
    (floor : grounded u.world.board s.body.pose) (hit : d.graph.goal s.target)
    (full : ∀ i, i ≤ u.last-here s → d.cap i s.target = some 63)
    (k : Nat) (hi : here s+k ≤ u.last) : base d r k s := by
  cases idx : d.indexed s with
  | false => simp [base,idx]
  | true =>
    have member := ok.contains (x:=s) reach on (show here s ≤ u.last by omega)
    have checks := ((Bool.and_eq_true ..).mp (ok.test s member on (by
      change here s ≤ u.last;omega))).2
    have turn (i : Nat) (bound : here s+i ≤ u.last) : capOK d i s := by
      rw [capOK,full i (by omega)]
      exact decide_eq_true (by omega)
    have cost : (r k).cost s.target = Suffix.any := by
      have placed (k : Nat) (hi : here s+k ≤ u.last)
          (prev : 0 < k → (r (k-1)).cost s.target = Suffix.any) :
          (r k).cost s.target = Suffix.any := by
        have test := List.all_eq_true.mp checks ⟨k,by change k < u.last-here s+1;omega⟩
          (Space.mem_values _)
        have storedAt : stored (allCuts u) d r k (clock k) s := by
          have checked : checkAt (allCuts u) d r k (clock k) s :=
            ((Bool.or_eq_true ..).mp test).resolve_left fun h =>
              Nat.not_lt_zero _ (of_decide_eq_true h)
          have yes : d.hard (allCuts u) := hard
          simp only [checkAt,yes,Bool.not_true,Bool.false_and,Bool.false_or,Bool.and_eq_true] at checked
          exact checked.1
        simp only [stored,idx,turn k hi,Bool.not_true,Bool.false_eq_true,if_false,Bool.false_or] at storedAt
        have send := offer (r:=r) (u:=allCuts u) hard hit floor k (full k (by omega)) prev
        have pass := List.all_eq_true.mp storedAt _ send
        have le : ((r k).cost s.target).le Suffix.any :=
          of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp pass).1).2
        exact (Need.mk.injEq ..).mpr ⟨Nat.le_antisymm le.1 (Nat.zero_le _),
          Nat.le_antisymm le.2 (Nat.zero_le _)⟩
      induction k with
      | zero => exact placed 0 hi (by omega)
      | succ k ih => exact placed (k+1) hi (fun _ => ih (by omega))
    simp [base,idx,cost,turn k hi,Need.allows,Suffix.any,threshold]

-- Carry a live label backwards without manufacturing a hard-drop tape.
-- The local edge test uses the real source age and this shorter cut.
private theorem carry (ctx : Context u d) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (u.last-here u.root.1))
    (reach : u.reached s) (lo : u.first ≤ cut) (hi : cut ≤ u.last)
    (on : (play u.world s l).done = false) (time : here (play u.world s l) ≤ cut)
    (endAt : base d r (cut-here (play u.world s l)) (play u.world s l)) :
    base d r (cut-here s) s := by
  induction l generalizing s with
  | nil => exact endAt
  | cons a l ih =>
    let y := (motion u.world).step s a
    have live : s.done = false := by
      apply Bool.eq_false_iff.mpr;intro done
      rw [play,Dominance.stopped _ _ _ done,done] at on;cases on
    have child : y.done = false := by
      apply Bool.eq_false_iff.mpr;intro done
      change (l.foldl (motion u.world).step y).done = false at on
      rw [Dominance.stopped _ _ _ done,done] at on;cases on
    have before : here y ≤ cut := Nat.le_trans (Agenda.lower u.world y l) time
    have start : here u.root.1 ≤ here s := by
      obtain ⟨p,rfl⟩ := reach;exact Agenda.lower ..
    have order : here s ≤ here y := Agenda.lower u.world s [a]
    have mem := ok.contains reach live (by omega)
    have gate := hard_enabled d ctx.horizon reach (by omega)
    have later := ih (s:=y) (reach.extend [a]) on time endAt
    refine (Suffix.single ctx ok dated mem live gate a (cut-here s) start
      (by omega) (by omega) (by omega) (show (motion u.world).step s a = y from rfl) ?_).1
    rw [if_neg (by simp [child]),show (cut-here s)-(here y-here s) = cut-here y by omega]
    exact later

-- Slice::allows reads the turn cap at the original deadline, but the
-- appropriate fresh/immune Need at remaining.saturating_sub(1).
theorem admitted (g : Cover u d above) (ctx : Context u d)
    (ok : Local (allCuts u) d r clock inside) (dated : Dated d.build clock (u.last-here u.root.1))
    (hard : d.hard u)
    (full : ∀ z ∈ d.net.vertices, d.graph.goal z → ∀ i, i ≤ u.last-here u.root.1 →
      d.cap i z = some 63)
    (reach : u.reached s) (live : s.done = false) (win : u.Win s l t)
    (time : t ≤ cut) (hi : cut ≤ u.last) (safe : cut-here s < s.safe.val) :
    let left := cut-here s
    (!d.indexed s || (capOK d left s && ((r (left-1)).cost s.target).allows s)) = true := by
  have c : Context (allCuts u) d := ⟨ctx.horizon,ctx.shape,ctx.sdf,ctx.positive⟩
  obtain ⟨pre,a,_,_,on,_,stamp,_,_,floor,mem,hit⟩ := reserve g reach live win time hi safe
  let q := play u.world s pre
  have reached : u.reached q := reach.extend pre
  have start : here u.root.1 ≤ here q := by
    obtain ⟨p,e⟩ := reached;rw [←e];exact Agenda.lower ..
  have before : here q + a.val + 1 = t := stamp
  have last := terminal (s:=q) ok hard reached on floor hit
    (fun i h => full _ mem hit i (by omega)) (cut-1-here q) (by omega)
  have short : base d r (cut-1-here s) s :=
    carry (u:=allCuts u) (s:=s) (l:=pre) c ok dated reach (Nat.zero_le _) (by
      change cut-1 ≤ u.last;omega) on (show here q ≤ cut-1 by omega) last
  have original : base d r (cut-here s) s :=
    (propagate (u:=allCuts u) (x:=s) (l:=l) c ok dated reach live win cut
      (Nat.zero_le _) time hi).1
  rw [show cut-1-here s = cut-here s-1 by omega] at short
  cases idx : d.indexed s
  · simp [idx]
  · simp only [base,idx,Bool.not_true,Bool.false_or,Bool.and_eq_true] at original short ⊢
    exact ⟨original.1,short.2⟩

end FirstLock.Buried
