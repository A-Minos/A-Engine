import OrbitSchedule

/- A stalled aligned frame extends the schedule to the end of the
   constant-gravity window. The wait ending at beat 72010 still uses
   the old speed. Earlier rows and all the pre-saturation allowances
   are retained unchanged. -/
namespace FirstLock.OrbitFrame
open Scalar Agenda Aperture OrbitSchedule

variable {w : World} {root s : State} {d : Fin 10} {m a u : Nat} {t : OrbitSchedule.Table}
  {wanted : Spatial.Signature → Prop} {graph : Graph w root m wanted}

-- The best rate is gain / width microcells per beat. A wait ends
-- within its frame, so no division remainder carries into the next.
def envelope (gain width beats : Nat) : Nat :=
  beats / 10 * (10 * gain / width) + beats % 10 * gain / width

theorem envelope_step {gain width n d paid : Nat} (pos : 0 < width)
    (inside : n%10+d ≤ 10) (best : paid*width ≤ d*gain) :
    envelope gain width n + paid ≤ envelope gain width (n+d) := by
  have step : n%10*gain/width+paid ≤ (n%10+d)*gain/width := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) best
  unfold envelope
  rcases Nat.lt_or_eq_of_le inside with lt|eq
  · rw [show (n+d)/10 = n/10 by omega,show (n+d)%10 = n%10+d by omega,Nat.add_assoc]
    exact Nat.add_le_add_left step _
  · rw [eq] at step
    rw [show (n+d)/10 = n/10+1 by omega,show (n+d)%10 = 0 by omega,
      Nat.zero_mul,Nat.zero_div,Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    exact Nat.add_le_add_left step _

-- The last beat can exclude a late feeder exactly when these two
-- prices differ, regardless of the number of whole frames skipped.
theorem envelope_rise (gain width frames : Nat) :
    envelope gain width (10*frames+9) < envelope gain width (10*frames+10) ↔
      9*gain/width < 10*gain/width := by
  unfold envelope
  rw [show (10*frames+9)/10 = frames by omega,show (10*frames+9)%10 = 9 by omega,
    show (10*frames+10)/10 = frames+1 by omega,show (10*frames+10)%10 = 0 by omega,
    Nat.zero_mul,Nat.zero_div,Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.add_lt_add_iff_left]

-- a is the absolute start of the last complete priced frame. The
-- previous rise test is independent of equality of the two endpoints:
-- it determines whether the first slot could have omitted a feeder.
structure Stall (root : State) (t : OrbitSchedule.Table) (a : Nat) : Prop where
  boundary : a%10 = 0
  complete : t.last = a+10
  stable : t.last ≤ 72010
  started : here root < a
  mature : here root+young root ≤ a
  noRise : t.peak a ≤ t.peak (a-1)
  flat : t.peak t.last = t.peak a

def extend (t : OrbitSchedule.Table) := {t with last:=72010,peak:=fun u => t.peak (min u t.last)}

private def stamp (s : State) (u : Nat) := {s with now:=Fin.ofNat' (u*5) (by decide)}

private theorem ticks (s : State) (small : u ≤ 72010) : (stamp s u).now.val = u*5 := by
  simp only [stamp,Fin.ofNat',Nat.mod_eq_of_lt (show u*5 < 2^64 by omega)]

private theorem base (root : State) (early : u < 72010) : rateAt root u = root.gravity := by
  rw [rateAt,show u/10-max (here root/10) 7200 = 0 by omega];rfl

-- Any two slots in this frame are linked by a legal uncut interval.
-- Thus equality just at the endpoints forces all interior prices.
private theorem Stall.constant (h : Stall root t a) (plan : Filtered graph t)
    (lo : a ≤ u) (hi : u ≤ t.last) : t.peak u = t.peak a := by
  have end' := h.complete
  have aligned := h.boundary
  have margin := h.stable
  have after := h.started
  have edge (i j : Nat) (left : a ≤ i) (right : j ≤ t.last) (up : i ≤ j) :
      t.peak i ≤ t.peak j := by
    by_cases same : i = j
    · rw [same];exact Int.le_refl _
    let r := stamp root i
    let d : Fin 10 := ⟨j-i-1,by omega⟩
    have now : r.now.val = i*5 := ticks root (by omega)
    have clock : here r = i := by unfold here;omega
    have stop : here r+(d.val+1) = j := by dsimp only [d];omega
    have legal : legalCut r d := by
      simp only [legalCut,endTick,d,Bool.and_eq_true,decide_eq_true_eq];omega
    have enough : ready root r t d := by
      refine ⟨⟨by omega,by omega,by omega,?_⟩,legal,by omega⟩
      rw [base root (by omega)];rfl
    have step := plan.coast r d enough
    rwa [stop,clock] at step
  have low := edge a u (by omega) hi lo
  have high := edge u t.last lo (by omega) hi
  rw [h.flat] at high;omega

private def index (t : OrbitSchedule.Table) (a i : Nat) := if i < t.last then i else a+i%10

-- Every new interval maps to an already checked one with the same
-- two binary clock endpoints. The fields of the piece are untouched.
private structure Replay (root s : State) (d : Fin 10) (t : OrbitSchedule.Table) (a : Nat) : Prop where
  clock : ready root (stamp s (index t a (here s))) t d
  span : duration (stamp s (index t a (here s))) d = duration s d
  start : t.peak (index t a (here s)) = (extend t).peak (here s)
  finish : t.peak (index t a (here s)+(d.val+1)) = (extend t).peak (here s+(d.val+1))
  now : here (stamp s (index t a (here s))) = index t a (here s)
  past : index t a (here s) ≤ here s

private theorem Stall.replay (h : Stall root t a) (plan : Filtered graph t)
    (check : ready root s (extend t) d) : Replay root s d t a := by
  obtain ⟨⟨align,old,_,speed⟩,legal,limit⟩ := check
  change here s+(d.val+1) ≤ 72010 at limit
  have edge := of_decide_eq_true ((Bool.and_eq_true ..).mp legal).1
  have arrival : here s%10+(d.val+1) ≤ 10 := by unfold here;unfold endTick at edge;omega
  have end' := h.complete
  have aligned := h.boundary
  have margin := h.stable
  have after := h.started
  let i := index t a (here s)
  have slot : here root ≤ i ∧ i+(d.val+1) ≤ t.last ∧ i%10 = here s%10 ∧ i ≤ here s := by
    dsimp only [i,index];split <;> omega
  let q := stamp s i
  have now : q.now.val = i*5 := ticks s (by omega)
  have clock : here q = i := by unfold here;omega
  have next : legalCut q d := by
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq];omega
  have rate : q.gravity = rateAt root (here q) := by
    rw [base root (by omega)]
    change s.gravity = root.gravity
    rw [speed,base root (by omega)]
  have span : duration q d = duration s d := by
    have offset : q.now.val%50 = s.now.val%50 := by unfold here at slot;omega
    have stop : endTick q d-q.now.val = endTick s d-s.now.val := by unfold endTick;omega
    rw [duration,duration,offset,stop]
  have valid : ready root q t d := ⟨⟨by omega,by omega,by omega,rate⟩,next,by omega⟩
  refine ⟨valid,span,?_,?_,clock,slot.2.2.2⟩
  · change t.peak i = t.peak (min (here s) t.last)
    by_cases old : here s < t.last
    · rw [show i = here s from if_pos old,Nat.min_eq_left (by omega)]
    have paid := h.constant plan (u:=i) (by dsimp only [i,index];rw [if_neg old];omega) (by omega)
    rw [paid,Nat.min_eq_right (by omega),h.flat]
  · change t.peak (i+(d.val+1)) = t.peak (min (here s+(d.val+1)) t.last)
    by_cases old : here s < t.last
    · have same : i = here s := if_pos old
      rw [same,Nat.min_eq_left (by omega)]
    have start : a ≤ i := by dsimp only [i,index];rw [if_neg old];omega
    rw [h.constant plan (by omega) slot.2.1,Nat.min_eq_right (by omega),h.flat]

private theorem Replay.top_eq (h : Replay root s d t a) :
    top w (stamp s (index t a (here s))) d = top w s d := by
  let q := stamp s (index t a (here s))
  change fallDistance w {q with soft:=false,body:={q.body with turns:=63}} (duration q d) false = _
  rw [show duration q d = duration s d from h.span];rfl

private theorem Replay.prices {charge : Nat} (h : Replay root s d t a) (stall : Stall root t a)
    (p : Prices w root (stamp s (index t a (here s))) d m charge t) :
    Prices w root s d m charge (extend t) := by
  let q := stamp s (index t a (here s))
  have flight : distance w q d = distance w s d := by
    rw [distance,show duration q d = duration s d from h.span];rfl
  refine ⟨by rw [←flight];exact p.one,?_,by rw [←flight];exact p.progress,
    fun soft => by rw [←flight];exact p.soft soft,?_,
    fun plain single => by rw [←flight];exact p.single plain single,
    fun slow => by rw [←flight];exact p.entrance slow,?_⟩
  · intro plain small
    rw [←flight];exact p.fit plain small
  · intro plain;rw [←flight,←h.top_eq];exact p.ceiling plain
  · intro plain fits early
    have paid := p.allowance plain (by rw [flight];exact fits)
      (fun slow => by have := early slow;rw [h.now];have := h.past;omega)
    rw [flight,h.now] at paid
    by_cases same : here s < t.last
    · rw [index,if_pos same] at paid;exact paid
    · have mature : ¬s.body.turns.val < 63 := by
        intro slow;have := early slow
        have := stall.mature;have := stall.complete;omega
      rw [if_neg (by exact fun x => mature x.2)]
      rw [if_neg (by exact fun x => mature x.2)] at paid;exact paid

-- In the first slot of a repeated frame the incoming rose flag must
-- be false as well. If it were true in the template, a tied late row
-- omitted there might become available on repetition.
private theorem Replay.omitted {r : Int} (h : Replay root s d t a)
    (stall : Stall root t a) (plan : Filtered graph t)
    (omit : Omitted graph t (stamp s (index t a (here s))) d r) : Omitted graph (extend t) s d r := by
  obtain ⟨f,width,late,eq,rose⟩ := omit
  rw [h.now] at rose
  by_cases old : here s < t.last
  · rw [index,if_pos old] at rose
    refine ⟨f,width,late,eq,?_⟩
    simp only [extend,Nat.min_eq_left (show here s ≤ t.last by omega),
      Nat.min_eq_left (show here s-1 ≤ t.last by omega)]
    exact rose
  let i := index t a (here s)
  have start : a ≤ i := by dsimp only [i,index];rw [if_neg old];omega
  have end' : i ≤ t.last := by
    have past := h.clock.2.2
    rw [h.now] at past;change index t a (here s) ≤ t.last;omega
  have before := stall.started
  change i = here root ∨ t.peak (i-1) < t.peak i at rose
  have rising := rose.resolve_left (by omega)
  by_cases first : i = a
  · rw [first] at rising;exact False.elim (Int.not_lt.mpr stall.noRise rising)
  rw [stall.constant plan start end',stall.constant plan (u:=i-1) (by omega) (by omega)] at rising
  exact False.elim (Int.lt_irrefl _ rising)

private theorem Stall.rates (h : Stall root t a) (start : Initial w root) (plan : Filtered graph t) :
    Rates graph (extend t) := by
  have mature := h.mature
  have stop := h.complete
  have stable := h.stable
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s clock
    have pos : 0 ≤ root.gravity.units :=
      Int.le_trans (by decide : 0 ≤ (0:Scalar).units) start.ready.gravity.1
    rw [clock.2.2.2]
    by_cases early : here s < 72010
    · rw [base root early];exact pos
    have end' : here s ≤ 72010 := clock.2.2.1
    rw [rateAt,show here s/10-max (here root/10) 7200 = 1 by omega]
    change 0 ≤ (root.gravity+increment).units
    exact Int.le_trans (by decide : 0 ≤ (round 0 1).units)
      (TurnTravel.ordered (Int.add_nonneg pos (by decide)) (by decide))
  · intro u lo _
    exact plan.peak (min u t.last) (by omega) (by omega)
  · intro u lo _ young
    exact plan.reserve u lo (by omega) young
  · intro s d clock vertex outside charge
    have replay := h.replay plan clock
    exact replay.prices h (plan.prices _ _ replay.clock vertex outside charge)
  · intro s d clock
    have replay := h.replay plan clock
    have cost := plan.coast _ _ replay.clock
    rwa [replay.now,replay.start,replay.finish] at cost
  · intro s d clock slow young vertex outside charge unsat plain fits
    have check : ready root s t d :=
      ⟨⟨clock.1.1,clock.1.2.1,by omega,clock.1.2.2.2⟩,clock.2.1,by omega⟩
    have prior := plan.slow s d check slow young vertex outside charge unsat plain fits
    simp only [extend,OrbitSchedule.Opening,Nat.min_eq_left (show here s+(d.val+1) ≤ t.last by omega)]
    exact prior

-- No launch or exit price needs a test outside the original frame.
-- This transports the whole certificate, not a model in which a
-- multi-beat interval is replaced by a string of one-beat waits.
theorem Stall.repeat_frame (h : Stall root t a) (start : Initial w root) (plan : Filtered graph t)
    (miss : Closed graph t (t.last+1)) :
    Filtered graph (extend t) ∧ Closed graph (extend t) 72011 := by
  refine ⟨⟨h.rates start plan,?_⟩,?_⟩
  · intro s d r clock row
    have replay := h.replay plan clock
    rcases plan.fast _ _ r replay.clock row with bound|omit
    · left;rwa [replay.now,replay.start,replay.finish,replay.top_eq] at bound
    · exact Or.inr (replay.omitted h plan omit)
  · intro s clock _ row
    have replay := h.replay plan clock
    have last : here (stamp s (index t a (here s)))+1 ≤ t.last := replay.clock.2.2
    have bound := miss _ replay.clock (by omega) row
    rwa [replay.now,replay.start,replay.top_eq] at bound

theorem Stall.lower_bound (h : Stall root t a) (start : Initial w root) (plan : Filtered graph t)
    (miss : Closed graph t (t.last+1)) (keys : List Action)
    (paid : wanted (play w root keys).target.key) : 72011 ≤ here (play w root keys) := by
  obtain ⟨repeated,closed⟩ := h.repeat_frame start plan miss
  exact repeated.lower_bound start (Nat.le_refl _) closed keys paid

/- The plan can fold a preceding one-beat stay and a k-beat hit into
   a launch m rows higher. In a frame this is one uncut wait; across
   the boundary it is two waits without any intervening tap. -/
open BoundaryFlight.Stride (cell cell_range live_wait)
open TurnTravel (Active row)

variable {k : Nat}

structure Launch (w : World) (s : State) : Prop where
  sdf : w.handling.sdf = 41
  active : Active w s.body
  live : s.done = false
  aligned : s.now.val%5 = 0
  natural : s.soft = false
  full : s.body.turns.val = 63

structure Arrival (w : World) (s q : State) (n m : Nat) : Prop where
  next : Launch w q
  clock : q.now.val = s.now.val+n*5
  target : q.target = row s.target (n*m)
  drop : signed s.body.pose.y-signed q.body.pose.y = (n:Int)*m
  kind : q.body.pose.piece = s.body.pose.piece
  record : q.body.low = s.body.low
  resets : q.body.resets = s.body.resets
  total : q.body.total = s.body.total

private theorem flags (w : World) (s : State) (d : Fin 10) :
    (gravity w s d).dead = s.dead ∧ (gravity w s d).soft = s.soft := by
  have kept (dt : Scalar) (force : Bool) (n : Nat) (x : Scalar) (r : State) :
      (descend w dt force n x r).dead = r.dead ∧ (descend w dt force n x r).soft = r.soft := by
    induction n generalizing r x with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [descend];split
      · exact ⟨rfl,rfl⟩
      dsimp only
      cases fallStep w r.body (if x < 1 then x else 1) with
      | none => dsimp only;split <;> exact ⟨rfl,rfl⟩
      | some b => dsimp only;exact ih _ _
  unfold gravity;split
  · exact ⟨rfl,rfl⟩
  dsimp only;split <;> exact kept _ _ _ _ _

-- Use the actual overrun rule to prove the flight stays live. The
-- caller supplies a spare row from the launch mask, not a replay.
private theorem launch (start : Launch w s) (tie : OrbitFeeder.Tie s.gravity m k)
    (legal : legalCut s d) (len : d.val+1 ≤ k+1)
    (room : (d.val+1)*m < Timed.clearance w 41 s.body.pose)
    (above : signed s.body.low+(d.val+1:Int)*m ≤ signed s.body.pose.y)
    (space : cell s.body+1 < 1000000) :
    let q := gravity w s d
    Arrival w s q (d.val+1) m ∧ OrbitEntry.Flight w s.body q.body (distance w s d) ∧
      cell q.body ≤ cell s.body+1 ∧
      cell q.body = advance s.body.pose.row (cell s.body) (distance w s d) ((d.val+1)*m) := by
  let q := gravity w s d
  obtain ⟨one,high⟩ := tie.travel (w:=w) start.aligned legal start.natural start.full len
  have fits : (distance w s d).units ≤ (Timed.clearance w 41 s.body.pose:Int)*scale := by
    refine Int.le_trans high (Int.mul_le_mul_of_nonneg_right ?_ (by decide))
    have bound := Int.ofNat_lt.mpr room
    rw [Int.ofNat_mul,Int.ofNat_succ] at bound;omega
  have kept := flags w s d
  have unlocked : q.locked = false := by
    cases hit : q.locked
    · rfl
    have over := Overrun.of_locked start.active start.live legal (Nat.lt_of_le_of_lt (Nat.zero_le _) room) hit
    have cap := TurnTravel.room _ start.active.1
    change (int _).units < (distance w s d).units at over
    rw [integral _ (by omega) (by omega)] at over;omega
  have live : q.done = false := by
    have before := start.live
    change q.dead = _ ∧ _ at kept
    simp only [State.done,unlocked,kept.1,Bool.false_or] at before ⊢
    exact (Bool.or_eq_false_iff ..).mp before |>.2
  obtain ⟨_,fly⟩ := (OrbitEntry.live_probe start.active start.live legal one live).resolve_right
    (fun h => Int.not_lt.mpr fits h.1)
  have pos : 0 ≤ s.gravity.units := Int.le_trans (by decide : 0 ≤ (0:Scalar).units) tie.range.1
  have up := tie.upper (w:=w) start.aligned legal start.natural pos (Int.le_refl _) len
  have lo := tie.lower (w:=w) start.aligned legal start.natural start.full len
  have span := cell_range s.body
  have moved : OrbitEntry.rows s.body q.body = (d.val+1:Int)*m ∧ cell q.body ≤ cell s.body+1 := by
    obtain ⟨_,_,z,l,u,rem⟩ := fly
    dsimp only at rem
    dsimp only [q];split at up <;> split at lo <;> omega
  have valid := Reach.restored start.active.1 (Dominance.Window.cell start.active.good).2.1
  have history := (live_wait valid start.sdf start.live legal live start.aligned (fun _ _ => one)).1
  have drop : signed s.body.pose.y-signed q.body.pose.y = (d.val+1:Int)*m := moved.1
  obtain ⟨_,low,turns,resets⟩ := history.counters.resolve_left (fun fresh => by
    have lt : signed q.body.pose.y < signed s.body.low := fresh.1;omega)
  have clock : q.now.val = s.now.val+(d.val+1)*5 := by
    dsimp only [q];rw [gravity_clock _ _ _ start.live legal]
    have := start.aligned;unfold endTick;omega
  have next : Launch w q := by
    refine ⟨start.sdf,(TurnTravel.path w s [.wait d] start.active).1,live,?_,kept.2.trans start.natural,?_⟩
    · have := start.aligned;omega
    · dsimp only [q];rw [turns];exact start.full
  have whereAt : q.target = row s.target ((d.val+1)*m) := by
    obtain ⟨i,_,target,eq⟩ := fall_ray start.active start.live legal live
    change signed s.body.pose.y-signed q.body.pose.y = (i:Int) at eq
    have count : (d.val+1)*m = i := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_mul,Int.ofNat_succ,←drop,eq]
    rwa [count]
  have exact := exact_height start.active start.live legal one fits fly.1 history.kind
  dsimp only
  refine ⟨⟨next,clock,whereAt,drop,history.kind,low,resets,history.total⟩,fly,moved.2,?_⟩
  unfold advance;rw [←exact,Int.ofNat_mul,Int.ofNat_succ,show OrbitEntry.rows s.body
    (gravity w s d).body = _ from moved.1];omega

-- Inside one frame the combined k+1 beats are strictly above the tie.
theorem merged (start : Launch w s) (tie : OrbitFeeder.Tie s.gravity m k)
    (legal : legalCut s d) (width : d.val+1 = k+1)
    (room : (k+1)*m < Timed.clearance w 41 s.body.pose)
    (above : signed s.body.low+(k+1:Int)*m ≤ signed s.body.pose.y)
    (space : cell s.body+1 < 1000000) :
    let q := play w s [.wait d]
    Arrival w s q (k+1) m ∧ cell q.body = cell s.body+1 := by
  obtain ⟨finish,fly,_⟩ := launch start tie legal (by omega) (by rwa [width])
    (by rw [show d.val = k by omega];exact above) space
  rw [width] at finish
  have phase := (tie.outcome start.aligned legal start.natural start.full (.inr width) space fly).2
  rw [if_neg (by omega)] at phase;exact ⟨finish,phase⟩

theorem row_add (z : Target) (i j : Nat) : row (row z i) j = row z (i+j) := by
  induction i generalizing z with
  | zero => rw [Nat.zero_add,row]
  | succ i ih => rw [Nat.succ_add,row,row,ih]

theorem remainder (z : Target) (i j fuel : Nat) (bound : fuel ≤ 41)
    (space : i+j < Timed.clearance w fuel z.pose) :
    j < Timed.clearance w 41 (row z i).pose := by
  have grow (p : Pose) (c e : Nat) (le : c ≤ e) : Timed.clearance w c p ≤ Timed.clearance w e p := by
    induction c generalizing p e with
    | zero => rw [Timed.clearance];omega
    | succ c ih =>
      cases e with
      | zero => omega
      | succ e =>
        rw [Timed.clearance,Timed.clearance];split
        · omega
        · exact Nat.succ_le_succ (ih _ _ (by omega))
  induction i generalizing z fuel with
  | zero =>
    rw [Nat.zero_add] at space
    exact Nat.lt_of_lt_of_le space (grow _ fuel 41 bound)
  | succ i ih =>
    cases fuel with
    | zero => rw [Timed.clearance] at space;omega
    | succ fuel =>
      rw [Timed.clearance] at space;split at space
      · omega
      · rw [row]
        apply ih _ fuel (by omega)
        change i+j < Timed.clearance w fuel (z.pose.move 0 (-1));omega

-- The only row-dependent premise for the split is the hit on the
-- lower row, measured from the beginning of the following frame.
def boundarySpeed (g : Scalar) (k : Nat) :=
  let dt := frac (k*5) 50-frac 0 50
  g*dt+frac 1 2*dt*int 33

theorem across (start : Launch w s) (tie : OrbitFeeder.Tie s.gravity m k)
    (last : s.now.val%50 = 45) (early : s.now.val < 7200*50) (width : d.val+1 = k)
    (room : (k+1)*m < Timed.clearance w 41 s.body.pose)
    (above : signed s.body.low+(k+1:Int)*m ≤ signed s.body.pose.y)
    (space : cell s.body+1 < 1000000)
    (hit : cell s.body+1 ≤ advance (s.body.pose.row+m) (cell s.body) (boundarySpeed s.gravity k) (k*m)) :
    let q := play w s [.wait 0,.wait d]
    Arrival w s q (k+1) m ∧ cell q.body = cell s.body+1 := by
  have first : legalCut s 0 := by
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq,show (0:Fin 10).val = 0 by rfl];omega
  have clear : m+k*m < Timed.clearance w 41 s.body.pose := by rw [Nat.add_mul,Nat.one_mul] at room;omega
  have low : signed s.body.low+m+(k:Int)*m ≤ signed s.body.pose.y := by
    rw [Int.add_mul,Int.one_mul] at above;omega
  have nonneg := Int.mul_nonneg (Int.ofNat_nonneg k) (Int.ofNat_nonneg m)
  have zero : (0:Fin 10).val = 0 := rfl
  obtain ⟨step,fly,_⟩ := launch start tie first (by rw [zero];omega)
    (by rw [zero,Nat.zero_add,Nat.one_mul];omega)
    (by rw [zero,Int.ofNat_zero,Int.zero_add,Int.one_mul];omega) space
  let u := gravity w s 0
  change Arrival w s u 1 m at step
  have young : (0:Fin 10).val+1 < k := by have := tie.width;rw [zero];omega
  have cellEq : cell u.body = cell s.body := by
    have h := (tie.outcome start.aligned first start.natural start.full (.inl young) space fly).2
    rwa [if_pos young,Int.add_zero] at h
  have clock : u.now.val = s.now.val+5 := step.clock
  have sub : u.now.val%50 = 0 := by omega
  have cut : legalCut u d := by
    simp only [legalCut,endTick,Bool.and_eq_true,decide_eq_true_eq];omega
  have same : u.gravity = s.gravity := by
    have initial : s.gravity = rateAt s (here s) := (base s (by unfold here;omega)).symm
    have up : u.gravity = rateAt s (here u) := advance_rate (w:=w) start.live first (Nat.le_refl _) initial
    exact up.trans (base _ (by unfold here;omega))
  have moved : signed s.body.pose.y-signed u.body.pose.y = (m:Int) := by simpa using step.drop
  have rowEq : u.body.pose.row = s.body.pose.row+m := by simp only [Pose.row,step.kind];omega
  have air : k*m < Timed.clearance w 41 u.body.pose := by
    have entry : u.target = row s.target m := by simpa using step.target
    have after := remainder s.target m (k*m) 41 (Nat.le_refl _) clear
    rw [←entry] at after;exact after
  have depth : signed u.body.low+(k:Int)*m ≤ signed u.body.pose.y := by rw [step.record];omega
  have width' : (d.val+1:Int) = k := by omega
  obtain ⟨end',_,upper,exact⟩ := launch step.next (k:=k) (by rwa [same]) cut
    (by omega) (by rwa [width]) (by rwa [width']) (by rwa [cellEq])
  have speed : distance w u d = boundarySpeed s.gravity k := by
    have dt : duration u d = frac (k*5) 50-frac 0 50 := by
      rw [duration];dsimp only
      rw [show endTick u d-u.now.val+u.now.val%50 = k*5 by unfold endTick;omega,sub]
    simp only [distance,fallDistance,step.next.natural,Bool.false_eq_true,if_false,dt,step.next.full,
      same,boundarySpeed]
    rfl
  rw [speed,rowEq,cellEq,width] at exact
  rw [cellEq] at upper
  let q := gravity w u d
  change Arrival w s q (k+1) m ∧ cell q.body = cell s.body+1
  have won : cell q.body = cell s.body+1 := Int.le_antisymm upper (by rw [show cell q.body = _ from exact];exact hit)
  rw [width] at end'
  refine ⟨⟨end'.next,?_,?_,?_,end'.kind.trans step.kind,end'.record.trans step.record,
    end'.resets.trans step.resets,end'.total.trans step.total⟩,won⟩
  · rw [show q.now.val = _ from end'.clock,clock];omega
  · rw [show q.target = _ from end'.target,step.target,row_add,Nat.one_mul,Nat.add_mul,Nat.one_mul,
      Nat.add_comm m]
  · have exit : signed u.body.pose.y-signed q.body.pose.y = (k:Int)*m := end'.drop
    rw [Int.ofNat_add,Int.add_mul,Int.ofNat_one,Int.one_mul];omega

-- The restored 3.500001666666666 G case. Adjacent input cells
-- reverse the three-beat rounding decision on these two launch rows.
set_option maxRecDepth 4096 in
theorem calibration :
    let g : Scalar := ⟨4615063721900915464⟩
    let step := boundarySpeed g 3
    OrbitFeeder.Tie g 2 3 ∧
    advance 10 999958 step 6 = 999958 ∧ advance 27 999958 step 6 = 999959 ∧
    advance 10 999959 step 6 = 999960 ∧ advance 27 999959 step 6 = 999959 := by
  dsimp only
  exact ⟨⟨by decide,by decide,by decide,by unfold OrbitEntry.halfTie;decide⟩,by decide⟩

end FirstLock.OrbitFrame
