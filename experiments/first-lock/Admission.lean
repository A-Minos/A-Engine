import Route

/- Discharge the agenda's continuation hypotheses. The positive remaining
   time equal to one is special: the turn gate is about a real gravity
   segment, not an immediate hard drop followed by an imaginary wait. -/
namespace FirstLock.Suffix
open Agenda

-- Obligations specific to a regular-root graph. Only bare graph edges,
-- the low-water bound and direct target flags are needed here; terminal
-- reach through an arbitrary number of buttons is proved below.
structure Geometry (u : Window) (d : Slice) (inside : State → Bool) : Prop where
  regular : Dominance.Regular u.root.1.body
  count : u.root.1.body.resets = cap 15 d.rawResets
  indexed : ∀ s, inside s → d.indexed s
  bound : ∀ s, inside s → signed s.body.low ≤ d.graph.highest s.target
  arc : ∀ s, inside s → ∀ k, k ≠ .soft → k ≠ .drop →
    let q := press u.world s k
    q ≠ s → q.done = false → q.target ∈ d.net.vertices ∧
      ∃ edge ∈ d.net.incoming q.target, edge.src = s.target ∧ edge.edge.matches u.world s q k
  direct : ∀ s, inside s →
    let q := gravity u.world s 0
    q.locked → u.goals q.target.key → d.graph.goal q.target

structure Setup (u : Window) (d : Slice) (inside : State → Bool) : Prop where
  ctx : Context u d
  live : u.root.1.done = false
  aligned : u.root.1.now.val%5 = 0
  range : here u.root.1 ≤ u.first ∧ u.first ≤ u.last
  floor : ∀ l t, u.Win u.root.1 l t → u.first ≤ t
  regular : d.boundary = false → Geometry u d inside
  route : ∀ g, d.stage = some g → Approach.Profile u d inside g

def limit (u : Window) := u.last-here u.root.1

private instance (m : TurnMask.Table) (s : State) : Decidable (TurnMask.allows m s) := by
  unfold TurnMask.allows;infer_instance

-- last.rs tests terminal[j] != NEVER using the actual zero row.
def Slice.gates (d : Slice) : TurnTravel.Graph :=
  {d.graph with terminal:=fun v => decide (d.build.terminal.cost v ≠ never)}

def lastGate (u : Window) (d : Slice) (s : State) :=
  let tight := TurnQueue.selectLow u.world s d.peak d.gates d.net
  let seed := TurnTravel.seeds tight d.gates u.world u.root.1.gravity d.peak
    (u.root.1.body.turns.val-d.rawResets)
  let result := TurnQueue.solve d.net d.graph.highest (TurnTravel.instantAt u.world s d.peak) seed
  decide (TurnMask.allows result.masks s)

def allows (u : Window) (d : Slice) (r : Rows) (s : State) (left : Nat) :=
  base d r left s && Approach.gate u.world d s left &&
    (!d.indexed s || d.boundary || left != 1 || lastGate u d s)

def installed (u : Window) (d : Slice) (r : Rows) : Window :=
  {u with allows:=allows u d r,holdOnly:=fun left => (r left).holdOnly}

variable {u : Window} {d : Slice} {r : Rows} {clock : Nat → Age} {inside : State → Bool}
  {x y : State} {l : List Action} {t : Nat}

private theorem start_le (reach : u.reached x) : here u.root.1 ≤ here x := by
  obtain ⟨l,rfl⟩ := reach;exact Agenda.lower ..

private theorem first_le (setup : Setup u d inside) (reach : u.reached x) (win : u.Win x l t) :
    u.first ≤ t := by
  obtain ⟨pre,rfl⟩ := reach
  apply setup.floor (pre++l)
  simpa only [Window.Win,play,List.foldl_append] using win

private theorem guards (ok : Local u d r clock inside) (mem : inside x)
    (live : x.done = false) (time : here x ≤ u.last) :
    u.root.1.gravity.units ≤ x.gravity.units ∧ x.gravity.units ≤ d.peak.units ∧
    (elapsed u x = 0 → x.gravity = u.root.1.gravity) ∧
    blocked u.world.board x.body.pose = false ∧ 0 ≤ x.body.locking.units :=
  of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp (ok.test x mem live time)).1).2

private theorem same_time (reach : u.reached x) (atCut : TurnMask.AtCut u.world x y) : u.reached y := by
  obtain ⟨_,pre,rfl⟩ := atCut;exact reach.extend pre

private theorem terminal_hit (setup : Setup u d inside) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (limit u)) (root : r 0 = d.build.terminal)
    (geo : Geometry u d inside) (reach : u.reached x) (on : x.done = false)
    (lo : u.first ≤ here x) (hi : here x ≤ u.last)
    (z : Target) (goal : u.goals z.key) (exit : TurnMask.HardExit u.world z x) :
    d.gates.terminal x.target := by
  obtain ⟨endState,⟨time,path,exec⟩,live,gate,eq⟩ := exit
  have win : u.Win x (path++[.press .drop]) (here x) := by
    unfold Window.Win play
    rw [List.foldl_append,exec,List.foldl_cons,List.foldl_nil]
    change u.Earned (press u.world endState .drop) _
    rw [show press u.world endState .drop = lock u.world endState by simp [press,live,gate]]
    exact ⟨rfl,by rwa [eq],congrArg (fun n : Word => n.val/5) time⟩
  have label := (propagate setup.ctx ok dated reach on win (here x) lo (Nat.le_refl _) hi).1
  have idx := geo.indexed _ (ok.contains reach on hi)
  simp only [base,idx,Nat.sub_self,root,Bool.not_true,Bool.false_or,Bool.and_eq_true] at label
  exact decide_eq_true (Need.not_never label.2)

-- A trace advancing exactly one beat has a first positive segment. A
-- longer wait cannot occur before the first lock. Disabled actions,
-- including out-of-frame waits, may still appear in its prefix.
private theorem split_beat (win : u.Win x l (here x+1)) :
    legalCut x 0 ∧ ∃ pre tail, l = pre ++ Action.wait 0 :: tail ∧
      (play u.world x pre).now = x.now := by
  induction l generalizing x with
  | nil => have eq : here x = here x+1 := win.2.2;omega
  | cons a tail ih =>
    let q := (motion u.world).step x a
    have later : u.Win q tail (here x+1) := win
    by_cases same : q.now = x.now
    · have time : here q = here x := by unfold here;rw [same]
      rw [← time] at later
      obtain ⟨cut,pre,rest,eq,clock⟩ := ih later
      refine ⟨by simpa only [legalCut,endTick,same] using cut,a::pre,rest,by rw [eq];rfl,clock.trans same⟩
    · cases a with
      | press k => exact False.elim (same (press_clock ..))
      | release k =>
        apply False.elim;apply same
        cases k <;> try rfl
        simp only [q,motion,Motion.step];split <;> rfl
      | wait d =>
        change (gravity u.world x d).now ≠ x.now at same
        cases on : x.done
        · cases ok : legalCut x d
          · exact False.elim (same (by simp [gravity,ok]))
          · have next : here (gravity u.world x d) ≤ here x+1 := later.after
            unfold here at next
            rw [gravity_clock u.world _ d on ok,endTick] at next
            have zero : d = 0 := Fin.ext (by change d.val = 0;omega)
            subst d;exact ⟨ok,[],tail,rfl,rfl⟩
        · exact False.elim (same (by simp [gravity,on]))

private theorem realize_wait (pre tail : List Action) :
    realize (pre ++ .wait 0 :: tail) =
      (realize pre ++ [.release .left,.release .right]) ++ .wait 0 :: realize tail := by
  induction pre with
  | nil => rfl
  | cons a pre ih => rw [List.cons_append,realize,ih,realize];simp only [List.append_assoc]

-- Reconstruct the two-layer gate with the same raw controller and seed
-- state as TurnQueue.last_wait. In particular, repeat shifts generated
-- just before the wait belong to the instantaneous layer.
theorem one_beat (setup : Setup u d inside) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (limit u)) (root : r 0 = d.build.terminal)
    (geo : Geometry u d inside) (reach : u.reached x) (live : x.done = false)
    (win : u.Win x l (here x+1)) (hi : here x+1 ≤ u.last) : lastGate u d x := by
  have low := first_le setup reach win
  have member := ok.contains reach live (by omega)
  obtain ⟨start,stop,_⟩ := guards ok member live (by omega)
  obtain ⟨cut,pre,tail,rfl,clock'⟩ := split_beat win
  let z := (play u.world x (pre ++ .wait 0 :: tail)).target
  have goal : u.goals z.key := win.2.1
  have point {s : State} (here' : TurnMask.AtCut u.world x s) (on : s.done = false) : inside s := by
    apply ok.contains (same_time reach here') on
    unfold here;rw [here'.1];exact Nat.le_of_succ_le hi
  have geometry : TurnQueue.Geometry d.net u.world x := by
    intro s k atCut key drop
    dsimp only;intro changed on
    have active : s.done = false := by
      cases e : s.done
      · rfl
      · exact False.elim (changed (by simp [press,e]))
    exact geo.arc s (point atCut active) k key drop changed on
  have bounds : TurnMask.Bounds u.world x d.graph.highest :=
    fun _ atCut on => geo.bound _ (point atCut on)
  have tags : d.gates.accepts u.world x z := by
    intro s atCut on
    have inside' := point atCut on
    have date := atCut.1
    have legal : legalCut s 0 := by simpa only [legalCut,endTick,date] using cut
    have time : here (gravity u.world s 0) = here x+1 := by
      unfold here;rw [gravity_clock _ _ _ on legal,endTick,date]
      simp only [show (0:Fin 10).val = 0 from rfl];omega
    constructor
    · intro locked eq;exact geo.direct s inside' locked (by rwa [eq])
    · intro active exit
      have atEnd : u.reached (gravity u.world s 0) := (same_time reach atCut).extend [.wait 0]
      exact terminal_hit setup ok dated root geo atEnd active (by rwa [time]) (by rwa [time]) z goal exit
  have aligned := Agenda.aligned setup.aligned reach
  have endGrid := Agenda.aligned setup.aligned (reach.extend (pre ++ .wait 0 :: tail))
  obtain ⟨prefixPath,origin⟩ := reach
  let p := after u.world u.root (realize prefixPath)
  have eq : p.1 = x := by dsimp only [p,after];rw [realize_exact];exact origin
  let keys := realize pre ++ [Action.release .left,.release .right]
  have same : (after u.world p keys).1.now = p.1.now := by
    simp only [keys,after,List.foldl_append,List.foldl_cons,List.foldl_nil,raw,Motion.step,
      realize_exact,eq];exact clock'
  have run : Run u.world p z (keys ++ .wait 0 :: realize tail) (endTick p.1 0) := by
    dsimp only [keys];rw [← realize_wait]
    unfold Run Executes;rw [realize_exact,eq]
    let finish := play u.world x (pre ++ .wait 0 :: tail)
    have locked : finish.locked := win.1
    have time : finish.now.val = endTick x 0 := by
      have t : here finish = here x+1 := win.2.2
      change finish.now.val%5 = 0 at endGrid
      simp only [here,endTick,show (0:Fin 10).val = 0 from rfl] at t ⊢;omega
    change score finish.target finish = _
    simp [score,locked,time]
  have free := (guards ok ok.start setup.live (Nat.le_trans setup.range.1 setup.range.2)).2.2.2.1
  have pass := TurnQueue.last_wait u.world u.root p (realize prefixPath) keys (realize tail) d.rawResets
    z d.gates d.net d.peak geo.regular free geo.count rfl (by rwa [eq]) (by rwa [eq]) (by rwa [eq])
    setup.ctx.sdf setup.ctx.positive (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) (by rwa [eq])
    (by rwa [eq]) same run
  rw [eq] at pass
  dsimp only at pass
  exact decide_eq_true pass

-- The numerical row is needed for every budget. The last-turn table
-- is queried only for a strictly positive suffix with exactly one beat
-- left. A zero-time success is handled by terminal closure instead.
theorem admitted (setup : Setup u d inside) (ok : Local u d r clock inside)
    (dated : Dated d.build clock (limit u)) (root : r 0 = d.build.terminal)
    (reach : u.reached x) (live : x.done = false) (win : u.Win x l t)
    (cut : Nat) (atMost : t ≤ cut) (hi : cut ≤ u.last) (kind : cut = here x ∨ here x < t) :
    allows u d r x (cut-here x) := by
  have lo := Nat.le_trans (first_le setup reach win) atMost
  have label := (propagate setup.ctx ok dated reach live win cut lo atMost hi).1
  have lag := Nat.le_trans win.after (Nat.le_trans atMost hi)
  have legal := (guards ok (ok.contains reach live lag) live lag).2.2.2.2
  have route := Approach.accepted setup.route (fun x h on le => ok.contains h on (Nat.le_trans le hi))
    setup.aligned reach live legal win atMost
  refine (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨label,route⟩,?_⟩
  simp only [Bool.or_eq_true]
  by_cases last : cut-here x = 1
  · have exactTime : t = here x+1 := by omega
    have run : u.Win x l (here x+1) := by rwa [← exactTime]
    cases outside : d.boundary
    · exact .inr (one_beat setup ok dated root (setup.regular outside) reach live run (by omega))
    · exact .inl (.inl (.inr rfl))
  · exact .inl (.inr (bne_iff_ne .. |>.mpr last))

-- A cache need not be rechecked after truncation. Labels at indices
-- beyond the query are never observed by the two probes or Hold-only.
theorem sound {ref : Rows} (setup : Setup u d inside) (dated : Dated d.build clock (limit u))
    (ok : Local u d ref clock inside) (root : ref 0 = d.build.terminal)
    (same : ∀ i, i ≤ limit u → r i = ref i) :
    Agenda.Sound (installed u d r) := by
  have labels (s : State) (reach : u.reached s) (n : Nat) (bound : n ≤ u.last) :
      allows u d r s (n-here s) = allows u d ref s (n-here s) := by
    have here' := start_le reach
    simp only [allows,base,same _ (by unfold limit;omega : n-here s ≤ limit u)]
  refine ⟨setup.live,setup.aligned,setup.range,setup.floor,?_,?_,?_,?_⟩
  · intro s reached active hi
    exact (guards ok (ok.contains (x:=s) reached active hi) active hi).2.2.2
  · intro s reached active hi l win _
    have hit := admitted setup ok dated root reached active win (here s) (Nat.le_refl _) hi (.inl rfl)
    rw [← labels _ reached _ hi,Nat.sub_self] at hit
    exact hit
  · intro s reached active l t win _ later cut time hi
    have hit := admitted setup ok dated root reached active win cut time hi (.inr later)
    rw [← labels _ reached _ hi] at hit
    exact hit
  · intro s reached active must a tail t depart win _ time
    have lo := setup.range.2
    have h := (propagate setup.ctx ok dated reached active win u.last lo time (Nat.le_refl _)).2 a tail rfl depart
    have earlier := start_le (u:=u) (x:=s) reached
    rw [flag,← same _ (by unfold limit;omega : u.last-here s ≤ limit u)] at h
    change (!s.held && (r (u.last-here s)).holdOnly) = true at must
    obtain ⟨un,only⟩ := (Bool.and_eq_true ..).mp must
    cases e : s.held <;> simp [only,e] at h un

-- An externally produced row snapshot can also be checked directly:
-- no deterministic builder or equality to a cold reconstruction needed.
theorem checked_sound (xs : List State) (setup : Setup u d (fun s => decide (s ∈ xs)))
    (dated : Dated d.build clock (limit u)) (root : r 0 = d.build.terminal)
    (pass : check u d r clock xs) : Agenda.Sound (installed u d r) :=
  sound setup dated (checked pass) root (fun _ _ => rfl)

theorem through_sound {c : Cache} (setup : Setup u d inside) (shared : Shared d.build c)
    (localSteps : Local u d (d.build.cold (d.build.tight (limit u)) (limit u))
      (d.build.tight (limit u)) inside) :
    Agenda.Sound (installed u d (d.build.through c (limit u)).rows) :=
  sound setup (tight_dated ..) localSteps (cold_built ..).terminal (through_exact shared _).2

-- Both probe times are absolute beats here. The slice can cover a
-- longer horizon than the current check, so hard and peak stay fixed.
def trial (u : Window) (d : Slice) (cut : Nat) (c : Cache) : Bool × Cache :=
  let left := cut-here u.root.1
  let early := cut < u.last
  let temp := if early then d.build.loose c left else c
  if early && !allows u d temp.rows u.root.1 left then (false,temp) else
    let exact := d.build.through temp left
    (allows u d exact.rows u.root.1 left,exact)

def next (u : Window) (d : Slice) : Nat → Nat → Cache → Option Nat × Cache
  | 0,_,c => (none,c)
  | n+1,cut,c =>
    let result := trial u d cut c
    if result.1 then (some cut,result.2) else next u d n (cut+1) result.2

-- Independent cold formula for the predicate supplied to Agenda.seek.
def probe (u : Window) (d : Slice) (cut : Nat) :=
  let k := cut-here u.root.1
  let test := fun clock => allows u d (d.build.cold clock k) u.root.1 k
  (decide (u.last ≤ cut) || test d.build.stable) && test (d.build.tight k)

variable {c : Cache}

theorem trial_eq (u : Window) (shared : Shared d.build c) (cut : Nat) :
    (trial u d cut c).1 = probe u d cut ∧ Shared d.build (trial u d cut c).2 := by
  let k := cut-here u.root.1
  have lookup (p q : Rows) (same : p k = q k) :
      allows u d p u.root.1 k = allows u d q u.root.1 k := by
    simp only [allows,base,same]
  have pass (b : Cache) (ok : Shared d.build b) :=
    lookup _ _ ((through_exact ok k).2 k (Nat.le_refl _))
  by_cases early : cut < u.last
  · obtain ⟨valid,eq⟩ := loose_exact shared k
    have exact := (through_exact valid k).1
    have warm := lookup _ _ (eq k (Nat.le_refl _))
    cases open' : allows u d (d.build.loose c k).rows u.root.1 k with
    | false =>
      simp only [trial,probe,early,if_true,decide_eq_true,Bool.true_and,
        decide_eq_false (Nat.not_le.mpr early),Bool.false_or,← warm,open',Bool.not_false,Bool.false_and]
      exact ⟨trivial,valid⟩
    | true =>
      simp only [trial,probe,early,if_true,decide_eq_true,Bool.true_and,
        decide_eq_false (Nat.not_le.mpr early),Bool.false_or,← warm,open',Bool.not_true,
        Bool.false_eq_true,if_false]
      exact ⟨pass _ valid,exact⟩
  · simp only [trial,probe,early,if_false,decide_eq_false,Bool.false_and,Bool.false_eq_true,
      decide_eq_true (Nat.le_of_not_gt early),Bool.true_or,Bool.true_and]
    exact ⟨pass _ shared,(through_exact shared k).1⟩

theorem next_eq (u : Window) (shared : Shared d.build c) (count start : Nat) :
    (next u d count start c).1 = seek (probe u d) count start ∧
      Shared d.build (next u d count start c).2 := by
  induction count generalizing start c with
  | zero => exact ⟨rfl,shared⟩
  | succ n ih =>
    obtain ⟨same,kept⟩ := trial_eq u shared start
    rw [next,seek];dsimp only
    rw [same];split
    · exact ⟨rfl,kept⟩
    · exact ih kept _

-- Check the rows on the shorter clock on which they are queried. This
-- still includes every earlier physical arrival covered by that budget.
def At (u : Window) (d : Slice) (inside : State → Bool) (cut : Nat) (clock : Nat → Age) :=
  let k := cut-here u.root.1
  Local {u with last:=cut} d (d.build.cold clock k) clock inside

def Probes (u : Window) (d : Slice) (inside : State → Bool) :=
  ∀ cut, u.first ≤ cut → cut ≤ u.last →
    At u d inside cut (d.build.tight (cut-here u.root.1)) ∧
    (cut < u.last → At u d inside cut d.build.stable)

def checkProbes (u : Window) (d : Slice) (xs : List State) :=
  let count := u.last+1-u.first
  (Space.values count).all fun (i : Fin count) =>
    let cut := u.first+i.val
    let k := cut-here u.root.1
    let test := fun clock => check {u with last:=cut} d (d.build.cold clock k) clock xs
    test (d.build.tight k) && (decide (u.last ≤ cut) || test d.build.stable)

theorem checked_probes {xs : List State} (pass : checkProbes u d xs) :
    Probes u d (fun s => decide (s ∈ xs)) := by
  intro cut lo hi
  let i : Fin (u.last+1-u.first) := ⟨cut-u.first,by omega⟩
  have tests := List.all_eq_true.mp pass i (Space.mem_values i)
  dsimp only at tests
  rw [show u.first+i.val = cut by dsimp only [i];omega] at tests
  obtain ⟨tight,loose⟩ := (Bool.and_eq_true ..).mp tests
  exact ⟨checked tight,fun early => checked (((Bool.or_eq_true ..).mp loose).resolve_left
    (fun h => Nat.not_le_of_gt early (of_decide_eq_true h)))⟩

private theorem earlier (setup : Setup u d inside) (lo : u.first ≤ t) (hi : t ≤ u.last) :
    Setup {u with last:=t} d inside := by
  refine ⟨⟨Nat.le_trans hi setup.ctx.horizon,setup.ctx.shape,setup.ctx.sdf,setup.ctx.positive⟩,
    setup.live,setup.aligned,⟨setup.range.1,lo⟩,setup.floor,?_,?_⟩
  · intro reg
    obtain ⟨regular,count,idx,bound,arc,direct⟩ := setup.regular reg
    exact ⟨regular,count,idx,bound,arc,direct⟩
  · intro g eq
    obtain ⟨rows,word,still,slow,finite,speed,active,swap⟩ := setup.route g eq
    exact ⟨rows,word,still,slow,finite,speed,active,swap⟩

theorem probe_accepts (setup : Setup u d inside) (tests : Probes u d inside)
    (win : u.Win u.root.1 l t) (hi : t ≤ u.last) : probe u d t := by
  have lo := setup.floor _ _ win
  let k := t-here u.root.1
  let window := {u with last:=t}
  have pre := earlier setup lo hi
  have required (clock) (age : Dated d.build clock k) (valid : At u d inside t clock) :
      allows u d (d.build.cold clock k) u.root.1 k := by
    have when : t = here u.root.1 ∨ here u.root.1 < t := by have := win.after;omega
    exact admitted (u:=window) pre valid age (cold_built ..).terminal ⟨[],rfl⟩ setup.live win t
      (Nat.le_refl _) (Nat.le_refl _) when
  obtain ⟨primary,temporary⟩ := tests t lo hi
  apply (Bool.and_eq_true ..).mpr
  refine ⟨?_,required _ (tight_dated ..) primary⟩
  apply (Bool.or_eq_true ..).mpr
  by_cases early : t < u.last
  · exact .inr (required _ (loose_dated ..) (temporary early))
  · exact .inl (decide_eq_true (by omega))

private theorem seek_range (p : Nat → Bool) (n start : Nat) (eq : seek p n start = some t) :
    start ≤ t ∧ t < start+n := by
  induction n generalizing start with
  | zero => cases eq
  | succ n ih =>
    rw [seek] at eq;split at eq
    · cases eq;omega
    · have := ih _ eq;omega

-- Exact sweep of a fixed goal set. If a probe is rejected, keep the
-- resulting shared prefix. On a hit, rebuild only the opening-dependent
-- levels for the window deadline, not for the speculative deadline.
def scanWith (u : Window) (d : Slice) (c : Cache) (tie : Tie) (gate : State → Bool) :=
  let query := next u d (u.last+1-u.first) u.first c
  match query.1 with
  | none => none
  | some day =>
    let rows := (d.build.through query.2 (limit u)).rows
    let w := installed u d rows
    sweep {w with first:=day,allows:=fun s k => gate s && w.allows s k} tie

def scan (u : Window) (d : Slice) (c : Cache) (tie : Tie) :=
  scanWith u d c tie (fun _ => true)

theorem scanWith_correct (setup : Setup u d inside) (shared : Shared d.build c)
    (tests : Probes u d inside) (tie : Tie) (gate : State → Bool)
    (pass : ∀ s, u.reached s → s.done = false → ∀ l t, u.Win s l t → t ≤ u.last → gate s) :
    u.Answer (scanWith u d c tie gate) := by
  let n := u.last+1-u.first
  let q := next u d n u.first c
  have bound := setup.range.2
  obtain ⟨eq,valid⟩ := next_eq u shared n u.first
  have lower := Agenda.next_cut u (probe u d) n u.first setup.floor
    (fun l day win _ _ inside => probe_accepts setup tests win (by dsimp only [n] at inside;omega))
  change q.1 = seek (probe u d) n u.first at eq
  change Shared d.build q.2 at valid
  unfold scanWith;dsimp only
  cases hit : q.1 with
  | none =>
    intro l t win
    have floor := lower l t win
    rw [← eq] at floor
    rw [hit] at floor;dsimp only at floor
    dsimp only [n] at floor;omega
  | some day =>
    have selected := eq.symm.trans hit
    obtain ⟨lo,hi⟩ := seek_range _ _ _ selected
    have room : day ≤ u.last := by dsimp only [n] at hi;omega
    let w := installed u d (d.build.through q.2 (limit u)).rows
    have base : Agenda.Sound w := through_sound setup valid (tests _ bound (Nat.le_refl _)).1
    let chosen := {w with first:=day,allows:=fun s k => gate s && w.allows s k}
    have sound : Agenda.Sound chosen := by
      refine ⟨base.live,base.aligned,⟨Nat.le_trans base.range.1 lo,room⟩,?_,base.legal,
        ?_,?_,base.hold⟩
      · intro l t win
        have floor := lower l t win
        rw [selected] at floor;exact floor
      · intro s reach on hi l win need
        exact (Bool.and_eq_true ..).mpr ⟨pass s reach on l _ win hi,base.now s reach on hi l win need⟩
      · intro s reach on l t win need low cut le high
        exact (Bool.and_eq_true ..).mpr ⟨pass s reach on l t win (Nat.le_trans le high),
          base.later s reach on l t win need low cut le high⟩
    change u.Answer (sweep chosen tie)
    have result := Agenda.correct sound tie
    cases out : sweep chosen tie with
    | none =>
      rw [out] at result
      exact result
    | some s =>
      rw [out,Window.Answer] at result
      obtain ⟨⟨reached,paid,atLeast,inWindow⟩,best⟩ := result
      exact ⟨⟨reached,paid,Nat.le_trans lo atLeast,inWindow⟩,best⟩

theorem scan_correct (setup : Setup u d inside) (shared : Shared d.build c)
    (tests : Probes u d inside) (tie : Tie) : u.Answer (scan u d c tie) :=
  scanWith_correct setup shared tests tie _ (fun _ _ _ _ _ _ _ => rfl)

end FirstLock.Suffix
