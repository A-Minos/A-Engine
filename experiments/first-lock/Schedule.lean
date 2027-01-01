import Cuts
import Buttons
import Gates

/- One sheet per cut. The proposed index and grouping policy are untrusted:
   a lookup checks the stored target and the entire enclosing band. The
   proof needs no correspondence between hashes or traversal orders. -/
namespace FirstLock.Timed
open Scalar Spatial

abbrev Dates := Signature → Nat

-- Once the cheap outcomes have all been reported, a state behind a
-- forced-lock gate can be discharged for the whole remaining clock.
structure Settled where
  since : Nat
  price : Pressure.Labels
  keys : List Signature

def retired (w : World) (rule : Option Settled) (s : State) (m : Mark) : Bool :=
  match rule with
  | none => false
  | some r =>
    let cost := r.price m.q.pose
    m.q.held && decide (r.since ≤ s.now.val ∧ cost.turns ≤ 50 ∧ cost.turns ≤ m.band.least-m.band.excess ∧
      signed m.band.low ≤ cost.low ∧ Pressure.Fast s ∧ Pressure.Tagged w r.keys m.q.pose m.q.spin)

def audit (w : World) (xs : Rows Target) (dates : Dates) : Option Settled → Bool
  | none => true
  | some r => decide (Pressure.Boost w) && Pressure.Priced w xs r.price r.keys &&
      r.keys.all (fun k => decide (dates k ≤ r.since))

structure Sheet where
  base : State
  data : Array Mark
  locate : Mark → Nat

structure Schedule where
  sheets : Array Sheet
  locate : Nat → Nat
  limit : Nat
  dates : Dates
  rule : Option Settled
  grouped : Bool

def Sheet.has (f : Sheet) (m : Mark) :=
  let i := f.locate m
  if h : i < f.data.size then
    let r := f.data[i]
    decide (r.q = m.q) && r.band.includes m.band
  else false

def Schedule.visit (a : Schedule) (s : State) (test : Sheet → Bool) :=
  let i := a.locate s.now.val
  if h : i < a.sheets.size then
    let f := a.sheets[i]
    decide (Aligned f.base s) && test f
  else false

structure Routes where
  turns : List Move
  air : List Move
  instant : List Move
  date : Nat
  room : Nat

def routes (w : World) (dates : Dates) (q : Target) : Routes :=
  let moves := fun instant =>
    [sideMove w q instant (-1),sideMove w q instant 1,swapMove q (spawnMove w instant)]
  ⟨[turnMove w q 1,turnMove w q 2,turnMove w q 3],moves false,moves true,
    dates (bottom w q).key,clearance w 41 q.pose⟩

-- A straight fall keeps each cell's column and vertical offset fixed.
private def columns (b : Board) (p : Pose) :=
  let cells := {p with y := coord 0}.cells
  cells.map fun (x,h) => (h,b.getD x.toNat 0,x < 0 || x ≥ 10)

private def blockedAt (cols : List (Int × Nat × Bool)) (p : Pose) :=
  cols.any fun (h,b,wall) =>
    let y := signed p.y + h
    y ≥ 39 || (wall || y < 0 || (y < 40 && b.testBit y.toNat))

private theorem blockedAt_eq (b : Board) (p : Pose) :
    blockedAt (columns b p) p = blocked b p := by
  apply Bool.eq_iff_iff.mpr
  simp [blockedAt,columns,blocked,Pose.cells,occupied,List.any_eq_true,List.mem_map,
    show signed (coord 0) = 0 by decide]
  constructor <;> rintro ⟨_,⟨a,ha,rfl⟩,hit⟩ <;> exact ⟨_,⟨a,ha,rfl⟩,by simpa using hit⟩

-- A single collision walk yields both the hard-drop pose and the number
-- of unobstructed whole rows used by gravity.
private def dropRange (cols : List (Int × Nat × Bool)) : Nat → Pose → Pose × Nat
  | 0,p => (p,0)
  | n+1,p =>
    let below := p.move 0 (-1)
    if blockedAt cols below then (p,0) else
    let (dest,room) := dropRange cols n below
    (dest,room+1)

private theorem dropRange_eq (w : World) (n : Nat) (p : Pose) :
    dropRange (columns w.board p) n p = (ray w.board n p,clearance w n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have same : columns w.board (p.move 0 (-1)) = columns w.board p := by
      simp [columns,Pose.move,Pose.make,restore_coord]
    rw [dropRange,ray,clearance,grounded,← same]
    dsimp only
    rw [blockedAt_eq,ih]
    split <;> rfl

-- Only cuts with instant gravity need to trace the post-tap fall.
-- Keep the thunk across calls: inlining would discard its memoization.
@[noinline] private def instantTap (move : Thunk Move) (a : Band) : Mark :=
  move.get.apply a

def compile (w : World) (xs : Rows Target) (dates : Dates) :=
  let air := spawnMove w false
  let instant := spawnMove w true
  Array.ofFn fun i : Fin xs.states.size =>
    let q := xs.states[i]
    let tap := fun dx => Move.mk (instantTap (Thunk.mk fun _ => sideMove w q true dx))
    let (dest,room) := dropRange (columns w.board q.pose) 41 q.pose
    Routes.mk [turnMove w q 1,turnMove w q 2,turnMove w q 3]
      [sideMove w q false (-1),sideMove w q false 1,swapMove q air]
      [tap (-1),tap 1,swapMove q instant] (dates {q with pose := dest}.key) room

-- The spatial index is only a hint. A missed lookup falls back to the
-- same computation; the cached value is used only for the matching key.
def lookup (w : World) (xs : Rows Target) (dates : Dates) (table : Array Routes) (q : Target) :=
  let i := xs.index q
  if h : i < xs.states.size ∧ i < table.size then
    if xs.states[i]'h.1 = q then table[i]'h.2 else routes w dates q
  else routes w dates q

theorem compile_eq (w : World) (xs : Rows Target) (dates : Dates) :
    lookup w xs dates (compile w xs dates) = routes w dates := by
  funext q
  unfold lookup compile
  dsimp only
  split
  · split
    · rename_i eq
      rw [Array.getElem_ofFn,dropRange_eq]
      exact congrArg (routes w dates) eq
    · rfl
  · rfl

-- Reuse the builder's table during verification. Its equality proof ties
-- the lookup to this world and to the dates being checked.
abbrev Plan (w : World) (dates : Dates) :=
  {get : Target → Routes // get = routes w dates}

def prepare (w : World) (xs : Rows Target) (dates : Dates) : Plan w dates :=
  ⟨lookup w xs dates (compile w xs dates),compile_eq w xs dates⟩

def Routes.moves (r : Routes) (instant : Bool) := if instant then r.instant else r.air

def children (r : Routes) (normal soft : Bool) (m : Mark) :=
  m :: (r.turns ++ r.moves normal ++ if soft = normal then [] else r.moves soft).map (·.apply m.band)

def Sheet.buttons (f : Sheet) (w : World) (xs : Rows Target) (a : Schedule) (plan : Target → Routes) :=
  let normal := w.instant {f.base with soft:=false}
  let soft := w.instant {f.base with soft:=true}
  f.data.data.all fun m => xs.has m.q && (retired w a.rule f.base m ||
    (let r := plan m.q
     decide (f.base.safe.val = 0 → r.date ≤ f.base.now.val) &&
      (children r normal soft m).all f.has))

def Sheet.receive (f : Sheet) (dates : Dates) (e : Exits) :=
  (match e.lock with
  | none => true
  | some q => decide (dates q.key ≤ f.base.now.val)) && e.live.all f.has

def Schedule.link (a : Schedule) (w : World) (f : Sheet) (plan : Target → Routes) (d : Fin 10) :=
  !legalCut f.base d || decide (a.limit ≤ endTick f.base d) ||
    a.visit (advance f.base d) fun g =>
      let velocity := speeds w f.base d a.grouped
      velocity.check && f.data.data.all fun m => retired w a.rule f.base m ||
        eachExit (plan m.q).room velocity m (g.receive a.dates)

-- Split before submitting work: no pool worker waits for another worker.
-- At depth three each of the two large checks has at most eight leaves.
private def checks {α : Type} (test : α → Bool) : Nat → List α → List (Task Bool)
  | 0, xs => [Task.spawn fun _ => xs.all test]
  | n+1, xs =>
    let k := xs.length / 2
    if k == 0 then [Task.spawn fun _ => xs.all test]
    else checks test n (xs.take k) ++ checks test n (xs.drop k)

private theorem all_append {α : Type} (f : α → Bool) (xs ys : List α) :
    (xs ++ ys).all f = (xs.all f && ys.all f) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append,List.all_cons,ih,Bool.and_assoc]

theorem checks_eq {α : Type} (test : α → Bool) (n : Nat) (xs : List α) :
    (checks test n xs).all Task.get = xs.all test := by
  induction n generalizing xs with
  | zero => simp [checks,Task.spawn]
  | succ n ih =>
    rw [checks]
    dsimp only
    split
    · simp [Task.spawn]
    · rw [all_append,ih,ih,← all_append,List.take_append_drop]

def Schedule.complete (a : Schedule) (w : World) (xs : Rows Target) (moves : Plan w a.dates) :=
  let plan := moves.val
  audit w xs a.dates a.rule &&
    (checks (fun f : Sheet => f.buttons w xs a plan && (Space.values 10).all (a.link w f plan))
      3 a.sheets.data).all Task.get

def initial (s : State) : Mark :=
  let b := s.body
  let i := (b.y.units*1000000 + (scale:Int)/2)/(scale:Int) - (b.pose.row-1)*1000000
  let fromResets := if b.resets.val < 15 then b.turns.val-b.resets.val else 0
  let fromTotal := if b.total.val < 31 then b.turns.val-b.total.val else 0
  ⟨s.target,⟨b.low,i,i,b.turns.val,b.turns.val,b.resets.val,max fromResets fromTotal,
    b.total.val,b.total.val == min 31 b.turns.val,!decide (Micro.Near b.y ((b.pose.row-1)*1000000+i))⟩⟩

instance (v : Band) (b : Body) : Decidable (v.Counts b) := by unfold Band.Counts;infer_instance

def Schedule.start (a : Schedule) (s : State) :=
  decide (a.limit ≤ s.now.val) || if s.locked then decide (a.dates s.target.key ≤ s.now.val)
  else s.dead || let m := initial s
                 decide (m.band.Counts s.body ∧ Micro.Phase s.body m.band.lo m.band.wide) && a.visit s (·.has m)

def Schedule.protects (a : Schedule) (s : State) :=
  a.limit ≤ s.now.val ∨ if s.locked then a.dates s.target.key ≤ s.now.val else s.dead = true ∨
    ∃ f ∈ a.sheets.data, Aligned f.base s ∧ ∃ m ∈ f.data.data, Mark.Fits m s.body s.held

variable {w : World} {xs : Rows Target} {ys : List Signature} {a : Schedule}
  {moves : Plan w a.dates}
  {s : State} {m : Mark} {f : Sheet}

private theorem sheet (test : Sheet → Bool) (pass : a.visit s test) :
    ∃ f ∈ a.sheets.data, Aligned f.base s ∧ test f := by
  unfold Schedule.visit at pass;dsimp only at pass
  split at pass
  · rename_i hi
    obtain ⟨aligned,ok⟩ := (Bool.and_eq_true ..).mp pass
    exact ⟨_,by rw [Array.getElem_eq_data_get];exact List.get_mem ..,of_decide_eq_true aligned,ok⟩
  · cases pass

private theorem within (h : m.Fits s.body s.held) (pass : f.has m) :
    ∃ x ∈ f.data.data, Mark.Fits x s.body s.held := by
  unfold Sheet.has at pass;dsimp only at pass
  split at pass
  · rename_i hi
    obtain ⟨eq,le⟩ := (Bool.and_eq_true ..).mp pass
    refine ⟨_,?_,(of_decide_eq_true eq).trans h.1,Band.widen h.2 le⟩
    rw [Array.getElem_eq_data_get];exact List.get_mem ..
  · cases pass

theorem started (ok : a.start s) : a.protects s := by
  rw [Schedule.start,Bool.or_eq_true,decide_eq_true_eq] at ok
  apply ok.imp_right
  split <;> intro h
  · exact of_decide_eq_true h
  · rw [Bool.or_eq_true] at h
    apply h.imp_right
    intro init
    obtain ⟨value,pass⟩ := (Bool.and_eq_true ..).mp init
    obtain ⟨count,phase⟩ := of_decide_eq_true value
    obtain ⟨g,hg,aligned,entry⟩ := sheet _ pass
    exact ⟨g,hg,aligned,within (m:=initial s) ⟨rfl,count,_,Int.le_refl _,Int.le_refl _,phase⟩ entry⟩

private theorem offered (clock : Aligned f.base s) (w : World) (dates : Dates) (m : Mark) (k : Key) :
    push w m (w.instant s) k ∈ children (routes w dates m.q) (w.instant {f.base with soft:=false})
      (w.instant {f.base with soft:=true}) m := by
  have eq : w.instant s = w.instant {f.base with soft:=s.soft} := by
    simp only [World.instant,clock.2.1]
  rw [eq]
  cases s.soft <;> cases w.instant {f.base with soft:=false} <;>
    cases w.instant {f.base with soft:=true} <;> cases k <;>
    simp [push,children,Routes.moves,routes,along,replace,angular]

private theorem button (closed : Closed w xs ys) (on : s.done = false)
    (member : f ∈ a.sheets.data) (clock : Aligned f.base s) (hm : m ∈ f.data.data)
    (h : m.Fits s.body s.held) (pass : f.buttons w xs a (routes w a.dates))
    (pending : ¬retired w a.rule f.base m) (k : Key) :
    a.protects (press w s k) := by
  obtain ⟨mem,alternatives⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp pass m hm)
  have paid := ((Bool.or_eq_true ..).mp alternatives).resolve_left pending
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at paid
  obtain ⟨g,after⟩ := pressing closed h mem on k
  obtain ⟨safe,gate⟩ := press_safety w s on k
  right
  rcases after with ⟨dead,un⟩|active
  · rw [if_neg (by simp [un])];exact Or.inl dead
  · split at active <;> rename_i locked
    · rw [if_pos locked,active,press_clock,clock.1]
      exact paid.1 (by have := gate locked; have := clock.2.2; omega)
    · rw [if_neg locked]
      exact Or.inr ⟨f,member,
        ⟨(press_clock w s k).trans clock.1,g.trans clock.2.1,by rw [safe];exact clock.2.2⟩,
        within (s:=press w s k) active (paid.2 _ (offered clock w a.dates m k))⟩

private theorem received (member : f ∈ a.sheets.data) (clock : Aligned f.base s)
    (e : Exits) (ok : f.receive a.dates e) (h : e.has s) : a.protects s := by
  obtain ⟨lock,live⟩ := (Bool.and_eq_true ..).mp ok
  right
  unfold Exits.has at h
  split at h <;> rename_i hl
  · rw [if_pos hl,clock.1]
    rw [h] at lock;exact of_decide_eq_true lock
  · rw [if_neg hl];right
    obtain ⟨v,hv,fit⟩ := h
    exact ⟨f,member,clock,within fit (List.all_eq_true.mp live _ hv)⟩

private theorem waiting (closed : Closed w xs ys) (clear : Clear w xs) (on : s.done = false)
    (before : a.protects s) (clock : Aligned f.base s) (hm : m ∈ f.data.data)
    (h : m.Fits s.body s.held) (mem : xs.has m.q) (pending : ¬retired w a.rule f.base m)
    (d : Fin 10) (pass : a.link w f (routes w a.dates) d) :
    a.protects (gravity w s d) := by
  cases legal : legalCut s d with
  | false => simpa [gravity,legal] using before
  | true =>
    obtain ⟨cut,tick,_⟩ := clock.cut d
    simp only [Schedule.link,← cut,legal,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      decide_eq_true_eq] at pass
    rcases pass with late | here
    · left;rw [gravity_clock w s d on legal,tick];exact late
    · obtain ⟨g,hg,time,check⟩ := sheet _ here
      have now := clock.advanced w d on legal
      have aligned : Aligned g.base (gravity w s d) :=
        ⟨now.1.trans time.1,now.2.1.trans time.2.1,Nat.le_trans time.2.2 now.2.2⟩
      obtain ⟨speedsOk,entries⟩ := (Bool.and_eq_true ..).mp check
      have active := ((Bool.or_eq_true ..).mp (List.all_eq_true.mp entries _ hm)).resolve_left pending
      obtain ⟨e,he,output⟩ := delivered closed clear h mem clock d on legal (g.receive a.dates)
        a.grouped speedsOk active
      exact received hg aligned e he output

private theorem retire (closed : Closed w xs ys) (pass : audit w xs a.dates a.rule)
    (clock : Aligned f.base s) (h : m.Fits s.body s.held) (mem : xs.has m.q)
    (un : s.locked = false) (done : retired w a.rule f.base m)
    (l : List Action) (terminal : (l.foldl (motion w).step s).locked = true) :
    a.protects (l.foldl (motion w).step s) := by
  cases r : a.rule with
  | none => simp [retired,r] at done
  | some rule =>
    simp only [retired,r,Bool.and_eq_true,decide_eq_true_eq,h.1] at done
    obtain ⟨held,now,finite,price,low,fast,tag⟩ := done
    simp only [audit,r,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
    have body : Pressure.Good rule.price s.body := by
      obtain ⟨y,least,_,_,resets,_,_⟩ := h.2.1
      unfold Pressure.Good Pressure.Price.fits
      rw [y]
      exact ⟨finite,low,by omega,by omega⟩
    have active : Pressure.Fast s := by
      unfold Pressure.Fast;rw [clock.1,clock.2.1];exact fast
    have state : Covered xs ys s := by
      rw [Covered,if_neg (by simp [un])]
      obtain ⟨_,_,_,p⟩ := h.2.2
      exact .inr ⟨p.inside,by rw [← h.1];exact mem⟩
    have start : Pressure.Account w rule.price rule.keys s := by
      rw [Pressure.Account,if_neg (by simp [un])]
      exact ⟨held,body,tag⟩
    have endState := Pressure.accounting closed pass.1.2 pass.1.1 s active state start l
    rw [Pressure.Account,if_pos terminal] at endState
    right;rw [if_pos terminal]
    rw [← clock.1] at now
    exact Nat.le_trans (pass.2 _ endState) (Nat.le_trans now (clock_lower w s l))

private theorem stable (closed : Closed w xs ys) (clear : Clear w xs)
    (pass : a.complete w xs moves) (h : a.protects s) (l : List Action)
    (terminal : (l.foldl (motion w).step s).locked = true) :
    a.protects (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact h
  | cons act l ih =>
    suffices step : a.protects ((motion w).step s act) ∨ a.protects ((act::l).foldl (motion w).step s) by
      exact step.elim (fun one => ih one terminal) id
    by_cases late : a.limit ≤ s.now.val
    · exact .inl (.inl (Nat.le_trans late (step_clock w s act)))
    cases lock : s.locked with
    | true => left;rwa [first_lock_absorbs w s lock]
    | false =>
      cases dead : s.dead with
      | true => left;rwa [dead_absorbs w s dead]
      | false =>
        have on : s.done = false := by simp [State.done,lock,dead]
        have cur := h.resolve_left late
        rw [if_neg (by simp [lock])] at cur
        obtain ⟨f,hf,clock,m,hm,fit⟩ := cur.resolve_left (by simp [dead])
        simp only [Schedule.complete,moves.property,checks_eq] at pass
        obtain ⟨gates,frames⟩ := (Bool.and_eq_true ..).mp pass
        obtain ⟨buttons,links⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp frames f hf)
        have mem := ((Bool.and_eq_true ..).mp (List.all_eq_true.mp buttons _ hm)).1
        by_cases done : retired w a.rule f.base m
        · right;exact retire closed gates clock fit mem lock done _ terminal
        left
        cases act with
        | press k => exact button closed on hf clock hm fit buttons done k
        | wait d =>
          exact waiting closed clear on h clock hm fit mem done d (List.all_eq_true.mp links d (Space.mem_values d))
        | release k =>
          cases k <;> simp only [motion,Motion.step,on,Bool.false_eq_true,if_false] <;> exact h

def support (w : World) (xs : Rows Target) :=
  xs.states.data.all fun q => decide (-3 ≤ signed q.pose.y) && !blocked w.board q.pose &&
    Spatial.keys.all (fun k => xs.has (edge w q k))

private theorem supporting (ok : support w xs) :
    Closed w xs (xs.states.data.map fun q => (bottom w q).key) ∧ Clear w xs := by
  simp only [support,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at ok
  constructor
  · intro q h
    have v := ok _ (xs.member _ h)
    exact ⟨v.1.1,fun k => v.2 k (by cases k <;> decide),List.mem_map.mpr ⟨q,xs.member _ h,rfl⟩⟩
  · intro q h
    simpa using (ok _ (xs.member _ h)).1.2

-- A non-normalized initial height can have different projection rules.
-- Enter a sheet only once the actual prefix has reached a certified band.
def Schedule.enter (a : Schedule) (pre : Rows State) (s : State) :=
  a.start s || (!s.done && pre.has s)

def check (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (pre : Rows State) (a : Schedule) (moves : Plan w a.dates) :=
  let links := checks (fun s => a.start s ||
    actions.all fun act => a.enter pre ((motion w).step s act).square) 3 pre.states.data
  cs.all (fun c => decide (c.time ≤ a.limit ∧ c.time ≤ a.dates c.z.key)) &&
  support w xs && a.complete w xs moves &&
  (openings p.1).all (fun i => a.enter pre (after w p i).1.square) &&
  links.all Task.get

def Schedule.paid (a : Schedule) (s : State) :=
  s.locked = true → a.limit ≤ s.now.val ∨ a.dates s.target.key ≤ s.now.val

private theorem follows (closed : Closed w xs ys) (clear : Clear w xs) (pass : a.complete w xs moves)
    (pre : Rows State) (links : ∀ r ∈ pre.states.data, a.start r = true ∨
      ∀ k ∈ actions, a.enter pre ((motion w).step r k).square)
    (init : a.enter pre s.square) (l : List Action) :
    a.paid (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil =>
    intro lock
    change s.locked = true at lock
    simp only [Schedule.enter,Schedule.start,State.done,show s.square.locked=true from lock,
      Bool.true_or,Bool.not_true,Bool.false_and,Bool.or_false,if_true,square_key,
      Bool.or_eq_true,decide_eq_true_eq] at init
    exact init
  | cons act l ih =>
    by_cases early : a.start s.square = true
    · intro locked
      have eq := square_run w s (act::l)
      have hs : ((act::l).foldl (motion w).step s.square).locked = true :=
        (congrArg State.locked eq).trans locked
      have h := stable closed clear pass (started early) (act::l) hs
      have ht := congrArg State.now eq
      change ((act::l).foldl (motion w).step s.square).now =
          ((act::l).foldl (motion w).step s).now at ht
      rcases h with late|paid
      · rw [ht] at late;exact .inl late
      · rw [if_pos hs,← square_key,eq,square_key,ht] at paid;exact .inr paid
    · apply ih
      rw [← square_step]
      rcases action_cases (motion w) s.square act with key|idle
      · have mem := ((Bool.and_eq_true ..).mp (((Bool.or_eq_true ..).mp init).resolve_left early)).2
        exact ((links s.square (pre.member _ mem)).resolve_left early) act key
      · rwa [idle,square_twice]

private theorem lock_bound {p : Game} {cs : List Claim} {pre : Rows State}
    (ok : check w p xs cs pre a moves) {z : Target} {k : List Action} {u : Nat}
    (actual : Allowed w p z k u) : a.limit ≤ u ∨ a.dates z.key ≤ u := by
  simp only [check,checks_eq,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,ground⟩,pass⟩,roots⟩,links⟩ := ok
  obtain ⟨closed,clear⟩ := supporting ground
  obtain ⟨i,hi,l,_,run⟩ := actual
  let root := after w p i
  have finish := follows closed clear pass pre links (s:=root.1) (roots i hi)
    (normalize (motion w) (repeatController w) root l)
  rw [normalize_exact] at finish
  let s := (after w root l).1
  change score z s = some u at run
  change a.paid s at finish
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at run
  split at run
  · rename_i endState
    have ht : s.now.val = u := Option.some.inj run
    have bound := finish endState.1
    rwa [endState.2,ht] at bound
  · cases run

theorem exact_schedule (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (pre : Rows State) (a : Schedule) (done : Exhaustive w p cs)
    {moves : Plan w a.dates} (ok : check w p xs cs pre a moves) (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  apply exact_times w p cs done _ z t
  intro c hc
  obtain ⟨u,k,sol,le⟩ := checked_upper_bound w p c (done.tapes c hc)
  have bound := lock_bound ok (search_sound w p c.z u k sol)
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have price := ok.1.1.1.1 c hc
  exact ⟨k,by rwa [show c.time=u by omega]⟩

-- A window can omit reachable signatures. Assign each omitted key a
-- date strictly beyond its endpoint, so reaching it in the window fails.
def due (deadline : Nat) : List Claim → Dates
  | [],_ => deadline+1
  | c::cs,k => if c.z.key = k then c.time else due deadline cs k

private theorem reported {deadline t : Nat} {cs : List Claim} {k : Signature}
    (before : t ≤ deadline) (paid : due deadline cs k ≤ t) :
    ∃ c ∈ cs, c.z.key = k ∧ c.time ≤ t := by
  induction cs with
  | nil => simp only [due] at paid;omega
  | cons c cs ih =>
    rw [due] at paid
    split at paid
    · rename_i eq;exact ⟨c,List.mem_cons_self ..,eq,paid⟩
    · obtain ⟨b,hb,eq,le⟩ := ih paid
      exact ⟨b,List.mem_cons.mpr (.inr hb),eq,le⟩

def checkWindow (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (pre : Rows State) (a : Schedule) (deadline : Nat) :=
  checkClaims w p cs deadline &&
    check w p xs cs pre {a with limit := deadline+1, dates := due deadline cs}
      (prepare w xs (due deadline cs))

theorem exact_window (w : World) (p : Game) (xs : Rows Target) (cs : List Claim)
    (pre : Rows State) (a : Schedule) (deadline : Nat)
    (ok : checkWindow w p xs cs pre a deadline) : Verified w p cs deadline := by
  obtain ⟨claims,pass⟩ := (Bool.and_eq_true ..).mp ok
  apply Verified.of_coverage claims
  intro z l t run before
  have bound : deadline+1 ≤ t ∨ due deadline cs z.key ≤ t := lock_bound pass run
  exact reported before (bound.resolve_left (by omega))

end FirstLock.Timed
