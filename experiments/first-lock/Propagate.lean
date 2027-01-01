import Schedule

open Lean FirstLock

namespace FirstLock.Timed

-- The schedule builder proposes bands. It is not used by the proof of
-- exact_schedule; that proof checks every merge, clock and incoming edge.
deriving instance Hashable for Kind, Spin, Pose, Scalar, Body, State, Target

inductive Partition where
  | merged
  | charged
  | counted
  | phased
  deriving Repr

-- Keep a bucket in one immediate integer instead of hashing a nested
-- product at every exit. Sheet.has still compares the entire target and band.
def bucket (mode : Partition) (m : Mark) : Nat :=
  let p := m.q.pose
  let kind := match p.piece with
    | .i => 0 | .o => 1 | .t => 2 | .l => 3 | .j => 4 | .s => 5 | .z => 6
  let spin := match m.q.spin with | .plain => 0 | .mini => 1 | .full => 2
  let separate := match mode with
    | .merged => 0
    | .charged => if m.band.fresh then min 31 m.band.least else 32
    | .counted => m.band.least
    | .phased => m.band.hi.toNat / 50000
  let shape := ((kind*3+spin)*2+m.q.held.toNat)*4+p.rot.val
  (((shape*256+p.x.val)*256+p.y.val)*256+m.band.low.val)*64+separate

def merge (a b : Band) : Band :=
  ⟨a.low,min a.lo b.lo,max a.hi b.hi,min a.least b.least,max a.most b.most,
    min a.resets b.resets,max a.excess b.excess,min a.total b.total,a.fresh && b.fresh,a.wide || b.wide⟩

structure Pool where
  ids : HashMap Nat Nat := {}
  data : Array Mark := #[]
  todo : List Nat := []
  queued : Array Bool := #[]
  deriving Inhabited

def Pool.add (mode : Partition) (p : Pool) (m : Mark) : Pool :=
  let key := bucket mode m
  match p.ids.find? key with
  | none => ⟨p.ids.insert key p.data.size,p.data.push m,p.data.size::p.todo,p.queued.push true⟩
  | some i =>
    if h : i < p.data.size then
      let old := p.data[i]
      if old.band.includes m.band then p else
      let item := {m with band:=merge old.band m.band}
      let p := {p with data:=p.data.set ⟨i,h⟩ item}
      if p.queued[i]! then p else {p with todo:=i::p.todo,queued:=p.queued.set! i true}
    else p

-- Search for a sufficient charge without sweeping the whole board for
-- each unit increase. The 50-turn gate is a distinct case; 51 retires
-- nothing. Pressure.Priced rechecks the final table independently.
def barrier (w : World) (xs : Rows Target) (start : State) (dates : Dates) (since : Nat) : Settled := Id.run do
  let keys := ((xs.states.data.map (fun q => (Spatial.bottom w q).key)).eraseDups).filter
    fun z => dates z ≤ since
  let low := signed start.body.low
  let mut levels : HashMap Pose Nat := {}
  for _ in [:51*xs.states.size] do
    let mut changed := false
    for q in xs.states do
      let v := levels.findD q.pose 0
      if v ≤ 50 && !Pressure.paid w (fun p => ⟨low, levels.findD p 0⟩) keys q then
        let accepts := fun t => Pressure.paid w (fun p =>
          ⟨low,if p == q.pose then t else levels.findD p 0⟩) keys q
        let mut lo := v+1
        let mut hi := 50
        for _ in [:6] do
          if lo ≥ hi then break
          let mid := (lo+hi)/2
          if accepts mid then hi := mid else lo := mid+1
        levels := levels.insert q.pose (if lo ≥ 50 && !accepts 50 then 51 else lo)
        changed := true
    if !changed then break
  return ⟨since,fun p => ⟨low,levels.findD p 0⟩,keys⟩

-- Revisit a bucket only after processing its latest band. Many different
-- sends and zero-time moves can widen it before its turn in the queue.
def close (mode : Partition) (expand : Mark → List Mark) : Nat → List Nat → Pool → Pool
  | 0,_,p => p
  | n+1,[],p => if p.todo.isEmpty then p else
      close mode expand n p.todo.reverse {p with todo:=[]}
  | n+1,i::rest,p =>
    if h : i < p.data.size then
      let next := expand p.data[i]
      let p := {p with queued:=p.queued.set! i false}
      close mode expand n rest (next.foldl (Pool.add mode) p)
    else p

def send (mode : Partition) (plan : Target → Routes) (f : Speeds) (p : Pool) (m : Mark) : Pool :=
  let room := (plan m.q).room
  if room == 0 then Pool.add mode p m else
  (charges f m.band).foldl (fun z r =>
    let z := (landing room m r false).live.foldl (Pool.add mode) z
    (landing room m r true).live.foldl (Pool.add mode) z) p

-- Keep the exact prefix when even the wider initial band cannot
-- certify the restored height on the microcell grid.
def seed? (s : State) : Option Mark :=
  let m := initial s
  if Micro.Phase s.body m.band.lo m.band.wide then some m else none

def build (mode : Partition) (w : World) (start : State) (seeds : List State) (xs : Rows Target)
    (cs : List Claim) (limit unlisted : Nat) : Option Schedule := Id.run do
  let due := cs.foldl (fun (m : HashMap Spatial.Signature Nat) c => m.insert c.z.key c.time) {}
  let dates := fun key => due.findD key unlisted
  let rule := match mode with
    | .charged =>
      let since := cs.foldl (fun t c => if start.now.val < c.time then min t c.time else t) limit
      if since+50 < limit && start.held && decide (Pressure.Fast start ∧ Pressure.Boost w) then
        some (barrier w xs start dates since)
      else none
    | _ => none
  let plan := lookup w xs dates (compile w xs dates)
  let grouped := match mode with | .merged => true | _ => false
  let first := (start.now.val+4)/5
  let num := (limit+4)/5-first
  let id := fun (tick : Nat) => tick/5-first
  -- A deadline can span the whole replay clock. Allocate only the
  -- cuts already reached by a seed or a gravity segment.
  let mut pools : HashMap Nat Pool := {}
  for s in seeds do
    if !s.done && s.now.val < limit then
      if let some m := seed? s then
        let i := id s.now.val
        pools := pools.insert i (Pool.add mode (pools.findD i {}) m)
  let mut levels := #[]
  let mut base := if start.now.val%5 == 0 then start else advance start 0
  for i in [:num] do
    let work := pools.findD i {}
    pools := pools.erase i
    let normal := w.instant {base with soft:=false}
    let soft := w.instant {base with soft:=true}
    let expand := fun m => if retired w rule base m then [] else children (plan m.q) normal soft m
    let p := close mode expand stateSpace.count [] work
    let active := p.data.filter fun m => !retired w rule base m
    if base.safe.val == 0 && active.any (fun m => (plan m.q).date > base.now.val) then
      return none
    let f : Sheet := ⟨base,p.data,fun m => p.ids.findD (bucket mode m) p.data.size⟩
    levels := levels.push f
    -- Durations from the same cut have distinct destinations. Give each
    -- task its own pool and join before closing the next time layer.
    let mut pending := #[]
    for d in Space.values 10 do
      let tick := endTick base d
      if legalCut base d && tick < limit then
        let j := id tick
        let dest := pools.findD j {}
        pools := pools.erase j
        let job := Task.spawn fun _ =>
          let costs := speeds w base d grouped
          active.foldl (send mode plan costs) dest
        pending := pending.push (j,job)
    for (j,job) in pending do
      pools := pools.insert j job.get
    base := advance base 0
  return some ⟨levels,id,limit,dates,rule,grouped⟩

end FirstLock.Timed
