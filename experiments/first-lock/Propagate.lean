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

-- Only the finite part of the key uses machine arithmetic. The partition
-- offset is added as a Nat even for an unrestricted proposed band.
private def packed (kind : Fin 7) (spin : Fin 3) (held : Bool) (rot : Rotation) (x y low : Coord) :=
  let shape := ((kind.val*3+spin.val)*2+held.toNat)*4+rot.val
  (((shape*256+x.val)*256+y.val)*256+low.val)*64

private def packed64 (kind : Fin 7) (spin : Fin 3) (held : Bool) (rot : Rotation) (x y low : Coord) :=
  let shape := ((kind.val.toUInt64*3+spin.val.toUInt64)*2+held.toUInt64)*4+rot.val.toUInt64
  ((((shape*256+x.val.toUInt64)*256+y.val.toUInt64)*256+low.val.toUInt64)*64).toNat

@[csimp] theorem packed_eq : packed = packed64 := by
  funext kind spin held rot x y low
  have add (a b : UInt64) : (a+b).toNat = (a.toNat+b.toNat) % UInt64.size := rfl
  have mul (a b : UInt64) : (a*b).toNat = (a.toNat*b.toNat) % UInt64.size := rfl
  have nat (a : Nat) : a.toUInt64.toNat = a % UInt64.size := rfl
  have lit (n : Nat) : (OfNat.ofNat n : UInt64).toNat = n % UInt64.size := rfl
  have flag : held.toUInt64.toNat = held.toNat := by cases held <;> rfl
  have bit : held.toNat ≤ 1 := by cases held <;> decide
  simp (disch := omega) only [packed,packed64,add,mul,nat,lit,flag,UInt64.size,Nat.mod_eq_of_lt]

-- Nat hashes to its own low bits. In merged mode the lowest 14 bits
-- are identical for all poses with the same record low. Mix the packed
-- key for indexing, retaining the complete integer for equality.
structure Bucket where
  code : Nat
  deriving BEq

instance : Hashable Bucket where
  hash k := mixHash k.code.toUInt64 (k.code.toUInt64 >>> 14)

def bucket (mode : Partition) (m : Mark) : Bucket :=
  let p := m.q.pose
  let kind : Fin 7 := match p.piece with
    | .i => 0 | .o => 1 | .t => 2 | .l => 3 | .j => 4 | .s => 5 | .z => 6
  let spin : Fin 3 := match m.q.spin with | .plain => 0 | .mini => 1 | .full => 2
  let separate := match mode with
    | .merged => 0
    | .charged => if m.band.fresh then min 31 m.band.least else 32
    | .counted => m.band.least
    | .phased => m.band.hi.toNat / 50000
  ⟨packed kind spin m.q.held p.rot p.x p.y m.band.low + separate⟩

def merge (a b : Band) : Band :=
  ⟨a.low,min a.lo b.lo,max a.hi b.hi,min a.least b.least,max a.most b.most,
    min a.resets b.resets,max a.excess b.excess,min a.total b.total,a.fresh && b.fresh,a.wide || b.wide⟩

structure Pool where
  ids : HashMap Bucket Nat := {}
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

-- Fold the cached moves directly into the queue, in children order.
def expand (mode : Partition) (r : Routes) (normal soft : Bool) (p : Pool) (m : Mark) :=
  let apply := fun q (move : Move) => Pool.add mode q (move.apply m.band)
  let q := r.turns.foldl apply (Pool.add mode p m)
  let q := (r.moves normal).foldl apply q
  if soft = normal then q else (r.moves soft).foldl apply q

theorem expand_eq (mode : Partition) (r : Routes) (normal soft : Bool) (p : Pool) (m : Mark) :
    expand mode r normal soft p m = (children r normal soft m).foldl (Pool.add mode) p := by
  by_cases eq : soft = normal <;>
    simp [expand,children,eq,List.foldl_map,List.foldl_append,Function.comp_def]

-- Revisit a bucket only after processing its latest band. Many different
-- sends and zero-time moves can widen it before its turn in the queue.
def close (visit : Pool → Mark → Pool) : Nat → List Nat → Pool → Pool
  | 0,_,p => p
  | n+1,[],p => if p.todo.isEmpty then p else
      close visit n p.todo.reverse {p with todo:=[]}
  | n+1,i::rest,p =>
    if h : i < p.data.size then
      let m := p.data[i]
      let p := {p with queued:=p.queued.set! i false}
      close visit n rest (visit p m)
    else p

def send (mode : Partition) (plan : Target → Routes) (f : Speeds) (p : Pool) (m : Mark) : Pool :=
  let room := (plan m.q).room
  if room == 0 then Pool.add mode p m else
  (charges f m.band).foldl (fun z r =>
    (landing room m r).live.foldl (Pool.add mode) z) p

-- Keep the exact prefix when even the wider initial band cannot
-- certify the restored height on the microcell grid.
def seed? (s : State) : Option Mark :=
  let m := initial s
  if Micro.Phase s.body m.band.lo m.band.wide then some m else none

def build (mode : Partition) (w : World) (start : State) (seeds : List State) (xs : Rows Target)
    (cs : List Claim) (limit unlisted : Nat) : Option (Σ a : Schedule, Plan w a.dates) := Id.run do
  let due := cs.foldl (fun (m : HashMap Spatial.Signature Nat) c => m.insert c.z.key c.time) {}
  let dates := fun key => due.findD key unlisted
  let rule := match mode with
    | .charged =>
      let since := cs.foldl (fun t c => if start.now.val < c.time then min t c.time else t) limit
      if since+50 < limit && start.held && decide (Pressure.Fast start ∧ Pressure.Boost w) then
        some (barrier w xs start dates since)
      else none
    | _ => none
  let moves := prepare w xs dates
  let plan := moves.val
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
    let visit := fun p m => if retired w rule base m then p else expand mode (plan m.q) normal soft p m
    let p := close visit stateSpace.count [] work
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
  return some ⟨⟨levels,id,limit,dates,rule,grouped⟩,moves⟩

end FirstLock.Timed
