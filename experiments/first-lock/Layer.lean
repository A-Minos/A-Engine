import KickBand

/- search_layers is an optimistic envelope, not a physical visit table.
   A closed target needs no second offer. For a new target we must also
   preserve the phase upper bound, not merely the integer row. -/
namespace FirstLock.Layer
open TurnTravel Timed Spatial KickBand

-- Extending a ray once it has stopped cannot change its length or end.
private theorem stopped (w : World) (p : Pose) (fuel : Nat) (stop : clearance w fuel p < fuel) :
    clearance w (fuel+1) p = clearance w fuel p ∧
    ray w.board (fuel+1) p = ray w.board fuel p := by
  induction fuel generalizing p with
  | zero => omega
  | succ n ih =>
    cases h : grounded w.board p with
    | true => simp only [clearance,ray,h,if_true,and_self]
    | false =>
      rw [clearance,if_neg (by simp [h])] at stop
      obtain ⟨len,last⟩ := ih (p.move 0 (-1)) (by omega)
      rw [clearance,len,clearance,ray,last,ray]
      simp only [and_self]

variable {w : World} {q : Target}

private theorem step (free : blocked w.board q.pose = false)
    (space : 0 < clearance w 41 q.pose) :
    grounded w.board q.pose = false ∧
    clearance w 41 q.pose = clearance w 41 (below q).pose + 1 ∧
    ray w.board 41 q.pose = ray w.board 41 (below q).pose := by
  have air : grounded w.board q.pose = false := by
    cases h : grounded w.board q.pose with
    | false => rfl
    | true => rw [clearance,if_pos h] at space;omega
  obtain ⟨len,last⟩ := stopped w q.pose 41 (room _ free)
  rw [clearance,if_neg (by simp [air])] at len
  rw [ray,if_neg (by simp [air])] at last
  exact ⟨air,len.symm,last.symm⟩

-- Only the snapshot can supply a non-plain verdict off support. In the
-- spatial cover a slam is a sequence of soft edges after a shift/Hold.
theorem supported (w : World) (start : Target) (plain : start.spin = .plain) (keys : List Key) :
    Supported w (keys.foldl (edge w) start) := by
  suffices ∀ z, Supported w z → Supported w (keys.foldl (edge w) z) from this start (.inl plain)
  induction keys with
  | nil => exact fun _ h => h
  | cons k _ ih =>
    intro z ok
    apply ih
    cases k <;> simp only [edge,side,twist]
    all_goals repeat' split
    all_goals try first | exact ok | exact Or.inl rfl
    all_goals
      rename_i p test _
      cases h : grounded w.board p
      · exact Or.inl (by simp [verdict,h])
      · exact Or.inr h

-- The same equality covers an arbitrary prefix of a compressed flight
-- from a plain sky alignment. It does not require the intervening rows
-- to be in the queue, nor a particular SDF or fall rate.
theorem projected (free : blocked w.board q.pose = false) (spin : Supported w q)
    (n : Nat) (fits : n ≤ clearance w 41 q.pose) : bottom w (row q n) = bottom w q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    obtain ⟨air,len,last⟩ := step free (by omega)
    have plain := spin.resolve_right (by simp [air])
    rw [row,ih (q:=below q) air (.inl rfl) (by omega)]
    simp only [bottom,last,below,plain]

-- At an actual aligned cut the projected signature, including Hold and
-- Spin, is exactly that of the launch hard drop, even on natural lock.
theorem cut (s : State) (valid : Active w s.body) (on : s.done = false)
    (spin : Supported w s.target) (legal : legalCut s 0) (aligned : s.now.val%5 = 0)
    (sdf : Sdf w.handling.sdf) (nn : 0 ≤ s.gravity.units) :
    (bottom w (gravity w s 0).target).key = (lock w s).target.key := by
  obtain ⟨n,r⟩ := physical s valid on legal aligned sdf s.gravity s.gravity nn
    (Int.le_refl _) (Int.le_refl _) false (by simp)
  obtain ⟨pos,tag⟩ := Agenda.ray w s.body valid 41
  rw [r.vertex,projected valid.1 spin n r.fits]
  simp only [bottom,lock,State.target,pos,tag]

abbrev Beat := Fin 65536

-- Sources of phase values in the queue. Shifts, ordinary turns and
-- slams copy a value. Live subtracts the rounded gap from ROW; a kick
-- may increase to .1. Both air seeds and fall proposals clamp to ROW
-- for finite SDF. For the drift limit the rounded gain is at most the
-- remaining room on the .05 grid (room = gain = 0 for the full cap).
inductive Phase : Nat → Prop
  | live (gap : Nat) : Phase (1000000-gap)
  | fresh : Phase 960000
  | trapped : Phase 100000
  | kick {p} : Phase p → Phase (max p 100000)
  | clamp (remaining room gain : Nat) (grid : room ≤ 50000) (fits : gain ≤ room) :
      Phase (min remaining (1000000-room+gain))

theorem Phase.bound {p : Nat} (h : Phase p) : p ≤ 1000000 := by
  induction h <;> omega

def stamp (beat : Beat) := 4294967295 - beat.val

-- Whole queue slice [first, head) after closing the zero-time moves.
-- old is the pre-close slot; fresh aggregates any phase offers made by
-- the next-layer pushes before a particular lookup. A cheaper counter
-- can improve an open slot but can never reopen a stamped one.
structure Slice where
  beat : Beat
  queue : List (Target × Nat)
  phases : ∀ z p, (z,p) ∈ queue → Phase p
  old : Target → Nat
  prior : ∀ z, old z ≤ 1000000 ∨ ∃ k : Beat, k < beat ∧ old z = stamp k
  fresh : Target → Fin 1000001

def Slice.best (a : Slice) (z : Target) :=
  max (a.queue.foldl (fun slot node => if node.1 = z then stamp a.beat else slot) (a.old z))
    (a.fresh z).val

private theorem sealed (beat : Beat) (xs : List (Target × Nat)) (z : Target) (old : Nat) :
    xs.foldl (fun slot node => if node.1 = z then stamp beat else slot) old =
      if xs.any (fun node => decide (node.1 = z)) then stamp beat else old := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    by_cases eq : x.1 = z <;> simp [eq]

-- Equality tests *this* beat; > ROW tests closure on any beat. In
-- particular, an earlier, possibly slower layer cannot witness the run.
theorem closed (a : Slice) (z : Target) :
    (a.best z = stamp a.beat ↔ ∃ p, (z,p) ∈ a.queue) ∧
    (1000000 < a.best z ↔ 1000000 < a.old z ∨ ∃ p, (z,p) ∈ a.queue) := by
  have mem : a.queue.any (fun node => decide (node.1 = z)) ↔ ∃ p, (z,p) ∈ a.queue := by
    simp only [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨r,p⟩,h,eq⟩;change r = z at eq;subst r;exact ⟨p,h⟩
    · rintro ⟨p,h⟩;exact ⟨(z,p),h,rfl⟩
  have high : 1000000 < stamp a.beat := by unfold stamp;omega
  rw [Slice.best,sealed,← mem]
  split
  · rename_i yes;simp only [yes,true_or,or_true,iff_true];omega
  · rename_i no;simp only [no,or_false,iff_false]
    rcases a.prior z with openSlot|⟨k,earlier,tag⟩
    · omega
    · have later : stamp a.beat < a.old z := by
        rw [tag];unfold stamp;change k.val < a.beat.val at earlier;omega
      omega

-- No compression while launch-height edges are being suppressed, and
-- no substitution for the phase-preserving SDF-infinity edge. The test
-- always queries the *plain* target one free row below.
def Slice.skip (a : Slice) (sdf : Nat) (entry : Bool) (z : Target) :=
  sdf ≠ 41 ∧ entry = false ∧ a.best (below z) = stamp a.beat

-- The strict crossing test is remaining > ROW before subtracting ROW.
-- Its clamped residue is the label offered to Layer::push. A common
-- phase limit suffices; the finite-SDF branch uses a full row.
def offers (w : World) (fall limit : Nat) (z : Target) (p : Nat) (dst : Target) (out : Nat) :=
  ∃ n, 0 < n ∧ n ≤ clearance w 41 z.pose ∧ n*1000000 < p + fall ∧
    dst = row z n ∧ out ≤ min limit (p + fall - n*1000000)

-- Follow a run as far as needed, not just one neighbour. Every offer
-- of the unpruned fall loop is either closed on this beat already or
-- reproduced by an unskipped launch with at least the same residue.
-- At infinity or with an air entry pending even the source label stays
-- unchanged: no claim about replacing slams or suppressed launches.
theorem retained (a : Slice) (sdf : Nat) (entry : Bool) (fall limit : Nat)
    {p : Nat} {dst : Target} {out : Nat} (free : blocked w.board q.pose = false)
    (queued : (q,p) ∈ a.queue) (edge : offers w fall limit q p dst out) :
    (sdf ≠ 41 ∧ entry = false ∧ a.best dst = stamp a.beat) ∨
    ∃ z r, (z,r) ∈ a.queue ∧ ¬a.skip sdf entry z ∧
      (sdf = 41 ∨ entry = true → (z,r) = (q,p)) ∧ offers w fall limit z r dst out := by
  obtain ⟨n,pos,fits,reach,target,phase⟩ := edge
  induction n generalizing q p with
  | zero => omega
  | succ n ih =>
    by_cases skip : a.skip sdf entry q
    · obtain ⟨r,mem⟩ := (closed a (below q)).1.mp skip.2.2
      have upper := (a.phases q p queued).bound
      obtain ⟨air,len,_⟩ := step free (by omega)
      rw [row] at target
      by_cases done : n = 0
      · subst n;rw [target,row];exact .inl skip
      · rcases ih (q:=below q) air mem (by omega) (by omega) (by omega) target (by omega) with
          closedNow|⟨z,s,inQueue,kept,_,offer⟩
        · exact .inl closedNow
        · exact .inr ⟨z,s,inQueue,kept,by simp [skip.1,skip.2.1],offer⟩
    · exact .inr ⟨q,p,queued,skip,fun _ => rfl,n+1,pos,fits,reach,target,phase⟩

end FirstLock.Layer
