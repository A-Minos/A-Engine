import TurnPhase

/- Connect last.rs to the actual one-beat gravity segment. Count whole
   probes, not rounded endpoints: reaching a support row and probing
   beyond it are observably different. -/
namespace FirstLock.TurnTravel
open Scalar Micro TurnMask Dominance

private structure Budget (lo hi : Scalar) (base fuel : Nat) (d : Scalar) : Prop where
  count : base+fuel = 41
  distance : (0 ≤ d.units ∧ d.units ≤ 5000*(scale:Int) ∧
    lo.units + (fuel:Int)*fine ≤ (base:Int)*scale + d.units ∧
    (base:Int)*scale + d.units + (fuel:Int)*fine ≤ hi.units) ∨
    ((fuel:Int)*scale ≤ d.units ∧ 50*(scale:Int) ≤ hi.units)

variable {lo hi d : Scalar} {k fuel : Nat} {w : World}

private theorem first (h : Speed d lo hi) : Budget lo hi 0 41 d := by
  refine ⟨rfl,?_⟩
  simp [Speed,scale] at h ⊢;omega

private theorem Budget.upper (h : Budget lo hi k fuel d) : (k:Int)*scale ≤ hi.units := by
  obtain ⟨count,dist⟩ := h
  simp only [scale,fine,Nat.reducePow] at dist ⊢;omega

private theorem Budget.stop (h : Budget lo hi k (fuel+1) d) (done : d ≤ 0) :
    lo.units ≤ (k:Int)*scale := by
  have dist := h.distance
  change d.units ≤ (0:Scalar).units at done
  rw [unit_zero] at done
  simp only [scale,fine,Nat.reducePow] at dist ⊢;omega

private theorem Budget.short (h : Budget lo hi k (fuel+1) d) (small : d < 1) :
    lo.units < ((k:Int)+1)*scale := by
  have dist := h.distance
  change d.units < (1:Scalar).units at small
  rw [unit_one] at small
  simp only [scale,fine,Nat.reducePow] at dist small ⊢;omega

private theorem Budget.next (h : Budget lo hi k (fuel+1) d) (whole : ¬ d < 1) :
    Budget lo hi (k+1) fuel (d-1) := by
  obtain ⟨count,dist⟩ := h
  refine ⟨by omega,?_⟩
  change ¬ d.units < (1:Scalar).units at whole
  rcases dist with ⟨_,limit,low,high⟩|⟨far,large⟩
  · have e := accurate (d.units-(1:Scalar).units) 1 (by decide)
      (by rw [unit_one] at whole ⊢;simp only [scale,Nat.reducePow] at limit whole ⊢;omega)
    change _ ≤ (d-1).units*↑(1:Nat) ∧ (d-1).units*↑(1:Nat) ≤ _ at e
    have pos : 0 ≤ (d-1).units := by
      change 0 ≤ (round (d.units-(1:Scalar).units) 1).units
      rw [round_value,if_neg (by omega)];omega
    rw [unit_one] at e
    left;simp [scale,fine] at limit low high e ⊢;omega
  · refine .inr ⟨?_,large⟩
    have floor := round_lower (d.units-(1:Scalar).units) 1 (fuel*1048576) (by decide) (by omega)
    change _ ≤ (round (d.units-(1:Scalar).units) 1).units
    rw [unit_one] at floor ⊢
    simp [scale,quantum] at far floor ⊢;omega

-- v.below stores the same orientation one row at a time with plain Spin.
-- At row zero the original spin, including a held snapshot's spin, stays.
def below (q : Target) : Target := {q with pose:=q.pose.move 0 (-1),spin:=.plain}
def row : Target → Nat → Target
  | q,0 => q
  | q,n+1 => row (below q) n

def reserve (tight : Bool) := if tight then allowance.units else (scale:Int)

private theorem spare (tight : Bool) : 0 ≤ reserve tight := by cases tight <;> decide

-- Only a fractional step crossing one extra row needs the phase bound.
-- A whole step has already been accounted for by Budget.next.
private theorem Budget.cross (h : Budget lo hi k (fuel+1) d) (short : d < 1)
    (tight : Bool) (bound : tight → (scale:Int) ≤ d.units + allowance.units) :
    ((k:Int)+1)*scale ≤ hi.units + reserve tight := by
  cases tight with
  | false =>
    have top := h.upper
    simp [reserve,scale] at top ⊢;omega
  | true =>
    have lower := bound rfl
    have dist := h.distance
    change d.units < (1:Scalar).units at short
    rw [unit_one] at short
    simp [reserve,scale,fine] at short dist lower ⊢;omega

structure Exit (tight : Bool) (lo hi : Scalar) (start : Target) (room base n : Nat)
    (result : Target) (locked : Bool) (hit : Option Body) : Prop where
  fits : n ≤ room
  vertex : result = row start n
  natural : locked → n = room
  position : ∀ b, hit = some b → b.pose = result.pose
  upper : ((base:Int)+n)*scale ≤ hi.units + reserve tight
  air : n < room → lo.units < ((base:Int)+n+1)*scale
  stop : n = room → hit = none → lo.units ≤ ((base:Int)+n)*scale

private theorem resting (tight : Bool) (s : State) (valid : Active w s.body) (floor : grounded w.board s.body.pose)
    (dt : Scalar) (force : Bool) (n : Nat) (pos : ¬ d ≤ 0) (hiOK : (k:Int)*scale ≤ hi.units) :
    let q := descend w dt force (n+1) d s
    Exit tight lo hi s.target 0 k 0 q.target q.locked (impact w (n+1) d s.body) := by
  let b := {s.body with locking:=s.body.locking+dt}
  have stop : slam w 41 b = b := by rw [slam,supported w b valid.good floor 1]
  have self (t : State) (eq : t.target = s.target) :
      Exit tight lo hi s.target 0 k 0 t.target t.locked (some s.body) := by
    have margin := spare tight
    refine ⟨Nat.le_refl _,eq,fun _ => rfl,?_,?_,by omega,by simp⟩
    · intro x e;cases e;rw [eq];rfl
    · simp;omega
  rw [descend,if_neg pos,impact,if_neg pos]
  dsimp only;rw [supported w s.body valid.good floor]
  dsimp only
  change Exit tight lo hi s.target 0 k 0
    (if _ then lock w {s with body:=b} else {s with body:=b}).target _ (some s.body)
  split
  · apply self; simp only [lock,State.target,stop]
  · exact self _ rfl

private theorem ended (w : World) (s : State) (dt : Scalar) (force : Bool) (n : Nat)
    (d : Scalar) (done : d ≤ 0) :
    descend w dt force n d s = s ∧ impact w n d s.body = none := by
  cases n
  · exact ⟨rfl,rfl⟩
  · rw [descend,if_pos done,impact,if_pos done];exact ⟨rfl,rfl⟩

private theorem flight (w : World) (s : State) (valid : Active w s.body) (live : s.locked = false)
    (dt : Scalar) (force tight : Bool) (phase : tight → Narrow s.body) (budget : Budget lo hi k fuel d)
    (space : Timed.clearance w fuel s.body.pose < fuel) :
    let q := descend w dt force fuel d s
    ∃ n, Exit tight lo hi s.target (Timed.clearance w fuel s.body.pose) k n q.target q.locked
      (impact w fuel d s.body) := by
  induction fuel generalizing s k d with
  | zero => omega
  | succ m ih =>
    have high := budget.upper
    have margin := spare tight
    by_cases z : d ≤ 0
    · obtain ⟨last,none⟩ := ended w s dt force (m+1) d z
      have low := budget.stop z
      rw [last,none]
      exact ⟨0,Nat.zero_le _,rfl,by simp [live],by simp,by simp;omega,
        by simp [scale] at low ⊢;omega,by simp;omega⟩
    cases ground : grounded w.board s.body.pose with
    | true =>
      rw [Timed.clearance,if_pos ground]
      exact ⟨0,resting tight s valid ground dt force m z high⟩
    | false =>
      rw [Timed.clearance,if_neg (by simp [ground])] at space ⊢
      rw [descend,if_neg z,impact,if_neg z]
      dsimp only
      by_cases small : d < 1
      · obtain ⟨b,e,_,sp,whereTo⟩ := clear_step valid ground d (Int.lt_of_not_ge z) (Int.le_of_lt small)
        rw [if_pos small,e];dsimp only
        let next := {s with body:=Timed.erased s.body b}
        have empty : d-d ≤ 0 := by
          change (round (d.units-d.units) 1).units ≤ (0:Scalar).units
          rw [Int.sub_self];decide
        obtain ⟨last,none⟩ := ended w next dt force m (d-d) empty
        change ∃ n, Exit tight lo hi s.target _ k n (descend w dt force m (d-d) next).target
          (descend w dt force m (d-d) next).locked (impact w m (d-d) next.body)
        rw [last,none]
        have low := budget.short small
        rcases whereTo with ⟨_,same⟩|⟨pos,diff⟩
        · have loc : next.target = s.target := by
            simp [next,Timed.erased,State.target,same,sp]
          exact ⟨0,Nat.zero_le _,loc,by simp [next,live],by simp,by simp;omega,
            fun _ => by simpa using low,by simp⟩
        · have loc : next.target = below s.target := by
            rw [pos] at diff
            simp only [next,Timed.erased,State.target,(beq_eq_false_iff_ne ..).mpr diff,
              Bool.false_eq_true,if_false,pos,below]
          have top := budget.cross small tight (fun use => narrow_cross valid (phase use) d z e diff)
          refine ⟨1,by omega,loc,by simp [next,live],by simp,top,?_,?_⟩ <;>
            simp [scale] at low ⊢ <;> omega
      · obtain ⟨b,e,h,_,whereTo⟩ := clear_step valid ground 1 (by decide) (by decide)
        rcases whereTo with ⟨bad,_⟩|⟨pos,diff⟩
        · exact False.elim (bad rfl)
        rw [if_neg small,e];dsimp only
        let next := {s with body:=Timed.erased s.body b}
        have active : Active w next.body := by dsimp only [next,Timed.erased];split <;> exact h
        have loc : next.target = below s.target := by
          rw [pos] at diff
          simp only [next,Timed.erased,State.target,(beq_eq_false_iff_ne ..).mpr diff,
            Bool.false_eq_true,if_false,pos,below]
        have eq : next.body.pose = s.body.pose.move 0 (-1) := congrArg Target.pose loc
        have room : Timed.clearance w m next.body.pose < m := by rw [eq];omega
        have keep : tight → Narrow next.body := fun use => narrow_full valid (phase use) e pos
        obtain ⟨n,result⟩ := ih next active live keep (budget.next small) room
        rw [loc,eq] at result
        obtain ⟨size,vertex,lock,hit,up,air,stop⟩ := result
        refine ⟨n+1,by omega,vertex,fun l => by rw [lock l],hit,?_,?_,?_⟩
        · simpa [Int.add_assoc,Int.add_comm,Int.add_left_comm] using up
        · intro below
          simpa [Int.add_assoc,Int.add_comm,Int.add_left_comm] using air (by omega)
        · intro floor
          simpa [Int.add_assoc,Int.add_comm,Int.add_left_comm] using stop (by omega)

def boost (s : State) := s.body.turns.val-30

-- Forced 20G changes the distance only when already supported. That
-- row is zero, so the nominal upper bound need only be nonnegative.
theorem physical (s : State) (valid : Active w s.body) (on : s.done = false)
    (cut : legalCut s 0) (aligned : s.now.val%5 = 0) (sdf : Sdf w.handling.sdf)
    (g peak : Scalar) (nn : 0 ≤ g.units) (start : g.units ≤ s.gravity.units)
    (stop : s.gravity.units ≤ peak.units) (tight : Bool) (phase : tight → Narrow s.body) :
    ∃ n, Exit tight (low w.handling.sdf s.soft g (boost s)) (high w.handling.sdf s.soft peak (boost s))
      s.target (Timed.clearance w 41 s.body.pose) 0 n (gravity w s 0).target
      (gravity w s 0).locked (contact w s) := by
  let lo := low w.handling.sdf s.soft g (boost s)
  let hi := high w.handling.sdf s.soft peak (boost s)
  let dt := duration s 0
  have budget : Budget lo hi 0 41 (fallDistance w s dt false) :=
    first (speed w s g peak aligned sdf nn start stop)
  let covers (q : State) := ∃ n, Exit tight lo hi s.target (Timed.clearance w 41 s.body.pose)
    0 n q.target q.locked (contact w s)
  have launch (r : State) (body : r.body = s.body) (held : r.held = s.held)
      (live : r.locked = false) :
      covers (descend w dt (forced w s) 41 (fallDistance w s dt (forced w s)) r) := by
    have active : Active w r.body := by rwa [body]
    have eq : s.target = r.target := by simp only [State.target,body,held]
    dsimp only [covers,contact]
    rw [eq,← body]
    cases f : forced w s with
    | false => exact flight w r active live dt false tight (by rwa [body]) budget (room _ active.1)
    | true =>
      have floor : grounded w.board r.body.pose := by rw [body];exact ((Bool.and_eq_true ..).mp f).2
      rw [Timed.clearance,if_pos floor]
      exact ⟨0,resting tight r active floor dt true 40 (forced_positive w s 0) budget.upper⟩
  have live : s.locked = false := by cases e : s.locked <;> simp [State.done,e] at on ⊢
  have inc (q : State) (h : covers q) (v : Scalar) : covers {q with gravity:=v} := h
  change covers (gravity w s 0)
  simp only [gravity,on,cut,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  split
  · apply inc;apply launch <;> first | rfl | exact live
  · apply launch <;> first | rfl | exact live

-- The innermost Rust loop accumulates these three words for both soft
-- settings. Here we collect contributions to one row instead of writing
-- through the iterator over rows.
structure Travel where
  airborne : Mask
  contact : Mask
  noExcess : Mask

def bucket (b : Nat) : Mask :=
  if b = 0 then ((1 : Mask) <<< 31)-1 else (1 : Mask) <<< (30+b)

private theorem bucket_bit (s : State) : has (bucket (boost s)) s.body.turns := by
  by_cases low : s.body.turns.val ≤ 30
  · rw [bucket,if_pos (show boost s = 0 by unfold boost;omega)]
    have mask : ((1 : Mask) <<< 31)-1 = BitVec.ofNat 64 (2^31-1) := by decide
    rw [mask,has,BitVec.getLsb_ofNat,Nat.testBit_two_pow_sub_one,decide_eq_true s.body.turns.isLt,
      decide_eq_true (show s.body.turns.val < 31 by omega)];rfl
  · rw [bucket,if_neg (show boost s ≠ 0 by unfold boost;omega),has,BitVec.getLsb_shiftLeft]
    rw [show 30+boost s=s.body.turns.val by unfold boost;omega]
    simp [s.body.turns.isLt,show (1 : Mask).getLsb 0 = true by decide]

-- The phase-limited branch adds the allowance to the already padded
-- binary64 estimate, then casts once. The ordinary branch adds one row
-- after the cast. Both loops include the upper endpoint.
def takeRows (tight : Bool) (hi : Scalar) :=
  let max := 2^64-1
  let rows := if tight then min (hi+allowance).floor.toNat max
    else min (min hi.floor.toNat max + 1) max
  min (rows + 1) max

theorem included (tight : Bool) (hi : Scalar) (n : Nat) (len : n < 41)
    (top : (n:Int)*scale ≤ hi.units + reserve tight) : n < takeRows tight hi := by
  cases tight
  · have cast := Int.self_le_toNat (hi.units/(scale:Int))
    change n < min (min (min (hi.units/(scale:Int)).toNat (2^64-1) + 1) (2^64-1) + 1) (2^64-1)
    simp [reserve,scale] at top cast ⊢;omega
  · have bound : (n:Int)*scale ≤ (hi+allowance).units := by
      -- n rows is exactly representable, even when hi overflows.
      have guard := round_lower (hi.units+allowance.units) 1 (n*1048576) (by decide) (by omega)
      change _ ≤ (round (hi.units+allowance.units) 1).units
      simp [reserve,scale,quantum] at top guard ⊢;omega
    have cast := Int.self_le_toNat ((hi+allowance).units/(scale:Int))
    change n < min (min ((hi+allowance).units/(scale:Int)).toNat (2^64-1) + 1) (2^64-1)
    simp [scale] at bound cast ⊢;omega

def contribution (tight : Bool) (f g peak : Scalar) (n : Nat) (soft : Bool) (b : Nat) : Travel :=
  let lo := low f soft g b
  let hi := high f soft peak b
  let bits := bucket b
  if n < takeRows tight hi then
    ⟨if lo < int (n+1 : Nat) then bits else 0,bits,if lo ≤ int n then bits else 0⟩
  else ⟨0,0,0⟩

def Travel.join (x y : Travel) : Travel :=
  ⟨x.airborne ||| y.airborne,x.contact ||| y.contact,x.noExcess ||| y.noExcess⟩

def travel (tight : Bool) (f g peak : Scalar) (n : Nat) :=
  (Space.values 34).foldr (fun (b : Fin 34) accum =>
    ((contribution tight f g peak n false b.val).join (contribution tight f g peak n true b.val)).join accum)
    ⟨0,0,0⟩

private theorem collect {tight : Bool} (s : State) (g peak : Scalar) (n : Nat) (pick : Travel → Mask)
    (join : ∀ a b : Travel, pick (a.join b) = pick a ||| pick b)
    (h : has (pick (contribution tight w.handling.sdf g peak n s.soft (boost s))) s.body.turns) :
    has (pick (travel tight w.handling.sdf g peak n)) s.body.turns := by
  have mem := Space.mem_values (⟨boost s,by unfold boost;omega⟩ : Fin 34)
  unfold travel
  generalize Space.values 34 = xs at mem ⊢
  induction xs with
  | nil => cases mem
  | cons b xs ih =>
    rw [List.foldr_cons,join,union_bit]
    rcases List.mem_cons.mp mem with eq|tail
    · subst b
      left;rw [join,union_bit]
      cases e : s.soft <;> rw [e] at h
      · exact .inl h
      · exact .inr h
    · exact .inr (ih tail)

structure Bits (s : State) (m : Travel) (n room : Nat) (hit : Option Body) : Prop where
  contact : has m.contact s.body.turns
  air : n < room → has m.airborne s.body.turns
  stop : n = room → hit = none → has m.noExcess s.body.turns

theorem covered {tight : Bool} (s : State) (g peak : Scalar) (n : Nat) (valid : Active w s.body)
    (atRow : Exit tight (low w.handling.sdf s.soft g (boost s)) (high w.handling.sdf s.soft peak (boost s))
      s.target (Timed.clearance w 41 s.body.pose) 0 n (gravity w s 0).target
      (gravity w s 0).locked (contact w s)) :
    Bits s (travel tight w.handling.sdf g peak n) n (Timed.clearance w 41 s.body.pose) (contact w s) := by
  let lo := low w.handling.sdf s.soft g (boost s)
  let hi := high w.handling.sdf s.soft peak (boost s)
  have len := Nat.lt_of_le_of_lt atRow.fits (room _ valid.1)
  have yes := included tight hi n len (by simpa only [Int.ofNat_zero,Int.zero_add] using atRow.upper)
  have slot : contribution tight w.handling.sdf g peak n s.soft (boost s) =
      ⟨if lo < int (n+1:Nat) then bucket (boost s) else 0,bucket (boost s),
        if lo ≤ int n then bucket (boost s) else 0⟩ := if_pos yes
  constructor
  · apply collect (w:=w) s g peak n Travel.contact (fun _ _ => rfl)
    rw [slot];exact bucket_bit s
  · intro open'
    have lower : lo < int (n+1 : Nat) := by
      change lo.units < (int (n+1 : Nat)).units
      rw [integral _ (by omega) (by omega)]
      have h : lo.units < ((↑(0:Nat):Int)+n+1)*scale := atRow.air open'
      simpa using h
    apply collect (w:=w) s g peak n Travel.airborne (fun _ _ => rfl)
    rw [slot,if_pos lower];exact bucket_bit s
  · intro floor noHit
    have lower : lo ≤ int n := by
      change lo.units ≤ (int n).units
      rw [integral _ (by omega) (by omega)]
      have h : lo.units ≤ ((↑(0:Nat):Int)+n)*scale := atRow.stop floor noHit
      simpa using h
    apply collect (w:=w) s g peak n Travel.noExcess (fun _ _ => rfl)
    rw [slot,if_pos lower];exact bucket_bit s

-- Graph data not computed by the numeric envelope. goal is a direct
-- lock at the projected bottom; terminal also admits post-wait taps.
structure Graph where
  highest : Highest
  goal : Target → Bool
  terminal : Target → Bool

def Graph.accepts (a : Graph) (w : World) (root : State) (z : Target) :=
  ∀ s, AtCut w root s → s.done = false →
    let q := gravity w s 0
    (q.locked → q.target.key = z.key → a.goal q.target) ∧
    (q.done = false → HardExit w z q → a.terminal q.target)

def entry (a : Graph) (start : Target) (n room extra : Nat) (m : Travel) (lane : Lane) : Mask :=
  let q := row start n
  if n < room then if a.terminal q then m.airborne else 0
  else if a.goal q then m.contact
  else if a.terminal q then
    let alive := if n = 0 then 0 else
      if signed q.pose.y < a.highest start then m.contact else m.noExcess
    match lane with
    | .free => (m.contact &&& unspent extra) ||| alive
    | .spent => alive
    | .expiring => m.noExcess
  else 0

def seeds (tight : Bool) (a : Graph) (w : World) (g peak : Scalar) (extra : Nat) : TurnMask.Table :=
  fun p lane =>
    let len := Timed.clearance w 41 p.pose
    (Space.values (len+1)).foldr (fun (n : Fin (len+1)) out =>
      entry a p n.val len extra (travel tight w.handling.sdf g peak n.val) lane ||| out) 0

private theorem counted {tight : Bool} {n extra : Nat} (a : Graph) (g peak : Scalar) (p : Target) (lane : Lane)
    (turns : Fin 64) (le : n ≤ Timed.clearance w 41 p.pose)
    (yes : has (entry a p n (Timed.clearance w 41 p.pose) extra
      (travel tight w.handling.sdf g peak n) lane) turns) :
    has (seeds tight a w g peak extra p lane) turns := by
  let len := Timed.clearance w 41 p.pose
  have mem := Space.mem_values (⟨n,by dsimp only [len];omega⟩ : Fin (len+1))
  dsimp only [seeds]
  dsimp only [len] at mem
  generalize Space.values (Timed.clearance w 41 p.pose+1) = xs at mem ⊢
  induction xs with
  | nil => cases mem
  | cons i xs ih =>
    rw [List.foldr_cons,union_bit]
    rcases List.mem_cons.mp mem with eq|tail
    · subst i;exact .inl yes
    · exact .inr (ih tail)

private theorem live_entry {a : Graph} {s : State} {n extra : Nat} {m : Travel}
    {lane : Lane} {z : Target}
    (fits : lane.fits s.body) (available : s.body.resets.val < 15 → has (unspent extra) s.body.turns)
    (floor : n = Timed.clearance w 41 s.body.pose)
    (vertex : (gravity w s 0).target = row s.target n)
    (loc : ∀ b, contact w s = some b → b.pose = (gravity w s 0).target.pose)
    (bits : Bits s m n (Timed.clearance w 41 s.body.pose) (contact w s))
    (direct : (gravity w s 0).locked → (gravity w s 0).target.key = z.key → a.goal (gravity w s 0).target)
    (terminal : (gravity w s 0).done = false → HardExit w z (gravity w s 0) → a.terminal (gravity w s 0).target)
    (dep : Departure w a.highest z s lane) (miss : ¬a.goal (gravity w s 0).target) :
    has (entry a s.target n (Timed.clearance w 41 s.body.pose) extra m lane) s.body.turns := by
  rcases dep with ⟨locked,key⟩|⟨live,hard,open',contactOk⟩
  · exact False.elim (miss (direct locked key))
  have term := terminal live hard
  let next := (gravity w s 0).target
  let alive : Mask := if n = 0 then 0 else
    if signed next.pose.y < a.highest s.target then m.contact else m.noExcess
  have spent (high : 15 ≤ s.body.resets.val) : has alive s.body.turns := by
    have air := open' high
    have moved : n ≠ 0 := by
      rw [Timed.clearance,if_neg (by simp [air])] at floor;omega
    dsimp only [alive];rw [if_neg moved]
    split
    · exact bits.contact
    · rename_i notLow
      apply bits.stop floor
      cases hit : contact w s with
      | none => rfl
      | some b =>
        rcases contactOk b hit with ⟨_,low⟩|⟨_,_,crossed⟩
        · omega
        · rw [loc b hit] at crossed;exact False.elim (notLow crossed)
  simp only [entry,← vertex,show ¬n < Timed.clearance w 41 s.body.pose by omega,
    miss,term,if_false,if_true]
  cases lane with
  | free =>
    apply (union_bit ..).mpr
    by_cases low : s.body.resets.val < 15
    · left
      rw [has,BitVec.getLsb_and,Bool.and_eq_true]
      exact ⟨bits.contact,available low⟩
    · exact .inr (spent (by omega))
  | spent => exact spent fits
  | expiring =>
    apply bits.stop floor
    cases hit : contact w s with
    | none => rfl
    | some b => rcases contactOk b hit with ⟨bad,_⟩|⟨bad,_⟩ <;> contradiction

theorem seeded (w : World) (root s : State) (a : Graph) (g peak : Scalar) (extra : Nat)
    (tight : Bool) (phase : tight → Narrow s.body)
    (z : Target) (tags : a.accepts w root z) (reach : AtCut w root s) (on : s.done = false)
    (valid : Active w s.body) (aligned : s.now.val%5 = 0) (cut : legalCut s 0)
    (sdf : Sdf w.handling.sdf) (nn : 0 ≤ g.units) (start : g.units ≤ s.gravity.units)
    (stop : s.gravity.units ≤ peak.units)
    (available : s.body.resets.val < 15 → has (unspent extra) s.body.turns)
    (lane : Lane) (fits : lane.fits s.body) (dep : Departure w a.highest z s lane) :
    has (seeds tight a w g peak extra s.target lane) s.body.turns := by
  obtain ⟨n,index⟩ := physical s valid on cut aligned sdf g peak nn start stop tight phase
  have bits := covered s g peak n valid index
  obtain ⟨direct,terminal⟩ := tags s reach on
  apply counted a g peak s.target lane _ index.fits
  rw [show s.target.pose = s.body.pose from rfl]
  rcases Nat.lt_or_eq_of_le index.fits with air|floor
  · have term : a.terminal (gravity w s 0).target := by
      rcases dep with ⟨locked,_⟩|⟨live,endOk,_⟩
      · exact False.elim ((Nat.ne_of_lt air) (index.natural locked))
      · exact terminal live endOk
    simp only [entry,← index.vertex,air,term,if_true]
    exact bits.air air
  · by_cases goal : a.goal (gravity w s 0).target
    · simp only [entry,← index.vertex,show ¬ n < Timed.clearance w 41 s.body.pose by omega,
        goal,if_false,if_true]
      exact bits.contact
    · exact live_entry fits available floor index.vertex index.position bits direct terminal dep goal

-- Precisely the remaining independent obligations: a regular, legal
-- snapshot; one aligned subframe left; gravity bracketed by the bounds;
-- graph history and destination flags; and union closure of the table
-- initialized from the concrete masks above. No travel hypothesis.
theorem last_wait (w : World) (initial p : Game) (pre keys tail : List Action) (rawResets : Nat)
    (z : Target) (a : Graph) (table : TurnMask.Table) (peak : Scalar)
    (tight : Bool) (gate : tight → LowGate w p.1 peak)
    (regular : Regular initial.1.body) (free : blocked w.board initial.1.body.pose = false)
    (count : initial.1.body.resets = cap 15 rawResets) (arrived : after w initial pre = p)
    (on : p.1.done = false) (aligned : p.1.now.val%5 = 0) (legal : legalCut p.1 0)
    (sdf : Sdf w.handling.sdf) (nn : 0 ≤ initial.1.gravity.units)
    (start : initial.1.gravity.units ≤ p.1.gravity.units) (stop : p.1.gravity.units ≤ peak.units)
    (closed : Closed w p.1 a.highest table) (bound : Bounds w p.1 a.highest)
    (tags : a.accepts w p.1 z)
    (kept : ∀ q lane, table q lane ||| seeds tight a w initial.1.gravity peak
      (initial.1.body.turns.val-rawResets) q lane = table q lane)
    (same : (after w p keys).1.now = p.1.now)
    (run : Run w p z (keys ++ .wait 0 :: tail) (endTick p.1 0)) :
    allows table p.1 := by
  have snapshot := TurnMask.stable w initial pre regular rawResets count (by rwa [arrived])
  rw [arrived] at snapshot
  have active : Active w p.1.body := by
    have h := path w initial.1 (normalize (motion w) (repeatController w) initial pre)
      (regular_active free regular)
    rw [normalize_exact] at h
    rw [← arrived];exact h.1
  apply one_wait p z keys tail _ closed bound _ snapshot.1 snapshot.2 aligned same legal run
  intro s reach live _ available lane fits dep
  obtain ⟨date,inputs,seen⟩ := reach
  have route := path w p.1 inputs active
  rw [seen] at route
  have eq := route.2 date
  have cut : legalCut s 0 := by simpa only [legalCut,endTick,date] using legal
  have phase (use : tight) : Narrow s.body :=
    narrow_at active ⟨date,inputs,seen⟩ live peak sdf (Int.le_trans nn start) stop (gate use)
  have ok := seeded w p.1 s a initial.1.gravity peak _ tight phase z tags ⟨date,inputs,seen⟩ live route.1
    (by rwa [date]) cut sdf nn (by rwa [eq]) (by rwa [eq]) available lane fits dep
  rw [← kept]
  exact (union_bit ..).mpr (.inr ok)

end FirstLock.TurnTravel
