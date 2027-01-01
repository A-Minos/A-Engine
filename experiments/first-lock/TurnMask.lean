import TurnHistory

/- Backwards search within the timestamp preceding a gravity segment.
   The indexed counter is local turns (not lifetime turns or resets).
   Geometry and Spin are those of the actual button successor. -/
namespace FirstLock.TurnMask
open Dominance

abbrev Mask := BitVec 64
abbrev Table := Target → Lane → Mask
abbrev Highest := Target → Int

def has (m : Mask) (n : Fin 64) := m.getLsb n.val

-- BitVec shifts past 63 produce zero, exactly the checked_shl fallback.
-- Wrapping subtraction then accepts every turn count, not an empty set.
def unspent (extra : Nat) : Mask := ((1 : Mask) <<< (15+extra)) - 1

theorem unspent_bit (b : Body) (extra : Nat) (bound : excess b ≤ extra)
    (room : b.resets.val < 15) : has (unspent extra) b.turns := by
  have pos : 0 < 2^(15+extra) := Nat.pow_pos (by decide)
  have diff : 2^(15+extra)+(2^64-1) = (2^(15+extra)-1)+2^64 := by omega
  have small : b.turns.val < 15+extra := by simp only [excess,room,if_true] at bound;omega
  unfold has unspent BitVec.getLsb
  rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,show (1 : Mask).toNat = 1 by decide,
    Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_add_mod,diff,Nat.add_mod_right,
    Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true b.turns.isLt,
    decide_eq_true small];rfl

def turnBack (m : Mask) := (m >>> 1) ||| (m &&& ((1 : Mask) <<< 63))

def resetBack (m : Mask) := if m.getLsb 0 then BitVec.allOnes 64 else (0 : Mask)

def shiftBack (mayReset : Bool) (m free : Mask) :=
  if mayReset then m ||| resetBack free else m

theorem turn_bit (m : Mask) (n : Fin 64) :
    has (turnBack m) n = has m (cap 63 (n.val+1)) := by
  simp only [has,turnBack,BitVec.getLsb_or,BitVec.getLsb_and,BitVec.getLsb_ushiftRight,
    BitVec.getLsb_shiftLeft,cap]
  by_cases top : n.val = 63
  · rw [top,BitVec.getLsb_ge m (1+63) (by decide)]
    simp [show (1 : Mask).getLsb 0 = true by decide,show min 63 64 = 63 by decide]
  · have lt : n.val < 63 := by omega
    rw [decide_eq_true lt,show min 63 (n.val+1) = 1+n.val by omega]
    simp

theorem reset_bit (m : Mask) (n : Fin 64) : has (resetBack m) n = m.getLsb 0 := by
  unfold has resetBack
  cases m.getLsb 0
  · exact BitVec.getLsb_zero
  · exact BitVec.getLsb_allOnes.trans (decide_eq_true n.isLt)

theorem union_bit (m v : Mask) (n : Fin 64) :
    has (m ||| v) n = true ↔ has m n = true ∨ has v n = true := by
  rw [has,BitVec.getLsb_or,Bool.or_eq_true];rfl

theorem shift_bit (mayReset : Bool) (m free : Mask) (n : Fin 64) :
    has (shiftBack mayReset m free) n = true ↔
      has m n = true ∨ (mayReset = true ∧ free.getLsb 0 = true) := by
  cases mayReset <;> simp [shiftBack,union_bit,reset_bit]

abbrev lower (highest : Highest) (s : State) (c : Body) :=
  signed c.pose.y < signed s.body.pose.y ∧ signed c.pose.y < highest s.target

-- Edge::Slam promotes every lane to ALL only for a possible new low
-- with destination free[0]. Hold and HoldSlam always start afresh.
def pull (highest : Highest) (s next : State) (m : Lane → Mask) (lane : Lane) : Key → Mask
  | .cw | .ccw | .half => turnBack (m lane)
  | .left | .right => shiftBack (decide (lower highest s next.body)) (m lane) (m .free)
  | .hold => resetBack (m .free)
  | .soft | .drop => m lane

-- Once resets reach 14, a successful tap's increment takes place before
-- resetDelay. From then on either the timer survives or a fresh counter
-- regime starts (Hold or a record low during an instant fall).
structure Kept (b c : Body) : Prop where
  count : b.resets.val ≤ c.resets.val
  timer : 14 ≤ b.resets.val → c.locking = b.locking
  bound : excess c ≤ excess b

theorem Kept.fits {b c : Body} {lane : Lane} (h : Kept b c) (ok : lane.fits b) :
    lane.fits c := by
  cases lane with
  | free => trivial
  | spent => exact Nat.le_trans ok h.count
  | expiring =>
    obtain ⟨high,late⟩ := ok
    exact ⟨Nat.le_trans high h.count,by rwa [h.timer high]⟩

def advance (b c : Body) : Key → Prop
  | .cw | .ccw | .half => c.turns = cap 63 (b.turns.val+1)
  | .hold => False
  | _ => c.turns = b.turns

def restart (w : World) (s : State) (c : Body) : Key → Prop
  | .hold => True
  | .left | .right => w.instant s ∧ Below s.body c
  | _ => False

def Transfer (w : World) (s : State) (k : Key) (c : Body) :=
  Good c ∧ ((Kept s.body c ∧ advance s.body c k) ∨ (restart w s c k ∧ Fresh c))

private theorem incremented (b c : Body) (resets : c.resets = b.moved.resets)
    (timer : c.locking = b.locking) (turns : c.turns.val ≤ b.turns.val+1) :
    Kept b c.resetDelay ∧ c.resetDelay.turns = c.turns := by
  have count : c.resets.val = min 15 (b.resets.val+1) := by rw [resets];rfl
  have le : excess c ≤ excess b := by unfold excess;split <;> split <;> omega
  unfold Body.resetDelay;split
  · exact ⟨⟨by dsimp only;omega,fun h => False.elim (by omega),le⟩,rfl⟩
  · exact ⟨⟨by omega,fun _ => timer,le⟩,rfl⟩

private theorem rotated (w : World) (s : State) (r : Rotation)
    (good : Good s.body) (changed : rotate w s r ≠ s) :
    let c := (rotate w s r).body
    Good c ∧ Kept s.body c ∧ c.turns = cap 63 (s.body.turns.val+1) := by
  simp only [rotate,good.kick] at changed ⊢
  cases e : turn w.board s.body.pose r with
  | none => rw [e] at changed;exact False.elim (changed rfl)
  | some result =>
    obtain ⟨p,n⟩ := result
    refine ⟨good_turn good r p n e,?_⟩
    have applyTurn (c : Body) (turns : c.turns = cap 63 (s.body.turns.val+1))
        (resets : c.resets = s.body.moved.resets) (timer : c.locking = s.body.locking) :
        Kept s.body c.resetDelay ∧ c.resetDelay.turns = cap 63 (s.body.turns.val+1) := by
      rw [← turns];exact incremented _ _ resets timer (by rw [turns];exact Nat.min_le_right ..)
    simp only [Body.turn];apply applyTurn <;> rfl

private theorem shifted (w : World) (s : State) (dx : Int)
    (good : Good s.body) (changed : shift w s dx ≠ s) :
    let c := (shift w s dx).body
    Good c ∧ ((Kept s.body c ∧ c.turns = s.body.turns) ∨
       ((w.instant s = true ∧ Below s.body c) ∧ Fresh c)) := by
  let b := {s.body.moved with pose:=s.body.pose.move dx 0,spin:=Spin.plain}
  let c := if w.instant s then slam w 41 b else b
  simp only [shift] at changed ⊢
  split
  · rename_i hit;rw [if_pos hit] at changed;contradiction
  · have start : Good b := by simp only [Good,b,Body.moved,row_side];exact good
    have step : Good c ∧ ((c.turns = b.turns ∧ c.resets = b.resets ∧ c.locking = b.locking) ∨
        ((w.instant s = true ∧ Below s.body c) ∧ Fresh c)) := by
      dsimp only [c];split
      · rename_i on
        obtain ⟨band,_,timer,⟨turns,resets,_⟩|⟨fresh,below⟩⟩ := slam_history w b 41 start
        · exact ⟨band,.inl ⟨turns,resets,timer⟩⟩
        · have pos : b.pose.y = s.body.pose.y := by
            simp only [b,Pose.move,Pose.make,Int.add_zero,restore_coord]
          rw [Below,pos] at below
          exact ⟨band,.inr ⟨⟨on,below⟩,fresh⟩⟩
      · exact ⟨start,.inl ⟨rfl,rfl,rfl⟩⟩
    have next : Good c.resetDelay := by
      simp only [Good,(after_delay c).1,(after_delay c).2.2];exact step.1
    refine ⟨next,?_⟩
    rcases step.2 with ⟨turns,resets,timer⟩|⟨⟨on,below⟩,fresh⟩
    · obtain ⟨kept,delay⟩ := incremented s.body c resets timer (by rw [turns];exact Nat.le_succ _)
      exact .inl ⟨kept,delay.trans turns⟩
    · have clear : Below s.body c.resetDelay ∧ Fresh c.resetDelay := by
        unfold Body.resetDelay;split <;> exact ⟨below,fresh⟩
      exact .inr ⟨⟨on,clear.1⟩,clear.2⟩

private theorem swapped (w : World) (s : State) (changed : swap w s ≠ s)
    (live : (swap w s).done = false) : Good (swap w s).body ∧ Fresh (swap w s).body := by
  simp only [swap] at changed live ⊢
  split
  · rename_i used;rw [if_pos used] at changed;contradiction
  · rename_i free;rw [if_neg free] at live
    split
    · rename_i failed;rw [failed] at live;simp [State.done] at live
    · rename_i p _
      let b : Body := ⟨p,Scalar.int p.row-Scalar.frac 4 100,p.y,.plain,0,0,0,0⟩
      have start : Good b := regular_window b (interior_regular b (interior_spawn p))
      let c := if w.instant s then slam w 41 b else b
      change Good c ∧ Fresh c
      dsimp only [c];split
      · have fall := slam_history w b 41 start
        refine ⟨fall.good,?_⟩
        rcases fall.counters with ⟨turns,resets,_⟩|⟨low,_⟩
        · exact ⟨resets,turns⟩
        · exact low
      · exact ⟨start,rfl,rfl⟩

theorem tap (w : World) (s : State) (k : Key) (good : Good s.body) (changed : press w s k ≠ s)
    (live : (press w s k).done = false) : Transfer w s k (press w s k).body := by
  have on : s.done = false := by
    cases e : s.done
    · rfl
    · exact False.elim (changed (by simp [press,e]))
  simp only [press,on,Bool.false_eq_true,if_false] at changed live ⊢
  cases k with
  | cw | ccw | half =>
    obtain ⟨band,keep⟩ := rotated w s _ good changed
    exact ⟨band,.inl keep⟩
  | left | right => exact shifted w s _ good changed
  | hold =>
    obtain ⟨band,clear⟩ := swapped w s changed live
    exact ⟨band,.inr ⟨trivial,clear⟩⟩
  | soft => exact ⟨good,.inl ⟨⟨Nat.le_refl _,fun _ => rfl,Nat.le_refl _⟩,rfl⟩⟩
  | drop =>
    dsimp only at changed live
    split at changed
    · contradiction
    · rename_i ok;rw [if_neg ok] at live;simp [State.done,lock] at live

private theorem Transfer.bound {w : World} {s : State} {k : Key} {b : Body}
    (h : Transfer w s k b) : excess b ≤ excess s.body := by
  rcases h.2 with ⟨kept,_⟩|⟨_,fresh⟩
  · exact kept.bound
  · rw [fresh.excess_eq];exact Nat.zero_le _

-- The snapshot passed to Graph::new can precede this layer by many
-- segments. Its regular test and initial excess suffice for later nodes.
theorem stable (w : World) (p : Game) (keys : List Action) (regular : Regular p.1.body)
    (rawResets : Nat) (count : p.1.body.resets = cap 15 rawResets)
    (live : (after w p keys).1.done = false) :
    Good (after w p keys).1.body ∧
    excess (after w p keys).1.body ≤ p.1.body.turns.val - rawResets := by
  have run (s : State) (l : List Action) (good : Good s.body)
      (on : (l.foldl (motion w).step s).done = false) :
      Good (l.foldl (motion w).step s).body ∧
      excess (l.foldl (motion w).step s).body ≤ excess s.body := by
    induction l generalizing s with
    | nil => exact ⟨good,Nat.le_refl _⟩
    | cons a tail ih =>
      let q := (motion w).step s a
      have active : q.done = false := by
        cases h : q.done
        · rfl
        · change (tail.foldl (motion w).step q).done = false at on
          rw [stopped _ _ _ h,h] at on;cases on
      have step : Good q.body ∧ excess q.body ≤ excess s.body := by
        cases a with
        | press k =>
          by_cases same : press w s k = s
          · simp only [q,motion,Motion.step,same];exact ⟨good,Nat.le_refl _⟩
          · have t := tap w s k good same active
            exact ⟨t.1,t.bound⟩
        | wait d => exact good_wait s good w d
        | release k =>
          cases k <;> try exact ⟨good,Nat.le_refl _⟩
          dsimp only [q,motion,Motion.step];split <;> exact ⟨good,Nat.le_refl _⟩
      obtain ⟨valid,bound⟩ := ih q step.1 on
      exact ⟨valid,Nat.le_trans bound step.2⟩
  have r := run p.1 (normalize (motion w) (repeatController w) p keys) (regular_window _ regular)
  rw [normalize_exact] at r
  obtain ⟨good,bound⟩ := r live
  exact ⟨good,Nat.le_trans bound (by simp only [excess,count,cap];split <;> omega)⟩

-- Restrict the closure obligation to actual live edges of this layer.
-- In particular a failed turn does not require an inverse rotation edge.
def AtCut (w : World) (root s : State) :=
  s.now = root.now ∧ ∃ inputs : List Action, inputs.foldl (motion w).step root = s

def Closed (w : World) (root : State) (highest : Highest) (table : Table) :=
  ∀ s k, AtCut w root s →
    let next := press w s k
    next ≠ s → next.done = false → ∀ lane,
      table s.target lane ||| pull highest s next (table next.target) lane k = table s.target lane

def Bounds (w : World) (root : State) (highest : Highest) :=
  ∀ s, AtCut w root s → s.done = false → signed s.body.low ≤ highest s.target

private theorem clock_head (w : World) (s : State) (a : Action) (tail : List Action)
    (clock : ((a::tail).foldl (motion w).step s).now = s.now) :
    ((motion w).step s a).now = s.now := by
  apply Fin.ext
  have up := clock_lower w ((motion w).step s a) tail
  rw [List.foldl_cons] at clock
  rw [clock] at up
  exact Nat.le_antisymm up (step_clock w s a)

private theorem idle (w : World) (s : State) (d : Fin 10) (time : (gravity w s d).now = s.now) :
    gravity w s d = s := by
  cases active : s.done
  · cases cut : legalCut s d
    · simp [gravity,cut]
    · have later := endTick_later s d
      rw [← gravity_clock w s d active cut,time] at later;omega
  · simp [gravity,active]

-- Equality of endpoint clocks, rather than a syntactic input filter,
-- excludes every positive wait. Releases and disabled actions are inert
-- for this table, even when they alter the next tap's soft-drop mode.
theorem head (w : World) (s : State) (a : Action) (tail : List Action)
    (clock : ((a::tail).foldl (motion w).step s).now = s.now)
    (live : ((a::tail).foldl (motion w).step s).done = false) :
    let q := (motion w).step s a
    q.now = s.now ∧ q.done = false ∧
      ((q.body = s.body ∧ q.held = s.held) ∨ ∃ k, a = .press k ∧ q ≠ s) := by
  let q := (motion w).step s a
  have time := clock_head w s a tail clock
  have on : q.done = false := by
    cases h : q.done
    · rfl
    · change (tail.foldl (motion w).step q).done = false at live
      rw [stopped _ _ _ h,h] at live;cases live
  refine ⟨time,on,?_⟩
  by_cases same : q = s
  · exact .inl ⟨congrArg State.body same,congrArg State.held same⟩
  cases a with
  | press k => exact .inr ⟨k,rfl,same⟩
  | release k =>
    left
    cases k <;> try exact ⟨rfl,rfl⟩
    simp only [motion,Motion.step];split <;> exact ⟨rfl,rfl⟩
  | wait d => exact False.elim (same (idle w s d time))

-- A counter restart, if needed, is on the actual input path.
-- Without it 15 stays saturated and a timer at 14 or 15 is unchanged.
theorem pressure (w : World) (s : State) (keys : List Action) (good : Good s.body)
    (clock : (keys.foldl (motion w).step s).now = s.now)
    (live : (keys.foldl (motion w).step s).done = false) :
    Kept s.body (keys.foldl (motion w).step s).body ∨
    ∃ pre k rest, keys = pre ++ Action.press k :: rest ∧
      let p := pre.foldl (motion w).step s
      restart w p (press w p k).body k ∧ Fresh (press w p k).body := by
  induction keys generalizing s with
  | nil => exact .inl ⟨Nat.le_refl _,fun _ => rfl,Nat.le_refl _⟩
  | cons a tail ih =>
    let q := (motion w).step s a
    obtain ⟨time,on,edge⟩ := head w s a tail clock live
    have first : (Good q.body ∧ Kept s.body q.body) ∨
        ∃ k, a = .press k ∧ restart w s (press w s k).body k ∧ Fresh (press w s k).body := by
      rcases edge with ⟨same,_⟩|⟨k,rfl,changed⟩
      · change q.body = s.body at same
        rw [same];exact .inl ⟨good,Nat.le_refl _,fun _ => rfl,Nat.le_refl _⟩
      · obtain ⟨valid,⟨kept,_⟩|clear⟩ := tap w s k good changed on
        · exact .inl ⟨valid,kept⟩
        · exact .inr ⟨k,rfl,clear⟩
    rcases first with ⟨valid,count,timer,le⟩|⟨k,rfl,clear⟩
    · rw [List.foldl_cons] at clock live ⊢
      rcases ih q valid (clock.trans time.symm) live with ⟨more,keep,next⟩|⟨pre,k,rest,eq,clear⟩
      · exact .inl ⟨Nat.le_trans count more,
          fun h => (keep (Nat.le_trans h count)).trans (timer h),Nat.le_trans next le⟩
      · exact .inr ⟨a::pre,k,rest,by rw [eq];rfl,clear⟩
    · exact .inr ⟨[],k,tail,rfl,clear⟩

variable {w : World} {root : State} {highest : Highest} {table : Table}

def Marked (table : Table) (s : State) :=
  ∀ lane : Lane, lane.fits s.body → has (table s.target lane) s.body.turns

-- No subset relation between entire bitmaps is needed. Keep the chosen
-- lane along the path, even when a real free state spends its last reset.
-- On a restart all three inverse lanes read *only* the free zero bit.
private theorem prior {s q : State} {k : Key}
    (hist : signed s.body.low ≤ highest s.target) (change : Transfer w s k q.body)
    (join : ∀ lane, table s.target lane ||| pull highest s q (table q.target) lane k =
      table s.target lane) (marked : Marked table q) : Marked table s := by
  intro lane ok
  rw [← join lane]
  apply (union_bit ..).mpr;right
  rcases change.2 with ⟨stay,count⟩|⟨reset,clear⟩
  · have yes := marked lane (stay.fits ok)
    cases k with
    | hold => exact False.elim count
    | left | right =>
      simp only [advance] at count
      rw [count] at yes
      rw [pull,shift_bit];exact .inl yes
    | cw | half | ccw =>
      simp only [advance] at count
      rw [pull,turn_bit,← count];exact yes
    | drop | soft =>
      simp only [advance] at count
      rw [count] at yes;exact yes
  · have zero := marked .free trivial
    rw [clear.2] at zero
    cases k <;> simp only [restart] at reset <;> try contradiction
    case hold => rw [pull,reset_bit];exact zero
    all_goals
      have low : lower highest s q.body :=
        ⟨reset.2.1,Int.lt_of_lt_of_le reset.2.2 hist⟩
      rw [pull,shift_bit];exact .inr ⟨decide_eq_true low,zero⟩

private theorem propagate (closed : Closed w root highest table) (bound : Bounds w root highest)
    (s : State) (l : List Action) (good : Good s.body)
    (reach : AtCut w root s) (clock : (l.foldl (motion w).step s).now = s.now)
    (live : (l.foldl (motion w).step s).done = false)
    (bit : Good (l.foldl (motion w).step s).body →
      excess (l.foldl (motion w).step s).body ≤ excess s.body → Marked table (l.foldl (motion w).step s)) :
    Marked table s := by
  induction l generalizing s with
  | nil => exact bit good (Nat.le_refl _)
  | cons a tail ih =>
    let q := (motion w).step s a
    obtain ⟨time,on,edge⟩ := head w s a tail clock live
    have next : AtCut w root q := by
      obtain ⟨date,pre,prior⟩ := reach
      exact ⟨time.trans date,pre ++ [a],by rw [List.foldl_append,prior];rfl⟩
    have found (valid : Good q.body) (le : excess q.body ≤ excess s.body) :=
      ih q valid next (clock.trans time.symm) live (fun h l => bit h (Nat.le_trans l le))
    rcases edge with ⟨body,held⟩|⟨k,rfl,changed⟩
    · change q.body = s.body at body
      change q.held = s.held at held
      simpa only [Marked,State.target,body,held] using found (by rwa [body]) (by rw [body];omega)
    · have current : s.done = false := by
        cases done : s.done
        · rfl
        · exact False.elim (changed (by simp [motion,Motion.step,press,done]))
      have change := tap w s k good changed on
      exact prior (bound s reach current) change (closed s k reach changed on) (found change.1 change.bound)

theorem backwards (closed : Closed w root highest table) (bound : Bounds w root highest)
    (good : Good root.body) (s : State) (reach : AtCut w root s)
    (live : s.done = false)
    (accepted : Good s.body → excess s.body ≤ excess root.body → Marked table s) : Marked table root := by
  obtain ⟨clock,l,rfl⟩ := reach
  exact propagate closed bound root l good ⟨rfl,[],rfl⟩ clock live accepted

-- The only button that can end a live first piece is an enabled hard
-- drop. A disabled wait cannot hide a different natural lock here.
private theorem manual (w : World) (s : State) (a : Action) (on : s.done = false)
    (time : ((motion w).step s a).now = s.now) (locked : ((motion w).step s a).locked) :
    s.safe.val = 0 ∧ (motion w).step s a = lock w s := by
  have un : s.locked = false := by cases h : s.locked <;> simp [State.done,h] at on ⊢
  cases a with
  | wait d =>
    change (gravity w s d).locked = true at locked
    rw [idle _ _ _ time,un] at locked;cases locked
  | release k => cases k <;> simp [motion,Motion.step,on,un] at locked
  | press k =>
    have gate := (Timed.press_safety w s on k).2 locked
    refine ⟨gate,?_⟩
    cases k with
    | drop => simp [motion,Motion.step,press,on,gate]
    | _ =>
      simp only [motion,Motion.step,press,on,Bool.false_eq_true,if_false,rotate,shift,swap] at locked
      all_goals repeat' split at locked
      all_goals simp [un] at locked

def HardExit (w : World) (z : Target) (s : State) :=
  ∃ last, AtCut w s last ∧ last.done = false ∧ last.safe.val = 0 ∧
    (lock w last).target.key = z.key

private theorem hard_exit (w : World) (z : Target) (s : State) (keys : List Action)
    (on : s.done = false) (clock : (keys.foldl (motion w).step s).now = s.now)
    (locked : (keys.foldl (motion w).step s).locked = true)
    (key : (keys.foldl (motion w).step s).target.key = z.key) : HardExit w z s := by
  induction keys generalizing s with
  | nil => simp only [List.foldl_nil] at locked; simp [State.done,locked] at on
  | cons a tail ih =>
    have first := clock_head w s a tail clock
    rw [List.foldl_cons] at clock locked key
    cases active : ((motion w).step s a).done with
    | false =>
      obtain ⟨last,⟨time,path,exec⟩,ok⟩ := ih _ active (clock.trans first.symm) locked key
      exact ⟨last,⟨time.trans first,a::path,exec⟩,ok⟩
    | true =>
      rw [stopped w _ tail active] at locked key
      obtain ⟨gate,same⟩ := manual w s a on first locked
      exact ⟨s,⟨rfl,[],rfl⟩,on,gate,by rw [← same];exact key⟩

-- The numeric travel envelope may add other seeds. A natural lock only
-- scores its own key. A live exit needs an actual same-cut hard drop;
-- excess can survive in the spent lane only after a possible new low.
def Departure (w : World) (highest : Highest) (z : Target) (s : State) (lane : Lane) :=
  let q := gravity w s 0
  (q.locked = true ∧ q.target.key = z.key) ∨
  (q.done = false ∧ HardExit w z q ∧
    (Lane.spent.fits s.body → grounded w.board s.body.pose = false) ∧
    ∀ c, contact w s = some c → (lane = .free ∧ s.body.resets.val < 15) ∨
      (lane ≠ .expiring ∧ lower highest s c))

theorem departure (s : State) (good : Good s.body) (on : s.done = false)
    (aligned : s.now.val%5 = 0) (legal : legalCut s 0) (hist : signed s.body.low ≤ highest s.target)
    (z : Target) (tail : List Action)
    (exit : score z (tail.foldl (motion w).step (gravity w s 0)) = some (endTick s 0))
    (lane : Lane) (fits : lane.fits s.body) : Departure w highest z s lane := by
  let q := gravity w s 0
  change score z (tail.foldl (motion w).step q) = some _ at exit
  unfold score at exit
  split at exit
  · rename_i result
    obtain ⟨locked,key⟩ := (Bool.and_eq_true ..).mp result
    have eq := of_decide_eq_true key
    have clock : (tail.foldl (motion w).step q).now = q.now :=
      Fin.ext ((Option.some.inj exit).trans (gravity_clock w s 0 on legal).symm)
    unfold Departure;dsimp only
    cases active : q.done with
    | true =>
      rw [stopped w q tail active] at eq locked
      exact .inl ⟨locked,eq⟩
    | false =>
      have live : q.locked = false := by cases h : q.locked <;> simp [State.done,h] at active ⊢
      refine .inr ⟨rfl,hard_exit w z q tail active clock locked eq,?_,?_⟩
      · intro spent
        cases ground : grounded w.board s.body.pose
        · rfl
        · have hit := grounded_spent s good aligned on legal spent ground
          exact False.elim (Bool.false_ne_true (live.symm.trans hit))
      · intro c hit
        have facts := live_contact s good aligned on legal hit live
        have notExp : lane ≠ .expiring := by rintro rfl;exact facts.1 fits
        by_cases high : 15 ≤ s.body.resets.val
        · obtain ⟨below,low⟩ := facts.2 high
          exact .inr ⟨notExp,below,Int.lt_of_lt_of_le low hist⟩
        · left
          cases lane with
          | free => exact ⟨rfl,by omega⟩
          | spent => exact False.elim (high fits)
          | expiring => contradiction
  · cases exit

private theorem repeat_clock (w : World) (s : State) (xs : List Bool) :
    ((xs.map fun b => Action.press (horizontal b)).foldl (motion w).step s).now = s.now := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih];exact press_clock ..

def allows (table : Table) (s : State) :=
  (table s.target (select s.body) &&& ((1 : Mask) <<< s.body.turns.val)) ≠ 0

private theorem Marked.allows {s : State} (h : Marked table s) : allows table s := by
  have yes := h _ (selected _)
  intro no
  have empty := congrArg (fun m : Mask => m.getLsb s.body.turns.val) no
  unfold has at yes
  simp [BitVec.getLsb_and,BitVec.getLsb_shiftLeft,yes,s.body.turns.isLt,
    show (1 : Mask).getLsb 0 = true by decide] at empty

-- A raw controller trace can generate DAS/ARR shifts on the wait. They
-- run before gravity, hence belong to the same closure as manual taps.
theorem one_wait (p : Game) (z : Target) (keys tail : List Action) (extra : Nat)
    (closed : Closed w p.1 highest table) (bound : Bounds w p.1 highest)
    (seed : ∀ s, AtCut w p.1 s → s.done = false → Good s.body →
      (s.body.resets.val < 15 → has (unspent extra) s.body.turns) → ∀ lane : Lane,
      lane.fits s.body → Departure w highest z s lane → has (table s.target lane) s.body.turns)
    (start : Good p.1.body) (allowance : excess p.1.body ≤ extra) (aligned : p.1.now.val%5 = 0)
    (same : (after w p keys).1.now = p.1.now) (legal : legalCut p.1 0)
    (run : Run w p z (keys ++ .wait 0 :: tail) (endTick p.1 0)) :
    allows table p.1 := by
  let d : Fin 10 := 0
  let r := repeatController w
  let q := after w p keys
  let shifts := (r.tick q.1 q.2 d).2
  let taps := shifts.map fun b => Action.press (horizontal b)
  let s := taps.foldl (motion w).step q.1
  have time : s.now = p.1.now := (repeat_clock w q.1 shifts).trans same
  have reach : AtCut w p.1 s := by
    refine ⟨time,normalize (motion w) r p keys ++ taps,?_⟩
    rw [List.foldl_append,normalize_exact];rfl
  let rest := normalize (motion w) r (raw (motion w) r q (.wait d)) tail
  have exit : score z (rest.foldl (motion w).step (gravity w s d)) = some (endTick p.1 d) := by
    unfold Run Executes at run
    rw [List.foldl_append] at run
    change score z (((Action.wait d :: tail).foldl (raw (motion w) r) q).1) = _ at run
    rw [← normalize_exact,normalize,expand,List.append_assoc,List.foldl_append] at run
    exact run
  have live : s.done = false := by
    cases done : s.done
    · rfl
    · rw [show gravity w s d = s by simp [gravity,done],stopped w s rest done] at exit
      unfold score at exit
      split at exit
      · have e : s.now.val = endTick p.1 d := Option.some.inj exit
        rw [time] at e
        have := endTick_later p.1 d
        omega
      · cases exit
  apply Marked.allows
  apply backwards closed bound start s reach live
  intro good le lane fits
  apply seed s reach live good (unspent_bit _ extra (Nat.le_trans le allowance)) lane fits
  have tick : endTick s d = endTick p.1 d := by simp only [endTick,time]
  have cut : legalCut s d := by simpa only [legalCut,tick,time] using legal
  rw [← tick] at exit
  exact departure s good live (by rwa [time]) cut (bound s reach live) z rest exit lane fits

end FirstLock.TurnMask
