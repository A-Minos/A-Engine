import Natural

/- FreeFlight::advance stores the two height fields only. The source and
   destination columns, counters, Hold and safety countdown can all differ.
   Stop before touching the floor: on contact, neither the final probe nor
   the decision to lock would be independent of those fields. -/
namespace FirstLock.SharedFall
open Scalar Dominance TurnTravel Timed

variable {w : World} {a b : Body}

def reuse (b : Body) (r : Coord) (y : Scalar) : Body :=
  if r = b.pose.y then {b with y}
  else {b with pose:={b.pose with y:=r}, y, low:=r, turns:=0, resets:=0, spin:=.plain}

private theorem join (b : Body) (r t : Coord) (y z : Scalar)
    (first : signed r ≤ signed b.pose.y) (later : signed t ≤ signed r) :
    reuse (reuse b r y) t z = reuse b t z := by
  by_cases same : r = b.pose.y
  · simp only [reuse,same,if_true]
  have diff : t ≠ b.pose.y := by
    intro eq;rw [eq] at later
    apply same
    exact (restore_coord r).symm.trans ((congrArg coord (Int.le_antisymm first later)).trans (restore_coord _))
  simp only [reuse,same,diff,if_false];split
  · subst t;rfl
  · rfl

-- A regular height identifies its row within the piece's coordinate system.
private theorem same_row (ha : Active w a) (hb : Active w b)
    (k : a.pose.piece = b.pose.piece) (y : a.y = b.y) : a.pose.y = b.pose.y := by
  have r := (Window.cell ha.good).2.1
  rw [y,(Window.cell hb.good).2.1] at r
  simp only [Pose.row,k] at r
  have eq : signed a.pose.y = signed b.pose.y := by omega
  exact (restore_coord _).symm.trans ((congrArg coord eq).trans (restore_coord _))

private theorem probe (h : Active w b) (air : grounded w.board b.pose = false)
    (d : Scalar) (pos : 0 < d) (small : d ≤ 1) :
    ∃ c, fallStep w b d = some c ∧ Active w (erased b c) ∧
      c.y = advanceY b.y d ∧ c.pose = b.pose.project c.y ∧
      (c.pose = b.pose ∨ (c.pose = b.pose.move 0 (-1) ∧ signed c.pose.y = signed b.pose.y-1)) ∧
      (b.low = b.pose.y → erased b c = reuse b c.pose.y c.y) := by
  obtain ⟨c,hit,ok,spin,whereTo⟩ := clear_step h air d pos small
  have shape : c.y = advanceY b.y d ∧ c.pose = b.pose.project c.y ∧ c.total = b.total := by
    have compute (p : Pose) (y : Scalar) (ok : Bool)
        (e : Option.map (fun x : Pose × Scalar => b.recordFall x.1 x.2)
          (if ok then none else some (p,y)) = some c) :
        c.y = y ∧ c.pose = p ∧ c.total = b.total := by
      cases ok
      · change some (b.recordFall p y) = some c at e
        have eq := Option.some.inj e
        rw [←eq];unfold Body.recordFall;split <;> exact ⟨rfl,rfl,rfl⟩
      · cases e
    simp only [fallStep,fallMotion] at hit
    have calcStep := compute _ _ _ hit
    exact ⟨calcStep.1,by rw [calcStep.1];exact calcStep.2.1,calcStep.2.2⟩
  have loc : c.pose = b.pose ∨ (c.pose = b.pose.move 0 (-1) ∧ signed c.pose.y = signed b.pose.y-1) := by
    rcases whereTo with ⟨_,s⟩|⟨s,_⟩
    · exact .inl s
    · have row := (row_below b.pose (clear_y _ _ h.1).1).1
      apply Or.inr;refine ⟨s,?_⟩;rw [s]
      change b.pose.piece.origin - signed (b.pose.move 0 (-1)).y = b.pose.row + 1 at row
      unfold Pose.row at row;omega
  refine ⟨c,hit,by unfold erased;split <;> exact ok,shape.1,shape.2.1,loc,?_⟩
  intro lowest
  obtain ⟨timer,decision⟩ := Natural.Power.record ok hit
  have total := shape.2.2
  rcases loc with same|⟨below,drop⟩
  · have stay := decision.resolve_left (by rw [same,lowest];omega)
    obtain ⟨_,low,turns,resets⟩ := stay
    rw [erased,if_pos (by simp [same]),reuse,if_pos (by rw [same])]
    exact Body.mk.injEq .. |>.mpr ⟨same,rfl,low,spin,resets,turns,total,timer⟩
  · have changed : c.pose.y ≠ b.pose.y := by intro eq;rw [eq] at drop;omega
    have crossed := decision.resolve_right (by rw [lowest];omega)
    obtain ⟨_,low,turns,resets⟩ := crossed
    rw [erased,if_neg (by simp [changed]),reuse,if_neg changed]
    have coord : c.pose = {b.pose with y:=c.pose.y} := by
      rw [below];simp only [Pose.move,Pose.make,Int.add_zero,restore_coord]
    exact Body.mk.injEq .. |>.mpr ⟨coord,rfl,low,rfl,resets,turns,total,timer⟩

private theorem more (w : World) (p : Pose) (n : Nat) : clearance w n p ≤ clearance w (n+1) p := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [clearance,clearance];split
    · exact Nat.le_refl _
    · exact Nat.succ_le_succ (ih _)

private def Fits (w : World) (b : Body) (r : Coord) :=
  signed b.pose.y - signed r < (clearance w 41 b.pose : Int)

private theorem headroom {r : Coord} (fit : Fits w b r) (down : signed r ≤ signed b.pose.y) :
    grounded w.board b.pose = false := by
  unfold Fits at fit;rw [clearance] at fit;split at fit
  · omega
  · exact (Bool.not_eq_true ..).mp ‹_›

private theorem spare {r : Coord} (fit : Fits w b r) (air : grounded w.board b.pose = false)
    {c : Body} (place : c.pose = b.pose ∨
      (c.pose = b.pose.move 0 (-1) ∧ signed c.pose.y = signed b.pose.y-1)) :
    Fits w (erased b c) r := by
  have p : (erased b c).pose = c.pose := by unfold erased;split <;> rfl
  unfold Fits;rw [p]
  rcases place with same|⟨below,drop⟩
  · rw [same];exact fit
  · have long : clearance w 40 (b.pose.move 0 (-1)) ≤ clearance w 41 (b.pose.move 0 (-1)) :=
      more w _ 40
    unfold Fits at fit;rw [clearance,if_neg (by simp [air])] at fit
    rw [drop,below];omega

private theorem stay (s : State) (h : Active w s.body) (g : grounded w.board s.body.pose)
    (dt : Scalar) (n : Nat) (d : Scalar) : (descend w dt false (n+1) d s).body.pose = s.body.pose := by
  rw [descend]
  split
  · rfl
  · let b := {s.body with locking:=s.body.locking+dt}
    have slamHere : slam w 41 b = b := by rw [slam,Dominance.supported _ b h.good g 1]
    dsimp only
    rw [Dominance.supported _ _ h.good g]
    dsimp only
    change (if _ then lock w {s with body:=b} else {s with body:=b}).body.pose = _
    split
    · rw [lock];change (slam w 41 b).pose = _;rw [slamHere]
    · rfl

-- Run a second column against the first column's actual airborne result.
-- A fractional last step can stay in its original row. In that case
-- its local counters, Spin and safety state must come from the receiver.
private theorem transfer (s : State) (valid : Active w s.body) (dt : Scalar)
    (fuel : Nat) (d : Scalar) :
    let q := descend w dt false fuel d s
    grounded w.board q.body.pose = false →
    signed q.body.pose.y ≤ signed s.body.pose.y ∧
    ∀ u, Active w u.body → u.body.low = u.body.pose.y →
      u.body.pose.piece = s.body.pose.piece → u.body.y = s.body.y →
      Fits w u.body q.body.pose.y →
      descend w dt false fuel d u = {u with body:=reuse u.body q.body.pose.y q.body.y} := by
  have endHere (x : State) (active : Active w x.body) :
      signed x.body.pose.y ≤ signed x.body.pose.y ∧
      ∀ u : State, Active w u.body → u.body.low = u.body.pose.y →
        u.body.pose.piece = x.body.pose.piece → u.body.y = x.body.y →
        Fits w u.body x.body.pose.y →
        u = {u with body:=reuse u.body x.body.pose.y x.body.y} := by
    refine ⟨Int.le_refl _,?_⟩
    intro u hu _ piece raw _
    rw [← same_row hu active piece raw,←raw,reuse,if_pos rfl]
  induction fuel generalizing s d with
  | zero => exact fun _ => endHere s valid
  | succ n ih =>
    dsimp only
    by_cases stop : d ≤ 0
    · simp only [descend,if_pos stop]
      exact fun _ => endHere s valid
    cases air : grounded w.board s.body.pose with
    | true =>
      intro off
      rw [stay s valid air,air] at off
      contradiction
    | false =>
      let step := if d < 1 then d else (1:Scalar)
      have size : 0 < step ∧ step ≤ 1 := by
        dsimp only [step];split
        · exact ⟨Int.lt_of_not_ge stop,Int.le_of_lt ‹_›⟩
        · exact ⟨by decide,Int.le_refl _⟩
      obtain ⟨c,hit,good,cy,cp,place,_⟩ := probe valid air step size.1 size.2
      let next := {s with body:=erased s.body c}
      have key : next.body.pose = c.pose ∧ next.body.y = c.y := by
        simp only [next,erased];split <;> exact ⟨rfl,rfl⟩
      let q := descend w dt false n (d-step) next
      intro off
      simp only [descend,if_neg stop,hit] at off ⊢
      change grounded w.board q.body.pose = false at off
      obtain ⟨le,rest⟩ := ih next good (d-step) off
      have down : signed q.body.pose.y ≤ signed s.body.pose.y := by
        change signed q.body.pose.y ≤ signed next.body.pose.y at le
        rw [key.1] at le
        rcases place with same|⟨_,below⟩
        · rwa [same] at le
        · omega
      refine ⟨down,?_⟩
      intro u hu low piece raw fit
      have r := same_row hu valid piece raw
      have free := headroom fit (by rw [r];exact down)
      obtain ⟨b,hb,active,by',bp,whereTo,stored⟩ := probe hu free step size.1 size.2
      let v := {u with body:=erased u.body b}
      have ids : v.body.pose = b.pose ∧ v.body.y = b.y := by
        simp only [v,erased];split <;> exact ⟨rfl,rfl⟩
      have equal : b.y = c.y := by rw [by',raw,cy]
      have same : v.body.pose.piece = next.body.pose.piece := by
        rw [ids.1,key.1,bp,cp];exact piece
      have base : v.body.low = v.body.pose.y := by
        rw [ids.1];change (erased u.body b).low = _
        rw [stored low,reuse];split
        · rename_i eq;exact low.trans eq.symm
        · rfl
      have raw' : v.body.y = next.body.y := by rw [ids.2,key.2,equal]
      have x := rest v active base same raw' (spare fit free whereTo)
      have crossed : signed b.pose.y ≤ signed u.body.pose.y := by
        rcases whereTo with same|⟨_,below⟩
        · rw [same];exact Int.le_refl _
        · omega
      have last : signed q.body.pose.y ≤ signed b.pose.y := by
        rw [←ids.1,same_row active good same raw'];exact le
      simp only [hb]
      change descend w dt false n (d-step) v = {u with body:=reuse u.body q.body.pose.y q.body.y}
      rw [x]
      change {u with body:=reuse (erased u.body b) q.body.pose.y q.body.y} = _
      rw [stored low,join _ _ _ _ _ crossed last]

private def launch (s : State) (cut : Fin 10) : State :=
  {s with now:=Fin.ofNat' (endTick s cut) (by decide),safe:=cap 7 (s.safe.val-1)}

private def finish (s : State) (cut : Fin 10) (v : State) : State :=
  if endTick s cut % 50 == 0 && endTick s cut / 50 > 7200 then
    {v with gravity:=s.gravity + increment}
  else v

private theorem unforced (s : State) (cut : Fin 10) (on : s.done = false)
    (legal : legalCut s cut) (air : grounded w.board s.body.pose = false) :
    gravity w s cut = finish s cut (descend w (duration s cut) false 41
      (fallDistance w s (duration s cut) false) (launch s cut)) := by
  simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,
    air,Bool.and_false,finish,launch]

-- The free-flight key omits the hold flag, pose orientation, last verdict,
-- timers, and counters. The frame increment still belongs to the cut.
theorem advance {s u : State} (cut : Fin 10)
    (first : s.done = false) (second : u.done = false) (legal : legalCut s cut)
    (active : Active w s.body) (live : Active w u.body)
    (clock : u.now = s.now) (rate : u.gravity = s.gravity) (soft : u.soft = s.soft)
    (piece : u.body.pose.piece = s.body.pose.piece) (raw : u.body.y = s.body.y)
    (slow : s.body.turns.val ≤ 30) (slow' : u.body.turns.val ≤ 30)
    (low : u.body.low = u.body.pose.y) (air : grounded w.board s.body.pose = false)
    (off : grounded w.board (gravity w s cut).body.pose = false)
    (gap : signed u.body.pose.y - signed (gravity w s cut).body.pose.y <
      (clearance w 41 u.body.pose : Int)) :
    let q := (gravity w s cut).body
    gravity w u cut = {(finish u cut (launch u cut)) with body:=reuse u.body q.pose.y q.y} := by
  let dt := duration s cut
  let d := fallDistance w s dt false
  let a := descend w dt false 41 d (launch s cut)
  have body : (gravity w s cut).body = a.body := by
    rw [unforced _ _ first legal air];unfold finish;split <;> rfl
  dsimp only
  rw [body] at off gap ⊢
  have le := transfer (launch s cut) active dt 41 d off
  have down : signed a.body.pose.y ≤ signed u.body.pose.y := by
    rw [same_row live active piece raw];exact le.1
  have fit : Fits w u.body a.body.pose.y := gap
  have next : legalCut u cut := by simpa only [legalCut,endTick,clock] using legal
  have span : duration u cut = dt := by simp only [dt,duration,endTick,clock]
  have distance : fallDistance w u dt false = d := by
    simp only [d,fallDistance,rate,soft,Nat.sub_eq_zero_of_le slow,Nat.sub_eq_zero_of_le slow']
  rw [unforced _ _ second next (headroom fit down),span,distance,
    le.2 (launch u cut) live low piece raw fit]
  unfold finish;split <;> rfl

end FirstLock.SharedFall
