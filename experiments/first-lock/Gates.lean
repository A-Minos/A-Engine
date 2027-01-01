import Pressure

/- Each price supplies a *lower* bound on turns and an *upper* bound on
   the historic low, shared by all physical approaches to that pose. A
   missing pose costs 51; real turns and lock resets saturate at 50 and
   15 in the evidence. Both bounds are checked along every incoming edge. -/
namespace FirstLock.Pressure
open Spatial Scalar

structure Price where
  low : Int
  turns : Nat
  deriving BEq, Repr

abbrev Labels := Pose → Price

def Price.fits (v : Price) (b : Body) := v.turns ≤ 50 ∧ signed b.low ≤ v.low ∧
  v.turns ≤ b.turns.val ∧ min 15 v.turns ≤ b.resets.val

instance (v : Price) (b : Body) : Decidable (v.fits b) := by unfold Price.fits;infer_instance

def Good (f : Labels) (b : Body) := (f b.pose).fits b

def Price.accepts (a v : Price) := decide (a.turns ≤ v.turns ∧ v.low ≤ a.low)

def Price.lower (v : Price) (p : Pose) : Price :=
  if signed p.y < v.low then ⟨signed p.y,0⟩ else v

def Price.turn (v : Price) : Price := {v with turns := min 50 (v.turns+1)}

-- A positive segment can pass an entire gate before stopping. Check
-- every possible endpoint from its departure price, not just a path
-- obtained by splitting at intermediate rows.
def path (w : World) (f : Labels) : Nat → Price → Pose → Bool
  | 0, v, p => (f p).accepts v
  | n+1, v, p => (f p).accepts v &&
      if grounded w.board p then true else
      (f p).accepts (v.lower p) && path w f n (v.lower (p.move 0 (-1))) (p.move 0 (-1))

def gate (w : World) (v : Price) (p : Pose) :=
  !grounded w.board p && grounded w.board (p.move 0 (-1)) &&
  decide (v.low ≤ signed (p.move 0 (-1)).y ∧ 50 ≤ v.turns)

def lateral (w : World) (f : Labels) (p : Pose) (dx : Int) :=
  let q := p.move dx 0
  blocked w.board q || path w f 41 (f p) q

-- The same cells can still be reachable as a Mini when the last kick
-- for Full starts behind a forced gate. Charge the spin to that source.
def Tagged (w : World) (zs : List Signature) (p : Pose) (spin : Spin) :=
  spin = .plain ∨ (bottom w ⟨p,spin,true⟩).key ∈ zs

instance (w : World) (zs : List Signature) (p : Pose) (spin : Spin) :
    Decidable (Tagged w zs p spin) := by unfold Tagged; infer_instance

-- A zero turn would grant a spin without any successful rotation.
def rotations : List Rotation := [1,2,3]

def angular (w : World) (f : Labels) (zs : List Signature) (p : Pose) (r : Rotation) :=
  match turn w.board p r with
  | none => true
  | some (q,i) => (f q).accepts (f p).turn && decide (Tagged w zs q (verdict w.board q i))

def paid (w : World) (f : Labels) (zs : List Signature) (q : Target) :=
  let v := f q.pose
  if v.turns > 50 then true else
    decide (q.spin = .plain → (bottom w q).key ∈ zs) &&
    lateral w f q.pose (-1) && lateral w f q.pose 1 &&
    rotations.all (angular w f zs q.pose) &&
    if gate w v q.pose then decide ((Target.mk (q.pose.move 0 (-1)) .plain q.held).key ∈ zs)
    else path w f 41 v q.pose

def Priced (w : World) (xs : Rows Target) (f : Labels) (zs : List Signature) :=
  xs.states.data.all (paid w f zs)

variable {w : World} {f : Labels} {xs : Rows Target} {ys zs : List Signature}

private theorem admits (a v : Price) (b : Body) (fromRow : v.fits b) (pass : a.accepts v) :
    a.fits b := by
  have := of_decide_eq_true pass
  unfold Price.fits at *;omega

private theorem progress (w : World) (v : Price) (b c : Body) (d : Scalar)
    (before : v.fits b) (ok : fallStep w b d = some c) (h : Interior c) :
    (v.lower c.pose).fits c := by
  obtain ⟨low,same⟩ := record w b c d ok h
  unfold Price.lower
  split
  · exact ⟨Nat.zero_le _,low,Nat.zero_le _,Nat.zero_le _⟩
  · next hold =>
    obtain ⟨e1,e2,e3⟩ := same (by have := before.2.1;omega)
    unfold Price.fits; rw [e1,e2,e3];exact before

private theorem first (n : Nat) (v : Price) (b : Body)
    (atStart : v.fits b) (pass : path w f n v b.pose) : Good f b := by
  apply admits _ v b atStart
  cases n with
  | zero => exact pass
  | succ => exact ((Bool.and_eq_true ..).mp pass).1

private theorem shorter (n : Nat) (v : Price) (p : Pose) (pass : path w f (n+1) v p) :
    path w f n v p := by
  induction n generalizing v p with
  | zero => exact ((Bool.and_eq_true ..).mp pass).1
  | succ n ih =>
    obtain ⟨a,h⟩ := (Bool.and_eq_true ..).mp pass
    rw [path,Bool.and_eq_true]; refine ⟨a,?_⟩
    split at h <;> rename_i hg
    · rw [if_pos hg]
    · rw [if_neg hg,Bool.and_eq_true]
      obtain ⟨x,y⟩ := (Bool.and_eq_true ..).mp h
      exact ⟨x, ih _ _ y⟩

private theorem flow (n : Nat) (p q : Pose) (v : Price) (height : -3 ≤ signed p.y)
    (pass : path w f (n+1) v p) (air : grounded w.board p = false)
    (move : q = p ∨ q = p.move 0 (-1)) : path w f n (v.lower q) q := by
  rw [path,if_neg (by simp [air])] at pass
  obtain ⟨row,below⟩ := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp pass).2
  rcases move with rfl|rfl
  · have yy := (row_below _ height).1
    have shifted : signed (q.move 0 (-1)).y < signed q.y := by
      change q.piece.origin-signed (q.move 0 (-1)).y = q.piece.origin-signed q.y+1 at yy
      omega
    have reset (z : Pose) (le : signed z.y ≤ signed q.y) : (v.lower q).lower z = v.lower z := by
      unfold Price.lower;split
      · next old =>
        simp only [show signed z.y < v.low by omega,if_true]
        split
        · rfl
        · next h => rw [show signed z.y = signed q.y by omega]
      · rfl
    apply shorter n _ _
    rw [path,if_neg (by simp [air]),reset _ (Int.le_refl _),reset _ (Int.le_of_lt shifted)]
    exact (Bool.and_eq_true ..).mpr ⟨row,(Bool.and_eq_true ..).mpr ⟨row,below⟩⟩
  · exact below

private theorem slammed (closed : Closed w xs ys) (n : Nat) (v : Price) (b : Body) (held : Bool)
    (live : Live xs b held) (plain : b.spin = .plain) (bound : v.fits b)
    (pass : path w f n v b.pose) : Good f (slam w n b) ∧ (slam w n b).spin = .plain := by
  induction n generalizing b v with
  | zero => exact ⟨first 0 v b bound pass,plain⟩
  | succ n ih =>
    rw [slam]
    have floor := (closed _ live.2).1
    cases e : grounded w.board b.pose with
    | true =>
      rw [grounded_stop w b live.1 e]
      exact ⟨first (n+1) v b bound pass,plain⟩
    | false =>
      obtain ⟨c,fall,pos,h⟩ := full w b live.1 floor e
      have sp := (interior_fall w b c live.1 floor _ (by decide) (by decide) fall).2.1.trans plain
      have member := (closed _ live.2).2.1 .soft
      simp only [Spatial.edge,e,Bool.false_eq_true,if_false] at member
      rw [fall]
      exact ih _ c ⟨h,by rw [pos,sp];exact member⟩ sp (progress w v b c 1 bound fall h)
        (flow n b.pose c.pose v floor pass e (.inr pos))

def Account (w : World) (f : Labels) (zs : List Signature) (s : State) :=
  if s.locked then s.target.key ∈ zs else
    s.held = true ∧ Good f s.body ∧ Tagged w zs s.body.pose s.body.spin

private theorem row_facts (pay : Priced w xs f zs) (b : Body) (held : Bool)
    (live : Live xs b held) (good : Good f b) :
    (b.spin = .plain → (bottom w ⟨b.pose,b.spin,held⟩).key ∈ zs) ∧
    lateral w f b.pose (-1) ∧ lateral w f b.pose 1 ∧
    (∀ r ∈ rotations, angular w f zs b.pose r) ∧
    (if gate w (f b.pose) b.pose then (Target.mk (b.pose.move 0 (-1)) .plain held).key ∈ zs
      else path w f 41 (f b.pose) b.pose = true) := by
  have recd := List.all_eq_true.mp pay _ (xs.member _ live.2)
  have used := good.1
  simp only [paid,show ¬(f b.pose).turns > 50 by omega,if_false,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at recd
  refine ⟨recd.1.1.1.1,recd.1.1.1.2,recd.1.1.2,recd.1.2,?_⟩
  split <;> rename_i hg
  · have bit := recd.2;rw [if_pos hg] at bit;exact of_decide_eq_true bit
  · have bit := recd.2;rw [if_neg hg] at bit;exact bit

private theorem paid_lock (closed : Closed w xs ys) (pay : Priced w xs f zs)
    (s : State) (live : Live xs s.body s.held) (held : s.held = true) (good : Good f s.body)
    (tag : Tagged w zs s.body.pose s.body.spin) : Account w f zs (lock w s) := by
  have paid := (row_facts pay s.body s.held live good).1
  obtain ⟨_,pos,sp,_⟩ := slide closed 41 s.body s.body.spin s.held live.1 live.2
  change (Target.mk (slam w 41 s.body).pose (slam w 41 s.body).spin s.held).key ∈ zs
  rw [pos,sp]
  rcases tag with plain|special
  · exact paid plain
  · rw [held];exact special

private theorem side_price (closed : Closed w xs ys) (s : State) (live : Live xs s.body s.held)
    (dx : Int) (chosen : xs.has (side w s.target dx))
    (bound : Good f s.body) (tag : Tagged w zs s.body.pose s.body.spin)
    (possible : lateral w f s.body.pose dx) :
    let b := (shift w s dx).body
    Good f b ∧ Tagged w zs b.pose b.spin := by
  let p := s.body.pose.move dx 0
  let b : Body := {s.body.moved with pose:=p, spin:=.plain}
  simp only [shift]
  split
  · exact ⟨bound,tag⟩
  · rename_i ok
    simp only [lateral, Bool.or_eq_true,ok,false_or] at possible
    simp only [side,State.target,ok,if_false] at chosen
    have label : (f s.body.pose).fits b := by
      unfold Good Price.fits at bound
      simp only [Price.fits,b,Body.moved,cap];omega
    have air : Interior b := by
      simp only [b,p,Body.moved,Interior,row_side];exact live.1
    let z := if w.instant s then slam w 41 b else b
    have move : Good f z ∧ z.spin = .plain := by
      dsimp only [z];split
      · exact slammed closed 41 _ b s.held ⟨air,chosen⟩ rfl label possible
      · exact ⟨first _ _ _ label possible,rfl⟩
    change Good f z.resetDelay ∧ Tagged w zs z.resetDelay.pose z.resetDelay.spin
    unfold Body.resetDelay;split <;> exact ⟨move.1,Or.inl move.2⟩

private theorem after_turn (w : World) (s : State) (r : Rotation) (inside : Interior s.body)
    (good : Good f s.body)
    (tag : Tagged w zs s.body.pose s.body.spin) (ok : angular w f zs s.body.pose r) :
    let b := (rotate w s r).body
    Good f b ∧ Tagged w zs b.pose b.spin := by
  simp only [rotate,inside.kick]
  cases e : turn w.board s.body.pose r with
  | none => exact ⟨good,tag⟩
  | some val =>
    obtain ⟨q,i⟩ := val
    simp only [angular,e] at ok
    have h : (f s.body.pose).turn.fits (s.body.turn w q i) := by
      unfold Good Price.fits at good
      simp only [Price.fits, Price.turn, Body.turn,Body.moved, Body.resetDelay,cap]
      split <;> dsimp only <;> omega
    obtain ⟨price,spin⟩ := (Bool.and_eq_true ..).mp ok
    have allowed := admits _ _ _ h price
    simp only [Good,Body.turn,(after_delay _).1,(after_delay _).2.1] at allowed ⊢
    exact ⟨allowed,of_decide_eq_true spin⟩

private theorem pressing (closed : Closed w xs ys) (pay : Priced w xs f zs)
    (s : State) (live : Live xs s.body s.held) (on : s.done = false)
    (held : s.held = true) (good : Good f s.body) (tag : Tagged w zs s.body.pose s.body.spin)
    (k : Key) :
    Account w f zs (press w s k) := by
  obtain ⟨_,left,right,angular,_⟩ := row_facts pay _ _ live good
  have free := (closed _ live.2).2.1
  have unlocked : s.locked = false := by cases e : s.locked <;> simp [State.done,e] at on ⊢
  have sideways (dx : Int) (p : xs.has (side w s.target dx)) (move : lateral w f s.body.pose dx) :
      Account w f zs (shift w s dx) := by
    have bound := side_price closed s live dx p good tag move
    have same : (shift w s dx).locked = false ∧ (shift w s dx).held = true := by
      simp only [shift];split <;> exact ⟨unlocked,held⟩
    rw [Account,if_neg (by simp [same.1])]; exact ⟨same.2,bound⟩
  have turning (r : Rotation) (key : r ∈ rotations) : Account w f zs (rotate w s r) := by
    have bound := after_turn w s r live.1 good tag (angular r key)
    unfold rotate at bound ⊢;split at bound <;> rename_i e <;> simp only [e,Account,
      unlocked,Bool.false_eq_true,if_false] <;> exact ⟨held,bound⟩
  simp only [press,on,Bool.false_eq_true,if_false]
  cases k with
  | left => exact sideways (-1) (free .left) left
  | right => exact sideways 1 (free .right) right
  | cw => exact turning 1 (by decide)
  | ccw => exact turning 3 (by decide)
  | half => exact turning 2 (by decide)
  | soft | hold =>
    simp only [Account,swap,held,if_true,unlocked,Bool.false_eq_true,if_false]
    exact ⟨trivial,good,tag⟩
  | drop =>
    dsimp only;split
    · simp only [Account,unlocked,Bool.false_eq_true,if_false];exact ⟨held,good,tag⟩
    · exact paid_lock closed pay s live held good tag

private theorem descent (closed : Closed w xs ys) (pay : Priced w xs f zs)
    (dt : Scalar) (forced : Bool) (n : Nat) (dist : Scalar) (s : State) (v : Price)
    (live : Live xs s.body s.held) (un : s.locked = false) (held : s.held = true)
    (tag : Tagged w zs s.body.pose s.body.spin)
    (bound : v.fits s.body) (pass : path w f n v s.body.pose) :
    Account w f zs (descend w dt forced n dist s) := by
  induction n generalizing s dist v with
  | zero =>
    rw [descend,Account,if_neg (by simp [un])]
    exact ⟨held,first 0 v _ bound pass,tag⟩
  | succ n ih =>
    have good := first _ _ _ bound pass
    have original : Account w f zs s := by
      rw [Account,if_neg (by simp [un])];exact ⟨held,good,tag⟩
    rw [descend]
    split
    · exact original
    · rename_i pos
      let step := if dist < 1 then dist else (1:Scalar)
      dsimp only
      cases e : fallStep w s.body (if dist < 1 then dist else 1) with
      | none =>
        dsimp only;split
        · apply paid_lock closed pay
          · exact live
          · exact held
          · exact good
          · exact tag
        · exact original
      | some b =>
        have air : grounded w.board s.body.pose = false := by
          cases g : grounded w.board s.body.pose with
          | false => rfl
          | true => rw [grounded_stop w s.body live.1 g] at e;cases e
        have hp : 0 < step := by dsimp only [step];split;exact Int.lt_of_not_ge pos;decide
        have hu : step ≤ 1 := by
          dsimp only [step];split
          · next h => exact Int.le_of_lt h
          · exact Int.le_refl _
        have height := (closed _ live.2).1
        obtain ⟨hi,sp,place⟩ := interior_fall w s.body b live.1 height step hp hu e
        have move := place.imp_right fun he => he.2.1
        have next := flow n _ _ v height pass air move
        have child := fell closed s.body b s.held live dist pos e
        have credit := progress w v _ _ _ bound e hi
        dsimp only
        let after := if b.pose.y == s.body.pose.y then b else {b with spin := Spin.plain}
        apply ih (dist-step) {s with body:=after} (v.lower b.pose) child un held
        · dsimp only [after];split
          · rename_i same
            have eq : b.pose = s.body.pose := place.resolve_right (fun h => h.2.2 ((beq_iff_eq ..).mp same))
            rwa [eq,sp]
          · exact Or.inl rfl
        · dsimp only [after];split <;> exact credit
        · dsimp only [after];split <;> exact next

private theorem waiting (closed : Closed w xs ys) (pay : Priced w xs f zs) (boost : Boost w)
    (s : State) (d : Fin 10) (live : Live xs s.body s.held) (on : s.done = false)
    (held : s.held = true) (good : Good f s.body) (tag : Tagged w zs s.body.pose s.body.spin)
    (fast : Fast s) :
    Account w f zs (gravity w s d) := by
  have un : s.locked = false := by cases e : s.locked <;> simp [State.done,e] at on ⊢
  have original : Account w f zs s := by rw [Account,if_neg (by simp [un])]; exact ⟨held,good,tag⟩
  cases legal : legalCut s d with
  | false => simpa only [gravity,legal,Bool.not_false,Bool.or_true,if_true] using original
  | true =>
    have route := (row_facts pay s.body s.held live good).2.2.2.2
    split at route
    · rename_i blocked
      simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at blocked
      have air : grounded w.board s.body.pose = false := by simpa using blocked.1.1
      have low := Int.le_trans good.2.1 blocked.2.1
      have count := good.2.2
      obtain ⟨locked,target⟩ := forced_gate w s d on legal fast boost live.1
        (closed _ live.2).1 air blocked.1.2 low (by omega) (by omega)
      rw [Account,if_pos locked,target];exact route
    · let advanced := {s with now := Fin.ofNat' (endTick s d) (by decide), safe := cap 7 (s.safe.val-1)}
      let force := decide (s.body.resets.val ≥ 15) && grounded w.board s.body.pose
      let dt := duration s d
      have next := descent closed pay dt force 41 (fallDistance w s dt force) advanced
        (f s.body.pose) live un held tag good route
      simp only [gravity,on,legal,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
      split <;> exact next

private theorem same_gravity (w : World) (dt : Scalar) (forced : Bool) (n : Nat)
    (distance : Scalar) (s : State) :
    (descend w dt forced n distance s).gravity = s.gravity := by
  induction n generalizing s distance with
  | zero => rfl
  | succ n ih =>
    rw [descend]
    split
    · rfl
    · dsimp only
      generalize (if distance < 1 then distance else 1) = step
      cases fallStep w s.body step with
      | none => dsimp only;split <;> rfl
      | some b => dsimp only;rw [ih]

private theorem still_fast (s : State) (fast : Fast s) (on : s.done = false) (a : Action) :
    Fast ((motion w).step s a) := by
  cases a with
  | press k =>
    change Fast (press w s k)
    have g : (press w s k).gravity = s.gravity := by
      simp only [press,on,Bool.false_eq_true,if_false]
      cases k <;> simp only [shift, rotate, swap, lock] <;> repeat' first | rfl | split
    rwa [Fast,press_clock,g]
  | release k => cases k <;> simp only [motion,Motion.step,on,Bool.false_eq_true,if_false] <;> exact fast
  | wait d =>
    change Fast (gravity w s d)
    cases ok : legalCut s d with
    | false => simpa only [gravity,ok,Bool.not_false,Bool.or_true,if_true] using fast
    | true =>
      refine ⟨?_,?_⟩
      · rw [gravity_clock w s d on ok]; unfold endTick; omega
      · simp only [gravity,on,ok,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
        split
        · exact rising s.gravity fast.2
        · rw [same_gravity];exact fast.2

theorem accounting (closed : Closed w xs ys) (pay : Priced w xs f zs) (boost : Boost w)
    (s : State) (fast : Fast s) (inside : Covered xs ys s) (h : Account w f zs s)
    (l : List Action) : Account w f zs (l.foldl (motion w).step s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    cases hl : s.locked with
    | true => rw [List.foldl_cons,first_lock_absorbs w s hl];exact ih _ fast inside h
    | false =>
      cases hd : s.dead with
      | true => rw [List.foldl_cons,dead_absorbs w s hd];exact ih _ fast inside h
      | false =>
        have live : Live xs s.body s.held := by simpa [Covered,hl,hd] using inside
        have on : s.done = false := by simp [State.done,hl,hd]
        apply ih _ (still_fast s fast on a) (stable closed s inside [a])
        rw [Account,if_neg (by simp [hl])] at h
        obtain ⟨held,good,tag⟩ := h
        cases a with
        | press k => exact pressing closed pay s live on held good tag k
        | release k =>
          cases k <;> simp only [motion,Motion.step,on,Account,hl,Bool.false_eq_true,if_false] <;>
            exact ⟨held,good,tag⟩
        | wait d => exact waiting closed pay boost s d live on held good tag fast

def start (w : World) (f : Labels) (zs : List Signature) (s : State) :=
  decide (Fast s) && if s.locked then decide (s.target.key ∈ zs)
    else s.held && decide ((f s.body.pose).fits s.body ∧ Tagged w zs s.body.pose s.body.spin)

def checkLabels (w : World) (p : Game) (xs : Rows Target) (f : Labels) (cs : List Claim) :=
  let zs := cs.map fun c => c.z.key
  let all := (xs.states.data.map fun q => (bottom w q).key).eraseDups
  cs.all (checkTape w p) && distinctKeys cs && Spatial.check w p xs all &&
    decide (Boost w) && Priced w xs f zs && (openings p.1).all fun i => start w f zs (after w p i).1

theorem exhaustive (w : World) (p : Game) (xs : Rows Target) (f : Labels) (cs : List Claim)
    (pass : checkLabels w p xs f cs) : Exhaustive w p cs := by
  simp only [checkLabels,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨tapes,unique⟩,space⟩,boost⟩,cost⟩,starts⟩ := pass
  refine ⟨tapes,unique,?_⟩
  rintro z l t ⟨i,hi,k,rfl,hk⟩
  obtain ⟨closed,roots⟩ := premises _ _ _ _ space
  let root := after w p i
  let zs := cs.map fun c => c.z.key
  have init : start w f zs root.1 := starts i hi
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at init
  have account : Account w f zs root.1 := by
    have entry := init.2
    unfold Account
    split at entry <;> rename_i done
    · rw [if_pos done];exact of_decide_eq_true entry
    · rw [if_neg done]; simpa only [Good,Bool.and_eq_true,decide_eq_true_eq] using entry
  have finish := accounting closed cost boost root.1 init.1 (roots i hi) account
    (normalize (motion w) (repeatController w) root k)
  rw [normalize_exact] at finish
  let s := (after w root k).1
  change score z s = some t at hk
  change Account w f zs s at finish
  simp only [score,Bool.and_eq_true,decide_eq_true_eq] at hk
  split at hk
  · rename_i target
    rw [Account,if_pos target.1,target.2] at finish
    exact List.mem_map.mp finish
  · cases hk

end FirstLock.Pressure
