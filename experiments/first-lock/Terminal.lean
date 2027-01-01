import Orbit

/- At the last admitted input timestamp, counter resets, historical low,
   lock delay and acceleration are no longer observed. Retain the actual
   height bits, total-rotation threshold and soft-drop flag: even a zero
   time action can kick or slam. -/
namespace FirstLock

def Body.trim (b : Body) : Body :=
  { b with low := 0, resets := 0, turns := 0, locking := 0 }

def State.trim (s : State) : State := { s with body := s.body.trim }

private theorem reset_trim (b : Body) : b.resetDelay.trim = b.trim := by
  unfold Body.resetDelay; split <;> rfl

private theorem fall_trim (w : World) (b : Body) :
    (fallStep w b.trim 1).map Body.trim = (fallStep w b 1).map Body.trim := by
  have recd (x : Body) (p : Pose) (y : Scalar) :
      (x.recordFall p y).trim = { x.trim with pose := p, y } := by
    unfold Body.recordFall; split <;> rfl
  simp only [fallStep, show b.trim.y = b.y from rfl, show b.trim.pose = b.pose from rfl]
  cases fallMotion w b.pose b.y 1 with
  | none => simp only [Option.map]
  | some q =>
    obtain ⟨p,y⟩ := q
    simp only [Option.map,recd]; rfl

private theorem slam_trim (w : World) (n : Nat) (b : Body) :
    (slam w n b.trim).trim = (slam w n b).trim := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have h := fall_trim w b
    rw [slam, slam]
    cases e : fallStep w b.trim 1 <;> cases f : fallStep w b 1 <;>
      simp only [e, f, Option.map, Option.some.injEq] at h
    · rfl
    · rename_i a c
      change (slam w n a).trim = (slam w n c).trim
      rw [← ih a, ← ih c, h]

private theorem update_trim {s : State} {a b : Body} (h : a.trim = b.trim) :
    ({ s.trim with body := a } : State).trim = ({ s with body := b } : State).trim :=
  congrArg (fun body => { s with body }) h

private theorem shift_trim (w : World) (s : State) (dx : Int) :
    (shift w s.trim dx).trim = (shift w s dx).trim := by
  let p := s.body.pose.move dx 0
  let b := { s.body.moved with pose := p, spin := Spin.plain }
  simp only [shift, show s.trim.body.pose = s.body.pose from rfl,
    show w.instant s.trim = w.instant s from rfl]
  split
  · rfl
  · apply update_trim
    split
    · rw [reset_trim, reset_trim]
      let a := { s.trim.body.moved with pose := p, spin := Spin.plain }
      change (slam w 41 a).trim = (slam w 41 b).trim
      rw [← slam_trim w 41 a, ← slam_trim w 41 b]
      rfl
    · rw [reset_trim, reset_trim]; rfl

private theorem turn_trim (w : World) (s : State) (r : Rotation) :
    (rotate w s.trim r).trim = (rotate w s r).trim := by
  simp only [rotate, show s.trim.body.pose = s.body.pose from rfl,
    show s.trim.body.lowerKick = s.body.lowerKick from rfl]
  split
  · rfl
  · apply update_trim
    simp only [Body.turn, reset_trim]
    rfl

theorem instant_trim (w : World) (s : State) (k : Key) :
    (press w s.trim k).trim = (press w s k).trim := by
  unfold press
  have hd : s.trim.done = s.done := rfl
  rw [hd]
  split
  · rfl
  · cases k with
    | left => exact shift_trim ..
    | right => exact shift_trim ..
    | cw | half | ccw => exact turn_trim ..
    | soft => rfl
    | hold => simp only [swap, State.trim, World.instant]; repeat' first | rfl | split
    | drop =>
      change (if s.safe.val > 0 then s.trim else lock w s.trim).trim =
        (if s.safe.val > 0 then s else lock w s).trim
      split
      · rfl
      · exact congrArg (fun b => {s with body := b, locked := true}) (slam_trim w 41 s.body)

-- The last grid point is also terminal when the deadline is between cuts.
def project (limit : Nat) (s : State) :=
  if s.now.val / 5 = limit / 5 then s.trim else s

theorem terminal_projection (limit : Nat) (w : World) (s : State) (a : Action) :
    limit < ((motion w).step s a).now.val ∨
    project limit ((motion w).step (project limit s) a) = project limit ((motion w).step s a) := by
  by_cases he : s.now.val / 5 = limit / 5
  · have ht : project limit s = s.trim := if_pos he
    rw [ht]
    cases a with
    | press k =>
      right
      simp only [project, motion, Motion.step, press_clock, show s.trim.now = s.now from rfl,
        he, if_true, instant_trim]
    | release k =>
      right
      cases k <;> simp only [motion, Motion.step, project, State.trim, he, if_true, State.done] <;>
        repeat' first | rfl | split
    | wait d =>
      change limit < (gravity w s d).now.val ∨ _
      by_cases disabled : (s.done || !legalCut s d) = true
      · right
        change project limit (gravity w s.trim d) = project limit (gravity w s d)
        have same : (s.trim.done || !legalCut s.trim d) = true := disabled
        rw [gravity,if_pos same,gravity,if_pos disabled]
        unfold project
        rw [show s.trim.now = s.now from rfl,if_pos he,if_pos he]
        rfl
      · left
        have active : s.done = false := by
          cases hs : s.done <;> simp_all
        have ok : legalCut s d = true := by
          cases hs : legalCut s d <;> simp_all
        rw [gravity_clock w s d active ok]
        unfold endTick; omega
  · right; rw [show project limit s = s from if_neg he]

def canonical (limit : Nat) (s : State) := (project limit s).square

private theorem commute (limit : Nat) (s : State) :
    project limit s.square = (project limit s).square := by
  simp only [project,show s.square.now=s.now from rfl]; split <;> rfl

theorem canonical_twice (limit : Nat) (s : State) :
    canonical limit (canonical limit s) = canonical limit s := by
  unfold canonical
  rw [commute,square_twice]
  have id : project limit (project limit s) = project limit s := by
    by_cases h : s.now.val / 5 = limit / 5
    · simp only [project,h,if_true,show s.trim.now=s.now from rfl];rfl
    · simp only [project,h,if_false]
  rw [id]

theorem canonical_step (limit : Nat) (w : World) (s : State) (a : Action) :
    limit < ((motion w).step s a).now.val ∨
    canonical limit ((motion w).step (canonical limit s) a) =
      canonical limit ((motion w).step s a) := by
  rcases terminal_projection limit w s a with late|eq
  · exact Or.inl late
  · right
    unfold canonical
    rw [← commute,square_step,commute,eq]

end FirstLock
