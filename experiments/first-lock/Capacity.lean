import SpinRange
import VisitCost

namespace FirstLock.Capacity
open Agenda Lifetime

variable {w : World} {s q r : State} {stamp : Word}

def Live (w : World) (s : State) (stamp : Word) (q : State) :=
  Reachable w s q ∧ q.now = stamp

def age (s : State) (stamp : Word) := stamp.val/5 - here s

theorem Live.age_eq (h : Live w s stamp q) : here q - here s = age s stamp := by
  simp only [here,age,h.2]

-- The Exact visit key, after the guarded mask, is enough for this
-- count. Raw-height search uses the stronger physical injection below.
theorem masked_layer (h : Source w s) (grid : s.now.val%5 = 0) (xs : List State)
    (live : ∀ x ∈ xs, Live w s stamp x) {m : VisitCost.Mode}
    (mask : MaskedVisit.Compatible m) (visits : VisitCost.AdmittedBy m xs) :
    xs.length ≤ maskedAge w s (age s stamp) := by
  obtain ⟨code,bound,restore⟩ := masked_at h grid (age s stamp) mask
  apply Space.length_of_injection xs code (fun _ mem => bound (live _ mem).1 (live _ mem).age_eq)
  intro i j eq
  have a := live _ (List.get_mem xs i.val i.isLt)
  have b := live _ (List.get_mem xs j.val j.isLt)
  exact visits.unique i j (restore a.1 b.1 (a.2.trans b.2.symm) a.age_eq eq)

-- Restrict the count to keys actually entered by this pass. Different
-- histories, including unlimited same-cut taps, may have the same key.
theorem layer_age (h : Source w s) (grid : s.now.val%5 = 0) (xs : List State)
    (live : ∀ x ∈ xs, Live w s stamp x) (visits : VisitCost.Admitted xs) :
    xs.length ≤ atAge w s (age s stamp) := by
  obtain ⟨code,bound,restore⟩ := injective_at h grid (age s stamp)
  apply Space.length_of_injection xs code (fun _ mem => bound (live _ mem).1 (live _ mem).age_eq)
  intro i j eq
  have a := live _ (List.get_mem xs i.val i.isLt)
  have b := live _ (List.get_mem xs j.val j.isLt)
  have same := restore a.1 b.1 (a.2.trans b.2.symm) a.age_eq eq
  have body := congrArg State.body same
  have held := congrArg State.held same
  have safe := congrArg State.safe same
  exact VisitCost.unique visits i j body held safe

theorem layer (h : Source w s) (grid : s.now.val%5 = 0) (xs : List State)
    (live : ∀ x ∈ xs, Live w s stamp x) (visits : VisitCost.Admitted xs) :
    xs.length ≤ atRoot w s :=
  Nat.le_trans (layer_age h grid xs live visits)
    (Nat.le_trans (age_window w s (Nat.le_refl _)) (window_root w s _))

private theorem unique (cs : List Claim) (keys : distinctKeys cs) (i j : Fin cs.length)
    (eq : (cs.get i).z.key = (cs.get j).z.key) : i = j := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    simp only [distinctKeys,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at keys
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j;exact False.elim (keys.1 _ (List.get_mem cs j.val j.isLt) eq)
    · rename_i i;exact False.elim (keys.1 _ (List.get_mem cs i.val i.isLt) eq.symm)
    · exact congrArg Fin.succ (ih keys.2 _ _ eq)

-- Count across Hold and all openings together. The certificate checks
-- the actual pose of every witness as well as uniqueness by sorted cells.
theorem menu {p : Game} {cs : List Claim} {deadline : Nat}
    (source : Source w p.1) (ok : Verified w p cs deadline) : cs.length ≤ SpinRange.width := by
  rw [← List.length_map (f:=Claim.z)]
  apply SpinRange.key_length_le source
  · intro t mem
    obtain ⟨c,entry,rfl⟩ := List.mem_map.mp mem
    refine ⟨normalize (motion w) (repeatController w) p c.path,?_⟩
    have tape := ok.tapes c entry
    simp only [checkTape,Bool.and_eq_true,decide_eq_true_eq] at tape
    rw [play,normalize_exact,Claim.path,List.foldl_append]
    exact tape.1.2
  · intro i j eq
    simp only [List.get_map] at eq
    have same := congrArg Fin.val (unique cs ok.unique _ _ eq)
    exact Fin.ext same

-- The reference saturation stores the soft key and the terminal states.
-- Cover a terminal by its last live predecessor and the action. At most
-- 19 actions need consideration, no matter how many same-cut cycles occur.
def rounds (w : World) (s : State) := (liveLimit+1) * (atRoot w s * (2 * actions.length))

theorem rounds_bound (w : World) (s : State) : rounds w s ≤ 4690481238704620372498997820 :=
  Nat.le_trans (Nat.mul_le_mul_left (liveLimit+1)
    (Nat.mul_le_mul_right (2 * actions.length) (root_bound w s))) (by decide)

private theorem destinations (h : Source w s) (aligned : s.now.val%5 = 0) :
    ∃ u, List.length u ≤ rounds w s ∧ Destinations (motion w) s u := by
  obtain ⟨code,bound,restore⟩ := injective h aligned
  let slot (age bin : Nat) (x : State) :=
    Reachable w s x ∧ here x = here s + age ∧ code x = bin
  let read (i j : Nat) :=
    let _ := Classical.propDecidable (∃ x, slot i j x)
    if ok : ∃ x, slot i j x then Classical.choose ok else s
  let keys := Space.prod (Space.fin (liveLimit+1)) (Space.prod (Space.fin (atRoot w s))
    (Space.prod Space.bool (Space.fin actions.length)))
  obtain ⟨xs,len,all⟩ := keys.cover
  let emit := fun key : Fin (liveLimit+1) × Fin (atRoot w s) × Bool × Fin actions.length =>
    (motion w).step {read key.1.val key.2.1.val with soft:=key.2.2.1} (actions.get key.2.2.2)
  refine ⟨xs.map emit,by rw [List.length_map];exact len,?_⟩
  intro l a mem
  let x := play w s l
  change (motion w).step x a ≠ x → (motion w).step x a ∈ _
  intro change
  have live : x.done = false := by
    cases e : x.done
    · rfl
    · exact False.elim (change (Dominance.stopped w x [a] e))
  let age : Fin (liveLimit+1) :=
    ⟨here x - here s,by have le := alive h l live;dsimp only [x];omega⟩
  have real : Reachable w s x := ⟨live,l,rfl⟩
  let bin : Fin (atRoot w s) := ⟨code x,bound real⟩
  have atCut : here x = here s + age.val := (Nat.add_sub_of_le (lower w s l)).symm
  have existsSlot : ∃ q, slot age.val bin.val q := ⟨x,real,atCut,rfl⟩
  let y := read age.val bin.val
  have found : slot age.val bin.val y := by
    dsimp only [y,read];rw [dif_pos existsSlot];exact Classical.choose_spec existsSlot
  have grid (q : State) (v : Reachable w s q) : q.now.val%5 = 0 := by
    obtain ⟨_,path,rfl⟩ := v
    rcases Lifetime.grid w s path with same|sync
    · rwa [same]
    · exact sync
  obtain ⟨other,whenY,atBin⟩ := found
  have stamp : x.now = y.now := by
    have := grid x real
    have := grid y other
    apply Fin.ext;unfold here at whenY atCut;omega
  have same : x = {y with soft:=x.soft} := restore real other stamp atBin.symm
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
  exact List.mem_map.mpr ⟨(age,bin,x.soft,k),all _,congrArg (fun q => (motion w).step q _) same.symm⟩

-- Exact equality of the reference table, including its chosen witnesses.
-- The finite list above is a proof device; saturation never builds it.
theorem reference (h : Source w s) (aligned : s.now.val%5 = 0) :
    explore stateSpace (motion w) s = saturate (motion w) (rounds w s) [(s,[])] :=
  explore_bound stateSpace _ _ _ (Nat.le_trans (rounds_bound w s) (by decide)) (destinations h aligned)

theorem reference_opening {p : Game} (h : Source w p.1) {init : List Action}
    (legal : init ∈ openings p.1) :
    let q := (after w p init).1
    explore stateSpace (motion w) q = saturate (motion w) (rounds w q) [(q,[])] := by
  intro q
  cases done : q.done with
  | false =>
    obtain ⟨source,aligned⟩ := opening h legal done
    exact reference source aligned
  | true =>
    apply explore_bound _ _ _ _ (Nat.le_trans (rounds_bound w q) (by decide))
    refine ⟨[],Nat.zero_le _,?_⟩
    intro l a _;rw [Dominance.stopped _ _ _ done]
    exact fun changed => False.elim (changed (Dominance.stopped w q [a] done))

end FirstLock.Capacity
