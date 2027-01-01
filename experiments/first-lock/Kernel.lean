import Replay
import Lifetime
open Lean FirstLock

namespace Concrete

deriving instance Repr for Handling, World, Claim
abbrev Sample := World × Game × List Claim

-- Import only typed data. Neither the JSON nor the compiled checker supplies
-- a proof term: the kernel reduces the same checkMenu used in batch mode.
elab "rustMenu" : term => do
  let lines ← IO.FS.lines "target/first-lock/closure.jsonl"
  for line in lines do
    let j ← ofExcept (Json.parse line)
    if (← ofExcept (Replay.text j "name")) == "closure-spin" then
      let sample ← ofExcept (Replay.readMenu j)
      let lit ← ofExcept (Parser.runParserCategory (← getEnv) `term (repr sample).pretty)
      return ← Elab.Term.elabTerm lit (some (mkConst ``Sample))
  throwError "missing closure-spin input"

def sample : Sample := rustMenu
def w := sample.1
def p := sample.2.1
def cs := sample.2.2

-- In this sealed O pocket Hold is blocked. Each setting of soft drop
-- has two classes: the original plain pose and a last-turn Mini.
def variants (soft : Bool) :=
  let s := {p.1.square with soft}
  [s,{s with body := {s.body with spin := .mini}}]

def cert : Cover :=
  ⟨⟨(variants false ++ variants true).toArray,fun s =>
    (if s.soft then 2 else 0) + if s.body.spin == .plain then 0 else 1⟩,Lifetime.cutoff p.1⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem accepted : checkMenu w p cert cs := by decide

theorem exact_menu (z : Target) (t : Nat) :
    (∃ c ∈ cs, c.z.key = z.key ∧ c.time = t) ↔ ∃ l, search w p z = some (t,l) := by
  have src : Lifetime.Source w p.1 := by
    apply Lifetime.snapshot <;> try decide
    exact ⟨w.handling.sdf.floor.toNat,by decide,by decide,by decide⟩
  exact (Lifetime.full src (Verified.of_menu accepted)).unbounded z t

#print axioms Concrete.exact_menu
end Concrete
