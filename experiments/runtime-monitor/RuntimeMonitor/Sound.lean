import RuntimeMonitor.Monitor
import ContractVacuity.Spec

/-!
# Observed successes and universal correctness

A contract `c` over the parameters `params` and the output `out` of a function `f` is a
specification in the sense of `ContractVacuity.Spec` (`specOf`): the postcondition is `c` on the
arguments and the value of `f`. That `f` is correct for it on **every** input is
`ContractVacuity.Spec.Sound`, a statement that only a proof establishes.

`sound_iff_all_success`: the specification is sound for `f` if and only if the monitor reports
`success` on every list of arguments. A run of `success` outcomes on some inputs is the
right-hand side restricted to those inputs, and it says nothing about any other input:
`RuntimeMonitor.Kernel` has a kernel, a contract and sixteen inputs on which every call
succeeds, with another input on which the contract is violated.

The reused model of programs whose checks stop (`RefinedValues.run`, a `check` statement) is
enforcement of an atom of one word: the check stops exactly where the monitor of that atom
reports a violation (`check_stops_iff_violation`). A monitor returns a verdict and stops
nothing.
-/

namespace RuntimeMonitor

open RefinedValues (Pred)

/-- The specification of a function of `params` whose output is named `out`: no precondition
beyond the number of arguments, and `c` as the postcondition. -/
def specOf (params : List String) (out : String) (c : Contract) :
    ContractVacuity.Spec (List (BitVec 32)) (BitVec 32) :=
  ⟨fun xs => xs.length = params.length, fun xs y => c.Holds (envOf (params ++ [out]) (xs ++ [y]))⟩

/-- **Universal correctness is success on every input.** For a contract with a monitor, the
specification is sound for `f` if and only if the monitor, switched on, reports `success` on
every list of arguments with the output of `f`. -/
theorem sound_iff_all_success {params : List String} {out : String} {c : Contract}
    (h : (monitor? (params ++ [out]) c).isSome = true) (f : List (BitVec 32) → BitVec 32) :
    (specOf params out c).Sound f ↔
      ∀ xs, xs.length = params.length →
        observe (params ++ [out]) c true (xs ++ [f xs]) = .success := by
  constructor
  · intro hs xs hl
    exact (observe_success_iff _ _ _ _).2 ⟨h, rfl, by simp [hl], hs xs hl⟩
  · intro ha xs hl
    exact ((observe_success_iff _ _ _ _).1 (ha xs hl)).2.2.2

/-- **A check that stops is enforcement of the atom that the monitor observes**: in the model
of `experiments/refined-values`, the statement `check p x` stops on the word `v` exactly when
the monitor of the atom `p` of `x` returns `0` on `v`. -/
theorem check_stops_iff_violation {x : String} {p : Pred} {m : Evidentc.Ir.Program}
    (h : monitor? [x] (.atom (.pred p (.var x))) = some m) (v : BitVec 32) :
    RefinedValues.run (envOf [x] [v]) [.check p x] = none ↔ m.eval [v] = some 0 := by
  rw [monitor?_violation_iff h rfl]
  show (((RefinedValues.Stmt.check p x).run (envOf [x] [v])).bind _) = none ↔ ¬ p.holds _
  simp only [RefinedValues.Stmt.run]
  split <;> simp_all [RefinedValues.run, Term.val]

end RuntimeMonitor
