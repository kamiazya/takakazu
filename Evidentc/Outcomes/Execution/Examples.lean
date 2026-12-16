import Evidentc.Outcomes.Execution.Analysis

/-!
# What the safety analysis accepts and rejects

`exec_sound`, `run_safe` and `Realizes.exec` hold for every analysis that rejects every
program, so they alone do not show that the analysis is of any use. The theorems here, each
decided by the kernel, show that it accepts and rejects concrete programs that divide `a` by
`b`, under the host precondition that both parameters are initialized:

* `guardedDiv_accepted`: a division after `if b == 0 { fail }` is accepted;
* `unguardedDiv_rejected`: the division alone is rejected;
* `eagerSelect_rejected`: `select(b == 0, 0, a / b)`, which evaluates `a / b` also when
  `b == 0`, is rejected;
* `lazyIte_accepted`: the lazy `if b == 0 { 0 } else { a / b }` is accepted;
* `eagerSelect_abn`: the rejection of the eager `select` is not an artifact of the analysis:
  under `Policy.strict`, with `b = 0`, every argument `a` and every fuel above zero, the
  program is abnormal (`divZero`).
-/

namespace Evidentc.Outcomes.Execution

/-- The host precondition of the examples: both parameters are initialized. -/
def divPre : List Fact := [.init "a", .init "b"]

/-- A program with parameters `a` and `b`, the given body and result. -/
def divProgram (body : List St) (result : Ex) : Program := ⟨["a", "b"], [], body, result⟩

/-- `if b == 0 { fail "divZero" } ; a / b`. -/
def guardedDiv : Program :=
  divProgram [.cond .eq (.var "b") (.lit 0) [.fail "divZero" []] []] (.div (.var "a") (.var "b"))

/-- `a / b`, without a guard. -/
def unguardedDiv : Program := divProgram [] (.div (.var "a") (.var "b"))

/-- `select(b == 0, 0, a / b)`: eager, evaluates `a / b` also when `b == 0`. -/
def eagerSelect : Program :=
  divProgram [] (.select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (.var "b")))

/-- `if b == 0 { 0 } else { a / b }`: lazy, evaluates `a / b` only when `b != 0`. -/
def lazyIte : Program :=
  divProgram [] (.ite .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (.var "b")))

theorem guardedDiv_accepted : guardedDiv.safeUnder divPre = true := by decide

theorem unguardedDiv_rejected : unguardedDiv.safeUnder divPre = false := by decide

theorem eagerSelect_rejected : eagerSelect.safeUnder divPre = false := by decide

theorem lazyIte_accepted : lazyIte.safeUnder divPre = true := by decide

theorem eagerSelect_abn (a : U32) (n : Nat) :
    eagerSelect.run Policy.strict (n + 1) ⟨[a, 0], []⟩ = .abn (.divZero a) := rfl

end Evidentc.Outcomes.Execution
