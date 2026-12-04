/-!
# Outcomes of an observation, and opt-in policies

One call of a kernel under one contract has one of four outcomes (`Outcome`), decided by
`judge` from three things: whether a monitor was generated for the contract, whether the policy
asked for this call to be checked, and what the monitor returned.

* `unsupported`: no monitor exists for the contract (`judge_unsupported_iff`). The generator
  refused; nothing was checked, on this call or on any other.
* `unchecked`: a monitor exists and no verdict was observed, because the policy did not ask for
  this call or because the monitor returned no verdict (`judge_unchecked_iff`).
* `success`: a monitor exists, the policy asked, and the monitor returned "holds"
  (`judge_success_iff`).
* `violation`: the same with "does not hold" (`judge_violation_iff`).

So `success` is reported only for a verdict that was observed; a call that was not checked is
never `success` (`judge_off`).

A policy (`Policy`) is data: `off`, `always`, or `every n` (the calls whose index is a multiple
of `n`). A plan gives a policy to each contract by its identifier, and a contract that the plan
does not name is `off` (`Plan.policy_nil`): monitoring is opt-in.

Nothing here mentions a contract language, a generator or a target: the monitor is any type `M`
with a function that may return a verdict.
-/

namespace RuntimeMonitor

inductive Outcome where
  | success
  | violation
  | unsupported
  | unchecked
  deriving Repr, DecidableEq

/-- The code of an outcome as a word of a record: a generated monitor returns `0` or `1`, and
an adapter writes `2` or `3`. -/
def Outcome.code : Outcome → Nat
  | .violation => 0
  | .success => 1
  | .unchecked => 2
  | .unsupported => 3

theorem Outcome.code_injective {a b : Outcome} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- The outcome of one call: `monitor` is the generated monitor, if any; `checks` says whether
the policy asked for this call; `run m` is the verdict the monitor returned, if any. -/
def judge {M : Type} (monitor : Option M) (run : M → Option Bool) (checks : Bool) : Outcome :=
  match monitor with
  | none => .unsupported
  | some m =>
    if checks then
      match run m with
      | some true => .success
      | some false => .violation
      | none => .unchecked
    else .unchecked

variable {M : Type} {monitor : Option M} {run : M → Option Bool} {on : Bool}

theorem judge_success_iff :
    judge monitor run on = .success ↔ ∃ m, monitor = some m ∧ on = true ∧ run m = some true := by
  cases monitor with
  | none => simp [judge]
  | some m =>
    cases on <;> simp only [judge]
    · simp
    · cases h : run m with
      | none => simp [h]
      | some b => cases b <;> simp [h]

theorem judge_violation_iff :
    judge monitor run on = .violation ↔
      ∃ m, monitor = some m ∧ on = true ∧ run m = some false := by
  cases monitor with
  | none => simp [judge]
  | some m =>
    cases on <;> simp only [judge]
    · simp
    · cases h : run m with
      | none => simp [h]
      | some b => cases b <;> simp [h]

theorem judge_unsupported_iff : judge monitor run on = .unsupported ↔ monitor = none := by
  cases monitor with
  | none => simp [judge]
  | some m =>
    cases on <;> simp only [judge]
    · simp
    · cases h : run m with
      | none => simp [h]
      | some b => cases b <;> simp [h]

theorem judge_unchecked_iff :
    judge monitor run on = .unchecked ↔
      ∃ m, monitor = some m ∧ (on = false ∨ run m = none) := by
  cases monitor with
  | none => simp [judge]
  | some m =>
    cases on <;> simp only [judge]
    · simp
    · cases h : run m with
      | none => simp [h]
      | some b => cases b <;> simp [h]

/-- **A call that the policy did not ask for is `unchecked`**, whatever the monitor would have
returned. -/
theorem judge_off (m : M) (run : M → Option Bool) : judge (some m) run false = .unchecked := rfl

/-! ## Policies -/

inductive Policy where
  /-- No call is checked. -/
  | off
  /-- Every call is checked. -/
  | always
  /-- The calls whose index is a multiple of `n` are checked; none for `n = 0`. -/
  | every (n : Nat)
  deriving Repr, DecidableEq

/-- Whether the call with index `k` (from `0`) is checked. -/
def Policy.checks : Policy → Nat → Bool
  | .off, _ => false
  | .always, _ => true
  | .every n, k => n != 0 && k % n == 0

theorem Policy.every_checks_iff (n k : Nat) :
    (Policy.every n).checks k = true ↔ n ≠ 0 ∧ k % n = 0 := by
  simp [Policy.checks]

/-- **Sampling checks at least one call of every `n` consecutive calls.** -/
theorem Policy.every_window {n : Nat} (hn : 0 < n) (k : Nat) :
    ∃ i, i < n ∧ (Policy.every n).checks (k + i) = true := by
  refine ⟨(n - k % n) % n, Nat.mod_lt _ hn, ?_⟩
  rw [Policy.every_checks_iff]
  refine ⟨by omega, ?_⟩
  have hlt := Nat.mod_lt k hn
  have hdm := Nat.div_add_mod k n
  by_cases hr : k % n = 0
  · rw [hr, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact hr
  · have hi : (n - k % n) % n = n - k % n := Nat.mod_eq_of_lt (by omega)
    have : k + (n - k % n) = n * (k / n + 1) := by rw [Nat.mul_succ]; omega
    rw [hi, this, Nat.mul_mod_right]

/-- A policy for each contract, by its identifier. -/
abbrev Plan := List (String × Policy)

/-- The policy of the contract `id`: `off` unless the plan names it. -/
def Plan.policy (plan : Plan) (id : String) : Policy := (plan.lookup id).getD .off

/-- **Monitoring is opt-in**: under the empty plan every contract is `off`, so no call of it is
checked. -/
theorem Plan.policy_nil (id : String) (k : Nat) : (Plan.policy [] id).checks k = false := rfl

end RuntimeMonitor
