import RuntimeMonitor.Outcome

/-!
# Observation records, bound to an artifact and an execution context

An observation is one call that an adapter ran: the contract, the context (`Context`: the
identity of the generated code that ran, a hash of its text; the toolchain that compiled it;
the target it ran on), the index of the call, the words of the call and the outcome.

`finding expected id os` reads a list of records for the contract `id` in the context
`expected`. It uses only the records bound to that contract and that context
(`Observation.bound`); a record of another artifact, toolchain or target is not counted
(`finding_filter_bound`, `finding_cons_unbound`). The result (`Finding`) has two forms and no third:

* `refuted o`: a bound record `o` with the outcome `violation` (`finding_refuted`,
  `finding_refuted_iff`). One observed violation refutes the contract for the artifact.
* `observed successes notObserved`: no bound violation; the number of bound records with the
  outcome `success`, and the number with `unchecked` or `unsupported` (`finding_observed`).
  These are counts of sampled observations. `Finding` has no form that says the contract holds
  on inputs that were not observed, so no list of records yields such a statement.

The strings of a context are data that an adapter gathered. That a record's hash is the hash of
the code that ran is established outside this model, by the adapter and its checks.
-/

namespace RuntimeMonitor

structure Context where
  /-- The identity of the generated code: a hash of its text. -/
  artifact : String
  toolchain : String
  target : String
  deriving Repr, DecidableEq

structure Observation where
  contract : String
  context : Context
  /-- The index of the call, from `0`. -/
  call : Nat
  /-- The named words of the call, inputs and outputs, in the order of the signature. -/
  words : List (BitVec 32)
  outcome : Outcome
  deriving Repr, DecidableEq

/-- The record is about the contract `id` in the context `expected`. -/
def Observation.bound (expected : Context) (id : String) (o : Observation) : Bool :=
  o.contract == id && o.context == expected

inductive Finding where
  | refuted (o : Observation)
  | observed (successes notObserved : Nat)
  deriving Repr, DecidableEq

def finding (expected : Context) (id : String) (os : List Observation) : Finding :=
  let bound := os.filter (·.bound expected id)
  match bound.find? (·.outcome == .violation) with
  | some o => .refuted o
  | none =>
    .observed (bound.countP (·.outcome == .success))
      (bound.countP fun o => o.outcome == .unchecked || o.outcome == .unsupported)

variable {expected : Context} {id : String} {os : List Observation}

/-- A refuting record is one of the records, is about the contract in the expected context, and
is a violation. -/
theorem finding_refuted {o : Observation} (h : finding expected id os = .refuted o) :
    o ∈ os ∧ o.contract = id ∧ o.context = expected ∧ o.outcome = .violation := by
  simp only [finding] at h
  split at h
  · next o' ho =>
    cases h
    have hm := List.mem_of_find?_eq_some ho
    have hv := List.find?_some ho
    obtain ⟨hmem, hb⟩ := List.mem_filter.1 hm
    simp only [Observation.bound, Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hmem, hb.1, hb.2, by simpa using hv⟩
  · cases h

/-- **The finding is a refutation exactly when some bound record is a violation.** -/
theorem finding_refuted_iff :
    (∃ o, finding expected id os = .refuted o) ↔
      ∃ o ∈ os, o.bound expected id = true ∧ o.outcome = .violation := by
  constructor
  · rintro ⟨o, h⟩
    obtain ⟨hm, hc, hx, hv⟩ := finding_refuted h
    exact ⟨o, hm, by simp [Observation.bound, hc, hx], hv⟩
  · rintro ⟨o, hm, hb, hv⟩
    simp only [finding]
    split
    · next o' _ => exact ⟨o', rfl⟩
    · next hn =>
      have := List.find?_eq_none.1 hn o (List.mem_filter.2 ⟨hm, hb⟩)
      simp [hv] at this

/-- Without a bound violation, the finding counts the bound successes, and separately the bound
records that observed nothing. -/
theorem finding_observed {s u : Nat} (h : finding expected id os = .observed s u) :
    s = ((os.filter (·.bound expected id)).filter (·.outcome == .success)).length ∧
      u = ((os.filter (·.bound expected id)).filter
        (fun o => o.outcome == .unchecked || o.outcome == .unsupported)).length ∧
      ∀ o ∈ os, o.bound expected id = true → o.outcome ≠ .violation := by
  simp only [finding] at h
  split at h
  · cases h
  · next hn =>
    cases h
    refine ⟨List.countP_eq_length_filter, List.countP_eq_length_filter, fun o hm hb hv => ?_⟩
    have := List.find?_eq_none.1 hn o (List.mem_filter.2 ⟨hm, hb⟩)
    simp [hv] at this

/-- **A record that is not bound is not counted**: a record of another contract, artifact,
toolchain or target changes nothing, whatever its outcome. -/
theorem finding_cons_unbound {o : Observation} (h : o.bound expected id = false) :
    finding expected id (o :: os) = finding expected id os := by
  simp [finding, List.filter_cons, h]

/-- **Only the bound records matter**: the finding of a list is the finding of its bound
records, wherever the other records stand in it. -/
theorem finding_filter_bound :
    finding expected id (os.filter (·.bound expected id)) = finding expected id os := by
  simp [finding, List.filter_filter]

end RuntimeMonitor
