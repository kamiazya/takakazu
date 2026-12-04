import ContractShrinking.Shrink
import ContractVacuity.Spec

/-!
# Shrinking against a contract

The contracts are the specifications of experiments/contract-vacuity (`ContractVacuity.Spec`:
a precondition on the input and a postcondition on the input and the output), reused as they
are. For a specification with decidable conditions and a subject `f`, `Problem.ofSpec` is
the shrinking problem whose precondition is the specification's and whose failure is "the
output of `f` violates the postcondition". A report of that problem holds a counterexample
of the soundness of the specification for `f` (`Problem.ofSpec_counterexample`,
`Problem.ofSpec_not_sound`), and a subject for which the specification is sound gives no
report (`Problem.ofSpec_sound`).

The subject is a Lean function here: its failure is decided, not observed. For a subject
that is run, see `ContractShrinking.Runs`.
-/

namespace ContractShrinking

open ContractVacuity (Spec)

variable {α β : Type}

/-- The shrinking problem of a specification `s` and a subject `f`, with the candidates
`shrinks`. -/
def Problem.ofSpec (s : Spec α β) [DecidablePred s.pre] [∀ x y, Decidable (s.post x y)]
    (f : α → β) (shrinks : α → List α) : Problem α where
  pre x := decide (s.pre x)
  fails x := !decide (s.post x (f x))
  shrinks := shrinks

variable (s : Spec α β) [DecidablePred s.pre] [∀ x y, Decidable (s.post x y)]
  (f : α → β) (shrinks : α → List α)

/-- The original and the shrunk input of a report both satisfy the precondition of the
specification, and the output of the subject violates the postcondition on both. -/
theorem Problem.ofSpec_counterexample {fuel : Nat} {id : Identity} {x : α} {r : Report α}
    (h : (Problem.ofSpec s f shrinks).shrink fuel id x = .shrunk r) :
    r.original = x ∧ (s.pre x ∧ ¬ s.post x (f x)) ∧
      s.pre r.shrunk ∧ ¬ s.post r.shrunk (f r.shrunk) := by
  have hs := (Problem.ofSpec s f shrinks).shrink_sound h
  obtain ⟨ho, _, _, h1, h2, h3, h4, _⟩ := hs
  rw [ho] at h1 h2
  simp only [Problem.ofSpec, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    at h1 h2 h3 h4
  exact ⟨ho, ⟨h1, h2⟩, h3, h4⟩

/-- A report refutes the soundness of the specification for the subject. -/
theorem Problem.ofSpec_not_sound {fuel : Nat} {id : Identity} {x : α} {r : Report α}
    (h : (Problem.ofSpec s f shrinks).shrink fuel id x = .shrunk r) : ¬ s.Sound f := fun hs =>
  have hc := Problem.ofSpec_counterexample s f shrinks h
  hc.2.2.2 (hs r.shrunk hc.2.2.1)

/-- For a subject for which the specification is sound, no input gives a report. -/
theorem Problem.ofSpec_sound (hs : s.Sound f) (fuel : Nat) (id : Identity) (x : α)
    (r : Report α) : (Problem.ofSpec s f shrinks).shrink fuel id x ≠ .shrunk r := fun h =>
  Problem.ofSpec_not_sound s f shrinks h hs

end ContractShrinking
