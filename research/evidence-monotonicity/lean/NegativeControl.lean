import Governance

/-! Negative control for `Monotone.lean`: the same theorem without the staleness hypothesis.
It is expected NOT to check (the `sorry`-free proof below must fail). -/

namespace MonotoneNeg

open Governance Governance.Spec

structure WeakerNoStale (q' q : Request) (r : Requirement) : Prop where
  support : ∀ e ∈ q'.evidence, ValidSupport q' r e → Meets r e →
    ∃ e₀ ∈ q.evidence, ValidSupport q r e₀ ∧ Meets r e₀
  opposition : ∀ e ∈ q.evidence, ValidOpposition q r e →
    ∃ e₁ ∈ q'.evidence, ValidOpposition q' r e₁

theorem satisfied_of_weaker {q q' : Request} {r : Requirement} (h : WeakerNoStale q' q r)
    (hs : Satisfied q' r) : Satisfied q r := by
  obtain ⟨hf, ⟨e, he, hsup, hm⟩, hno⟩ := hs
  refine ⟨hf, h.support e he hsup hm, ?_⟩
  rintro ⟨e₀, he₀, hopp⟩
  exact hno (h.opposition e₀ he₀ hopp)

end MonotoneNeg
