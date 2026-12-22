import Evidentc.Realization.Examples
import Evidentc.Realization.Select
import Evidentc.Backend.Capability
import Evident.Numerics.Binary32

/-!
# The one adoption judgement shared by every design

An `Ask` is what a use asks of the evidence for one property of one implementation: the
property's claim id, the implementation's subject, the range of inputs, the level, and the
assumption names it accepts. Adoption is `adopts`, which is the product's
`Assurance.checkAllowing` and nothing else. The range of an ask is never written by hand in the
designs: it is computed from a product `Bounds` (`rangeOf`), as `Plan.claimRequirement` computes
it from `Lowering.range`.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

/-- What a use asks of the evidence for one property of one implementation. -/
structure Ask where
  claim : String
  subject : String
  range : Assurance.Domain
  level : Level
  allowed : List String := []

/-- The ask as a requirement of the assurance model. -/
def Ask.toReq (a : Ask) : Assurance.AllowingRequirement :=
  { claim := a.claim, required := a.level.toStatus, subject := some a.subject,
    domain := some a.range, allowed := a.allowed }

/-- **Adoption** is exactly the product's allowing check. -/
def adopts (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  (Assurance.checkAllowing cs (asks.map Ask.toReq)).isEmpty

/-- The range asked of a claim, computed from bounds on the argument words: each interval on
the parameter name at its position, as `Lowering.range` does. -/
def rangeOf (params : List String) (intervals : List Assurance.Interval) : Assurance.Domain :=
  ⟨params.zip intervals⟩

/-- The reasons of the product for an ask that is not adopted. -/
def Ask.refusals (cs : List Assurance.Claim) (a : Ask) : List Assurance.Refusal :=
  a.toReq.toRequirement.refusals a.allowed cs

theorem Ask.toReq_allowed (a : Ask) : a.toReq.allowed = a.allowed := rfl

theorem Ask.toReq_required (a : Ask) : a.toReq.required = a.level.toStatus := rfl

/-- Adoption, as the product's judgement: every ask is satisfied under its own allowed
assumptions. -/
theorem adopts_iff {cs : List Assurance.Claim} {asks : List Ask} :
    adopts cs asks = true ↔
      ∀ a ∈ asks, a.toReq.toRequirement.SatisfiedAllowing a.allowed cs := by
  unfold adopts
  rw [List.isEmpty_iff, Assurance.checkAllowing_eq_nil_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

theorem adopts_one {cs : List Assurance.Claim} {a : Ask} :
    adopts cs [a] = true ↔ a.toReq.toRequirement.SatisfiedAllowing a.allowed cs := by
  rw [adopts_iff]; simp

/-- Explanation: an ask is adopted exactly when the product gives no reason against it. -/
theorem adopts_one_iff_refusals {cs : List Assurance.Claim} {a : Ask} :
    adopts cs [a] = true ↔ a.refusals cs = [] := by
  rw [adopts_one, Ask.refusals, Assurance.Requirement.refusals_eq_nil_iff]

/-- With no assumption allowed, adoption is the plain `Assurance.check`. -/
theorem adopts_iff_check {cs : List Assurance.Claim} {asks : List Ask}
    (h : ∀ a ∈ asks, a.allowed = []) :
    adopts cs asks = true ↔
      Assurance.check cs (asks.map fun a => a.toReq.toRequirement) = .met := by
  rw [adopts_iff, Assurance.check_met_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [h a ha, ← Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil]

/-- The status order above `proven`. -/
theorem proven_le {s : Assurance.Status} (h : Assurance.Status.proven ≤ s) : s = .proven := by
  cases s <;> first | rfl | exact absurd h (by decide)

theorem level_ne_refuted (l : Level) : l.toStatus ≠ .refuted := by
  cases l <;> decide

end RealizationEvidence
