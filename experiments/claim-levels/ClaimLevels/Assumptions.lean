import Evidentc.Claim

/-!
# (a) Composing proofs with different preconditions

A precondition of a proof is recorded as a named assumption of its claim
(`Evident.Verification.Assurance.Claim.assumptions`). Two claims are composed by `derive`, so
the composition carries everything each part carries (`Claim.carried`: its assumptions, and
its own id when it is `assumed`).

* `mem_compose_assumptions`: an assumption of the composition is exactly one that a part
  carries; composition never drops a precondition and adds none.
* `compose_not_meets`: a requirement that does not allow a precondition of either part is not
  met by the composition, whatever the statuses.

What it does not see: a precondition is a name, not a proposition. Two contradictory
preconditions compose without complaint (the control below), and the precondition of the
second stage is about its own input, the first stage's output, which a name does not say.
-/

namespace ClaimLevels.Assumptions

open Evident.Verification.Assurance (Claim Status derive combineAssumptions SupportRequirement
  mem_combineAssumptions)

/-- A claim with status `status` that rests on the preconditions `pre`. -/
def underPre (id : String) (status : Status) (pre : List String) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := pre }

/-- The composition `id` of two claims: `derive` of both. -/
def compose (id : String) (c₁ c₂ : Claim) : Claim :=
  derive id s!"{c₁.id} then {c₂.id}" "" [c₁, c₂]

/-- The assumptions of a composition are exactly what its parts carry. -/
theorem mem_compose_assumptions {id a : String} {c₁ c₂ : Claim} :
    a ∈ (compose id c₁ c₂).assumptions ↔ a ∈ c₁.carried ∨ a ∈ c₂.carried := by
  simp only [compose, derive, mem_combineAssumptions, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left]

/-- Composition never drops a precondition of either part. -/
theorem compose_keeps {id a : String} {c₁ c₂ : Claim}
    (h : a ∈ c₁.assumptions ∨ a ∈ c₂.assumptions) : a ∈ (compose id c₁ c₂).assumptions := by
  apply mem_compose_assumptions.2
  simp only [Claim.carried, List.mem_append]
  exact h.imp .inr .inr

/-- A requirement that does not allow a precondition of either part is not met by the
composition. -/
theorem compose_not_meets {id a : String} {c₁ c₂ : Claim} {r : SupportRequirement}
    (h : a ∈ c₁.assumptions ∨ a ∈ c₂.assumptions) (ha : a ∉ r.allowed) :
    ¬ r.Meets (compose id c₁ c₂).support := fun hm =>
  ha (hm.2 a (by simp only [Claim.support, Claim.carried, List.mem_append]
                 exact .inr (compose_keeps h)))

/-! ## Controls -/

/-- A q stage, proven only where WGSL specifies the accuracy of a division. -/
def qStage : Claim := underPre "q_within_bound" .proven ["divisor_in_wgsl_range"]

/-- A reflectance stage, proven only when subnormals are not flushed. -/
def reflectStage : Claim := underPre "reflectance_within_bound" .proven ["no_flush_to_zero"]

def composed : Claim := compose "two_stage_within_bound" qStage reflectStage

#guard composed.assumptions = ["divisor_in_wgsl_range", "no_flush_to_zero"]
#guard composed.status == .proven

/-- Negative control: a requirement that allows only `no_flush_to_zero` is unmet. -/
theorem composed_unmet_without_range :
    ¬ ({ conclusion := "two_stage_within_bound", required := .proven,
         allowed := ["no_flush_to_zero"] } : SupportRequirement).Meets composed.support := by
  rw [← SupportRequirement.meets_iff]; decide

#guard ({ conclusion := "two_stage_within_bound", required := .proven,
          allowed := ["no_flush_to_zero", "divisor_in_wgsl_range"] } :
          SupportRequirement).meets composed.support
-- Each part alone meets the requirement that allows its own precondition.
#guard ({ conclusion := "q_within_bound", required := .proven,
          allowed := ["divisor_in_wgsl_range"] } : SupportRequirement).meets qStage.support

-- Limit: contradictory preconditions compose and are reported as names only.
#guard (compose "vacuous" (underPre "pos" .proven ["x_positive"])
          (underPre "nonpos" .proven ["x_nonpositive"])).assumptions =
        ["x_positive", "x_nonpositive"]

end ClaimLevels.Assumptions
