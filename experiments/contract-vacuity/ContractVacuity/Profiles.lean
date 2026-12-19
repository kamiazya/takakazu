import ContractVacuity.Policy
import ContractVacuity.Controls

/-!
# The policies on the negative controls

The default and the strict policy on one claim per specification of
`ContractVacuity.Controls`, each `proven` (each is sound for some function:
`*_sound_zero` for the vacuous ones, `others_sound` for the others), with exactly what
each policy reports (`controls_default`, `controls_strict`). The empty profile is met by
the default policy, rejected by the strict policy unless marked intended
(`empty_default`, `empty_strict`, `empty_strict_intended`).
-/

open Evident.Verification.Assurance

namespace ContractVacuity.Controls

/-- One `proven` claim per specification: a soundness proof exists for each. -/
def claims : List Claim :=
  ["step", "unsatPre", "truePost", "emPost", "preImplied", "narrowPre", "halfPre",
    "offByOnePost"].map fun id => ⟨id, .proven, s!"soundness of {id}", "", [], [], none, none⟩

/-- Every specification that has a certificate. The vacuous ones have none
(`Certificate.not_vacuous`). -/
def certified : List Certified := [
  ⟨"step", _, _, stepCertificate⟩,
  ⟨"narrowPre", _, _, narrowPreCertificate⟩,
  ⟨"halfPre", _, _, halfPreCertificate⟩,
  ⟨"offByOnePost", _, _, offByOnePostCertificate⟩]

/-- Every claim required `proven`. -/
def requirements : Profile := claims.map fun c => ⟨c.id, .proven, none, none⟩

/-- Every claim required `proven`, each with a non-vacuity requirement of proven
coverage; adequacy not required. -/
def profile : StrictProfile :=
  ⟨requirements, claims.map fun c => ⟨c.id, .proven, .unknown⟩, false⟩

/-- The default policy accepts every control. -/
theorem controls_default : check claims requirements = .met := by decide

/-- The strict policy rejects the four vacuous specifications and the two whose coverage
is not proven, and accepts `step` and `offByOnePost`. -/
theorem controls_strict : strictFailures claims certified profile =
    ["unsatPre", "truePost", "emPost", "preImplied", "narrowPre", "halfPre"].map
      fun id => .noCertificate ⟨id, .proven, .unknown⟩ := by
  decide

/-- With tested coverage enough, `halfPre` is accepted: the policy says what was required,
and a test of 256 states is what it got. -/
theorem controls_strict_tested : strictFailures claims certified
      ⟨requirements, [⟨"halfPre", .tested, .unknown⟩], false⟩ = [] := by
  decide

/-- With a review of adequacy required, `offByOnePost` is rejected until it is reviewed,
and accepted once it is, whether or not the review was right. -/
theorem controls_strict_reviewed :
    strictFailures claims certified
        ⟨requirements, [⟨"offByOnePost", .proven, .assumed⟩], false⟩ =
      [.noCertificate ⟨"offByOnePost", .proven, .assumed⟩] ∧
    strictFailures claims (certified ++ [⟨"offByOnePost", _, _, offByOnePostReviewed⟩])
        ⟨requirements, [⟨"offByOnePost", .proven, .assumed⟩], false⟩ = [] := by
  decide

/-- A non-vacuity requirement on a claim that the profile does not require is reported. -/
theorem controls_not_required : strictFailures claims certified
      ⟨[], [⟨"step", .proven, .unknown⟩], true⟩ =
    [.notRequired ⟨"step", .proven, .unknown⟩] := by
  decide

/-- The default policy accepts the empty profile. -/
theorem empty_default : check claims [] = .met := default_empty claims

/-- The strict policy rejects the empty profile unless it is marked intended. -/
theorem empty_strict : strictFailures claims certified ⟨[], [], false⟩ = [.emptyProfile] := by
  decide

theorem empty_strict_intended : strictFailures claims certified ⟨[], [], true⟩ = [] := by
  decide

end ContractVacuity.Controls
