import Evident.Verification.Assurance

/-!
# The domain model of the placement policy

This module gives the vocabulary of `docs/placement-policy.md` as Lean types: what is
assessed (a versioned result), where it may go (a destination), what a destination requires
(criteria and requirements), what supports or opposes a requirement (evidence), and what an
assessment and an admission record. It contains definitions only. The policy itself, as
data, is `Governance.Policy`; its evaluation and the theorems about it are separate.

The statuses and their precedence are those of evident-std (`Evident.Verification.Assurance.Status`):
a requirement names the statuses that meet it, and a piece of evidence meets it when its
status is at least one of them.

Nothing here is trusted to be true of the repository: the types describe the facts that a
collector supplies. Whether those facts are true is outside the model.
-/

namespace Governance

open Evident.Verification.Assurance (Status)

/-- A stable identifier of a result: `<experiment>/<unit>` for a result of an experiment
(for example `prefix-xor/composition`), or a path-like name for a result outside `experiments/`.
It does not change when the result moves. -/
structure ResultId where
  name : String
  deriving DecidableEq, Repr

/-- An immutable revision of a result: a commit of the repository, optionally narrowed by a
digest of the result's files at that commit. -/
structure Revision where
  commit : String
  digest : Option String := none
  deriving DecidableEq, Repr

/-- The identifier of a claim, as in an experiment's manifest or a criterion's proposition. -/
structure ClaimId where
  name : String
  deriving DecidableEq, Repr

/-- The identifier of a criterion of the policy (for example `common.mission`). -/
structure CriterionId where
  name : String
  deriving DecidableEq, Repr

/-- A version of the policy, with the digest of its normative text and data. -/
structure PolicyVersion where
  version : Nat
  digest : String
  deriving DecidableEq, Repr

/-- Where a result may go. Destinations are alternatives, not a ranking: a model staying a
model, or a negative result being retained, is a placement like any other. -/
inductive Destination where
  /-- Shared compilation semantics, checked IR, generic transformation or lowering. -/
  | evidentcCore
  /-- Generator-independent contract and assurance semantics. -/
  | evidentStdCore
  /-- Reusable mathematical definitions, laws and proofs (mathlib allowed). -/
  | sharedMath
  /-- A specific mathematical problem and its computational realization. -/
  | modelKernel
  /-- A reusable verification or checking responsibility. -/
  | testInfrastructure
  /-- An existing upstream capability, used through a documented adapter. -/
  | externalIntegration
  /-- A record of the research: question, result or counterexample, and why it stays. -/
  | retain
  deriving DecidableEq, Repr

/-- The stable name of a destination, as in the policy document and in reports. -/
def Destination.id : Destination → String
  | .evidentcCore => "evidentc-core"
  | .evidentStdCore => "evident-std-core"
  | .sharedMath => "shared-math"
  | .modelKernel => "model-kernel"
  | .testInfrastructure => "test-infrastructure"
  | .externalIntegration => "external-integration"
  | .retain => "retain"

/-- Every destination, in the order of the policy document. -/
def Destination.all : List Destination :=
  [.evidentcCore, .evidentStdCore, .sharedMath, .modelKernel, .testInfrastructure,
    .externalIntegration, .retain]

/-- The three kinds of evidence. They are kept apart because they establish different
things: a mechanical fact is computed from the repository at a revision, empirical evidence
is observed on a stated scope, and an attestation establishes that an authorized person
approved a proposition (not that the proposition is a theorem). -/
inductive EvidenceClass where
  /-- Dependency closure, build, proof-checker result, content hash. -/
  | mechanical
  /-- Scoped tests, benchmarks, observed reuse. -/
  | empirical
  /-- An authenticated decision of a maintainer or an authorized reviewer. -/
  | attestation
  deriving DecidableEq, Repr

/-- Whether a piece of evidence supports or opposes its claim. -/
inductive Direction where
  | supports
  | opposes
  deriving DecidableEq, Repr

/-- Whether a piece of evidence was validated against its source. An unverified reference,
or an agent's assertion alone, is not valid support. -/
inductive Validation where
  /-- Checked against its source at the stated revision. -/
  | validated
  /-- Not checked. -/
  | unverified
  /-- Checked and found not to hold (a failed proof attempt, a check that did not run). This
  is not a refutation of the claim. -/
  | invalid
  deriving DecidableEq, Repr

/-- A reference to one piece of evidence about one claim of one result at one revision.
`source` locates it: a path and a theorem name, a check and its job, an issue or pull
request. `scope` states the domain and target it covers; differing scopes are not a
contradiction. -/
structure EvidenceRef where
  id : String
  subject : ResultId
  revision : Revision
  claim : ClaimId
  evidenceClass : EvidenceClass
  direction : Direction
  status : Status
  scope : String
  source : String
  validation : Validation
  assumptions : List String := []
  deriving Repr

/-- One mandatory requirement of a destination: the criterion, the proposition it asks for,
the evidence classes it accepts, and the statuses that meet it (a status at least one of
them). A requirement with no accepted status is malformed. -/
structure Requirement where
  criterion : CriterionId
  claim : ClaimId
  accepts : List EvidenceClass
  meetsWith : List Status
  deriving Repr

/-- A criterion that does not apply to a destination, with the reason the policy gives.
Not applicable is decided by the policy, never by the submitter, and is distinct from
unknown. -/
structure NotApplicable where
  criterion : CriterionId
  reason : String
  deriving Repr

/-- How a result may enter a destination. By incubation, a result starts in an experiment
and moves once eligible and approved; by direct admission, the pull request that creates the
result places it, when every mandatory requirement is already met and a maintainer approves
that pull request. -/
inductive Admission where
  | incubation
  | directOrIncubation
  | direct
  deriving DecidableEq, Repr

/-- The name of an admission mode, as in the Admission column of the policy document. -/
def Admission.id : Admission → String
  | .incubation => "Incubation"
  | .directOrIncubation => "Direct or incubation"
  | .direct => "Direct"

/-- The policy of one destination: how a result may enter it, its mandatory requirements,
the criteria that do not apply and why, and optional objectives that guide proposals but
never decide eligibility. A managed destination with no mandatory requirement is
malformed. -/
structure DestinationPolicy where
  destination : Destination
  admission : Admission
  requirements : List Requirement
  notApplicable : List NotApplicable
  objectives : List CriterionId := []
  deriving Repr

/-- A criterion of the policy: its identifier and the text of the policy document. -/
structure Criterion where
  id : CriterionId
  title : String
  deriving Repr

/-- A version of the policy: its criteria and the policy of every destination. -/
structure Policy where
  version : PolicyVersion
  criteria : List Criterion
  destinations : List DestinationPolicy
  deriving Repr

/-- The information state of one requirement: whether some valid evidence supports it and
whether some valid evidence opposes it. It is not a claim status: it records what is known,
so that unknown, supported, refuted and conflicting stay distinct. -/
structure Support where
  positive : Bool
  negative : Bool
  deriving DecidableEq, Repr

/-- The four information states of `Support`. -/
inductive SupportState where
  | unknown
  | supported
  | refuted
  | conflicting
  deriving DecidableEq, Repr

def Support.state : Support → SupportState
  | ⟨false, false⟩ => .unknown
  | ⟨true, false⟩ => .supported
  | ⟨false, true⟩ => .refuted
  | ⟨true, true⟩ => .conflicting

/-- Why a requirement is a gap. -/
inductive GapReason where
  /-- No valid evidence either way. -/
  | unknown
  /-- Valid supporting evidence exists, but none of an accepted class and status. -/
  | insufficient
  /-- Valid opposing evidence and no valid support. -/
  | refuted
  /-- Valid evidence both ways, unresolved. -/
  | conflicting
  /-- Evidence for this requirement that is unverified, invalid, or bound to another
  revision, result or claim. -/
  | invalidEvidence
  deriving DecidableEq, Repr

/-- An unmet mandatory requirement, with the evidence that bears on it. -/
structure Gap where
  criterion : CriterionId
  reason : GapReason
  evidence : List String
  deriving Repr

/-- The overall outcome of an assessment, in order of precedence: an invalid input decides
over a conflict, a conflict over a refutation, a refutation over insufficient evidence.
The outcome never replaces the list of gaps. -/
inductive Outcome where
  | invalid
  | conflicting
  | refuted
  | insufficient
  | eligible
  deriving DecidableEq, Repr

/-- The assessment of one result at one revision for one destination, under one policy
version and one evidence snapshot. Eligibility is not authorization and not placement. -/
structure Assessment where
  result : ResultId
  revision : Revision
  destination : Destination
  policy : PolicyVersion
  evidenceSnapshot : String
  gaps : List Gap
  structural : List String
  observations : List String
  outcome : Outcome
  deriving Repr

/-- A decision of an authorized person about a placement. -/
inductive Decision where
  | approve
  | reject
  deriving DecidableEq, Repr

/-- An approval or rejection, bound to everything it was given: the exact revision, the
destination, the policy version and digest, the evidence snapshot and the actor. A change to
any of them makes the record stale. -/
structure AdmissionRecord where
  result : ResultId
  revision : Revision
  destination : Destination
  policyVersion : Nat
  policyDigest : String
  evidenceSnapshot : String
  actor : String
  decision : Decision
  reference : String
  deriving Repr

/-- The lifecycle of a result. Research, eligibility and placement are separate: a result
can be eligible and not approved, approved and not yet admitted, or admitted and stale. -/
inductive Lifecycle where
  | researching
  | evaluated
  | eligible
  | approved
  | admitted
  | needsRevalidation
  | retained
  | withdrawn
  deriving DecidableEq, Repr

/-- The events that move a result between lifecycle states, as named in the policy
document. Which transitions are allowed, and under which guards, is part of the policy
(`docs/placement-policy.md`, Lifecycle and authority): `assess` leads to `evaluated` or
`eligible` by the assessment's outcome, so becoming eligible is not an event of its own. -/
inductive LifecycleEvent where
  | assess
  | approve
  | admit
  /-- Placement by the pull request that creates the result, where the destination allows it. -/
  | admitDirectly
  | invalidate
  | retain
  | withdraw
  deriving DecidableEq, Repr

end Governance
