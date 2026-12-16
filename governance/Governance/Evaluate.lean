import Governance.Policy
import Governance.Canon

/-!
# The evaluation of the placement policy

The executable checker of `docs/placement-policy.md` (Assessment): given a policy, a
destination and the evidence about one result at one revision, it computes, for every
mandatory requirement, whether it is met or a gap and why, the structural problems of the
input, and the overall outcome. Everything here is a total, Boolean computation; what it
means is stated separately, as propositions, in `Governance.Spec`, and the theorems there
prove that the two agree.

The policy is a parameter, so that the theorems hold of every policy; the command
(`Assess.lean`) only ever evaluates `V6.policy`, compiled in, never a policy read from its
input.
-/

namespace Governance

open Evident.Verification.Assurance (Status)

/-- What an assessment is asked about: one result, at one revision, for one destination, on
one scope, with the evidence of one snapshot. Observations are carried into the report and
never decide anything. -/
structure Request where
  result : ResultId
  revision : Revision
  destination : Destination
  /-- The scope the assessment is for (a domain and a target). Evidence on another scope is
  neither support nor opposition. -/
  scope : String
  evidenceSnapshot : String
  evidence : List EvidenceRef
  observations : List String := []
  deriving Repr

namespace Request

variable (q : Request)

/-- The evidence is about the claim of the requirement. -/
def about (r : Requirement) (e : EvidenceRef) : Bool := e.claim == r.claim

/-- The evidence is bound to this result and revision, and was validated. -/
def bound (e : EvidenceRef) : Bool :=
  e.subject == q.result && e.revision == q.revision && e.validation == .validated

/-- Evidence about the requirement that is not bound: unverified, invalid, or about another
result or revision. It makes the requirement a gap of reason `invalidEvidence`. -/
def stale (r : Requirement) (e : EvidenceRef) : Bool := about r e && !q.bound e

/-- Valid evidence for the requirement: about its claim, bound, and on the request's scope. -/
def valid (r : Requirement) (e : EvidenceRef) : Bool :=
  about r e && q.bound e && e.scope == q.scope

def supports (r : Requirement) (e : EvidenceRef) : Bool :=
  q.valid r e && e.direction == .supports

def opposes (r : Requirement) (e : EvidenceRef) : Bool :=
  q.valid r e && e.direction == .opposes

end Request

/-- The evidence meets the requirement: its class is accepted, and its status is at least
one of the statuses that meet the requirement. -/
def Requirement.meets (r : Requirement) (e : EvidenceRef) : Bool :=
  r.accepts.contains e.evidenceClass && r.meetsWith.any (fun m => m.ble e.status)

/-- Whether the claim of a piece of evidence is the claim of some requirement of the policy. -/
def Policy.knownClaim (P : Policy) (e : EvidenceRef) : Bool :=
  P.destinations.any fun d => d.requirements.any fun r => r.claim == e.claim

namespace Request

variable (q : Request)

/-- The information state of the requirement: whether some valid evidence supports it, and
whether some valid evidence opposes it (of any class: opposition is never ignored for being
of a class the requirement does not accept). -/
def support (r : Requirement) : Support :=
  ⟨q.evidence.any (q.supports r), q.evidence.any (q.opposes r)⟩

/-- Whether the requirement is a gap, and why; `none` when it is met. -/
def judge (r : Requirement) : Option GapReason :=
  if q.evidence.any (q.stale r) then some .invalidEvidence
  else match (q.support r).state with
    | .unknown => some .unknown
    | .refuted => some .refuted
    | .conflicting => some .conflicting
    | .supported =>
      if q.evidence.any (fun e => q.supports r e && r.meets e) then none else some .insufficient

/-- The identifiers of the evidence that bears on a gap, canonical: the stale evidence for
`invalidEvidence`, the valid evidence otherwise. -/
def gapEvidence (r : Requirement) : GapReason → List String
  | .invalidEvidence => Canon.canon ((q.evidence.filter (q.stale r)).map (·.id))
  | _ => Canon.canon ((q.evidence.filter (q.valid r)).map (·.id))

/-- The gaps of a list of requirements, in the order of the requirements. -/
def gapsOf (rs : List Requirement) : List Gap :=
  rs.filterMap fun r => (q.judge r).map fun g => ⟨r.criterion, g, q.gapEvidence r g⟩

/-- The policies of the request's destination. A well-formed policy has exactly one. -/
def policiesFor (P : Policy) : List DestinationPolicy :=
  P.destinations.filter (·.destination == q.destination)

/-- The requirements of the request's destination, when it has exactly one policy. -/
def requirementsIn (P : Policy) : List Requirement :=
  match q.policiesFor P with
  | [d] => d.requirements
  | _ => []

/-- The structural problems of the input, which make the outcome `invalid` whatever the
evidence says: a malformed policy, a destination without exactly one policy, duplicate
evidence identifiers, and evidence about a claim the policy does not know (listed
canonically, so that the list does not depend on the order of the evidence). -/
def structural (P : Policy) : List String :=
  (if P.wellFormed then [] else ["the policy is not well formed"]) ++
  (match q.policiesFor P with
    | [_] => []
    | _ => [s!"the destination {q.destination.id} does not have exactly one policy"]) ++
  (if nodup (q.evidence.map (·.id)) then [] else ["evidence identifiers are not unique"]) ++
  Canon.canon ((q.evidence.filter (!P.knownClaim ·)).map fun e =>
    s!"evidence {e.id} is about the claim {e.claim.name}, which the policy does not know")

/-- The overall outcome, by precedence: invalid, conflicting, refuted, insufficient,
eligible. It summarises the gaps and never replaces them. -/
def outcomeOf (structural : List String) (gaps : List Gap) : Outcome :=
  let rs := gaps.map (·.reason)
  if !structural.isEmpty || rs.contains .invalidEvidence then .invalid
  else if rs.contains .conflicting then .conflicting
  else if rs.contains .refuted then .refuted
  else if !rs.isEmpty then .insufficient
  else .eligible

/-- The outcome of the request under a policy. -/
def outcome (P : Policy) : Outcome :=
  outcomeOf (q.structural P) (q.gapsOf (q.requirementsIn P))

/-- The assessment of the request under a policy. -/
def assess (P : Policy) : Assessment where
  result := q.result
  revision := q.revision
  destination := q.destination
  policy := P.version
  evidenceSnapshot := q.evidenceSnapshot
  gaps := q.gapsOf (q.requirementsIn P)
  structural := q.structural P
  observations := q.observations
  outcome := q.outcome P

end Request

/-- An approval is current for an assessment when the assessment is eligible, the record
approves, it is bound to the same result, revision, destination, policy version and digest
and evidence snapshot, and its actor is authorized. A record that differs in any of them is
stale. -/
def AdmissionRecord.currentFor (rec : AdmissionRecord) (a : Assessment)
    (authorized : String → Bool) : Bool :=
  a.outcome == .eligible && rec.decision == .approve && rec.result == a.result &&
    rec.revision == a.revision && rec.destination == a.destination &&
    decide (rec.policyVersion = a.policy.version) && rec.policyDigest == a.policy.digest &&
    rec.evidenceSnapshot == a.evidenceSnapshot &&
    authorized rec.actor

end Governance
