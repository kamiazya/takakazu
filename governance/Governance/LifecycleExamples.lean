import Governance.Lifecycle

/-!
# Concrete traces of the lifecycle

The concrete traces of `Governance.Lifecycle`, in a module of their own so that each module
builds within the memory bound of `governance/check.sh`.
-/

namespace Governance

namespace Lifecycle

/-! ## Concrete traces

Non-vacuity: the guards can be met. A result for `model-kernel` with one piece of mechanical,
proven evidence for each requirement is eligible under `V6.policy`; it goes from researching
to admitted by incubation, and is placed by direct admission when it does not exist yet. With
the same kind of evidence for the requirements of `shared-math`, its request for `shared-math`
is eligible too (`sharedMath_eligible`), and placing it directly into `shared-math` is rejected
by the guard that `shared-math` admits by incubation only. The result is also rejected when
approved by an actor who is not authorized and when reassessed on its old evidence snapshot
after an invalidation; and reassessed at a new revision after an invalidation, it is eligible,
not admitted. -/

namespace Example

def result : ResultId := ⟨"example/kernel"⟩
def revision : Revision := ⟨"0123456789abcdef0123456789abcdef01234567", none⟩
/-- A new revision of the result. -/
def revision2 : Revision := ⟨"89abcdef0123456789abcdef0123456789abcdef", none⟩
def authorized (actor : String) : Bool := actor == "owner"

/-- A world after the first release 0.1, where the full rules apply. -/
def world : World := ⟨V6.policy, revision, "snapshot-1", false⟩
/-- The evidence changed: a new snapshot. -/
def changed : World := ⟨V6.policy, revision, "snapshot-2", false⟩
/-- The result changed: a new revision, with its evidence on a new snapshot. -/
def moved : World := ⟨V6.policy, revision2, "snapshot-2", false⟩
/-- The same world before the first release 0.1, where the delegation is in force. -/
def early : World := { world with beforeFirstRelease := true }

/-- A request of the result at `rev` for the destination of `dp`, with one piece of mechanical,
proven evidence for each requirement of `dp`. -/
def request (snapshot : String) (rev : Revision := revision)
    (dp : DestinationPolicy := V6.modelKernel) : Request where
  result := result
  revision := rev
  destination := dp.destination
  scope := "example scope"
  evidenceSnapshot := snapshot
  evidence := dp.requirements.map fun r =>
    { id := r.criterion.name, subject := result, revision := rev, claim := r.claim,
      evidenceClass := .mechanical, direction := .supports, status := .proven,
      scope := "example scope", source := "example", validation := .validated }

def record (actor : String) (snapshot : String) : AdmissionRecord where
  result := result
  revision := revision
  destination := .modelKernel
  policyVersion := V6.policy.version.version
  policyDigest := V6.policy.version.digest
  evidenceSnapshot := snapshot
  actor := actor
  decision := .approve
  reference := "review"

def pullRequest : PullRequest :=
  { result, destination := .modelKernel, head := revision, changesPolicy := false,
    changesEvaluator := false, changesOtherEvidence := false }

def researching : State := { result := result, stage := some .researching }
def absent : State := { result := result, stage := none }

def incubation : List (World × Event) :=
  [(world, .assess (request "snapshot-1")),
   (world, .approve (record "owner" "snapshot-1") pullRequest),
   (world, .admit pullRequest)]

/-- By incubation: researching, eligible, approved, admitted. -/
theorem incubation_admits : (run authorized researching incubation).map (·.stage) = some (some .admitted) := by
  decide

/-- By direct admission, into `model-kernel`. -/
theorem direct_admits : (run authorized absent
    [(world, .admitDirectly (request "snapshot-1") (record "owner" "snapshot-1") pullRequest)]).map
      (·.stage) = some (some .admitted) := by
  decide

/-- The request for `shared-math` is eligible, so the rejection below is the guard on the
admission mode, not the outcome. -/
theorem sharedMath_eligible :
    (request "snapshot-1" (dp := V6.sharedMath)).outcome V6.policy = .eligible := by
  decide

/-- Direct admission into `shared-math`, which admits by incubation only, is rejected, with an
eligible assessment, an authorized approval current for it and a clean pull request. -/
theorem sharedMath_direct_rejected :
    ({ record "owner" "snapshot-1" with destination := .sharedMath }).currentFor
      ((request "snapshot-1" (dp := V6.sharedMath)).assess V6.policy) authorized ∧
    (step authorized world absent
      (.admitDirectly (request "snapshot-1" (dp := V6.sharedMath))
        { record "owner" "snapshot-1" with destination := .sharedMath }
        { pullRequest with destination := .sharedMath })).isNone := by
  decide

/-- An approval by an actor who is not authorized is rejected. -/
example : (run authorized researching
    [(world, .assess (request "snapshot-1")),
     (world, .approve (record "agent" "snapshot-1") pullRequest)]).isNone := by
  decide

/-- After the evidence changed, the admitted result needs revalidation, a reassessment on the
old snapshot is rejected, and one on the new snapshot readmits it. -/
example : (run authorized researching (incubation ++ [(changed, .invalidate)])).map (·.stage) =
    some (some .needsRevalidation) := by
  decide

example : (run authorized researching
    (incubation ++ [(changed, .invalidate), (changed, .assess (request "snapshot-1"))])).isNone := by
  decide

/-- After the result changed to a new revision, an eligible reassessment of the new revision
does not keep it admitted: it is eligible, and needs a new approval and admission. -/
theorem revision_change_reapproves : (run authorized researching
    (incubation ++ [(moved, .invalidate), (moved, .assess (request "snapshot-2" revision2))])).map
      (·.stage) = some (some .eligible) := by
  decide

theorem revalidation_readmits : (run authorized researching
    (incubation ++ [(changed, .invalidate), (changed, .assess (request "snapshot-2"))])).map
      (·.stage) = some (some .admitted) := by
  decide

/-! The delegation before the first release 0.1: a request for `model-kernel` without evidence
for the judged criteria, which only an attestation of a maintainer meets, is insufficient. An
agent approves and admits it under the delegation, by a pull request with green CI, a reviewer
other than its author and its gaps stated; the same trace is rejected after the first release,
with the reviewer the author, and with the gaps not stated. -/

/-- The request without evidence for the judged criteria (those met by `assumed`). -/
def judgedOpen : Request :=
  { request "snapshot-1" with
    evidence := (request "snapshot-1").evidence.filter fun ev =>
      !(V6.modelKernel.requirements.filter (·.meetsWith.contains .assumed)).any
        (·.criterion.name == ev.id) }

/-- A pull request by an agent, reviewed by another, with green CI and the gaps stated. -/
def delegatedPullRequest : PullRequest :=
  { pullRequest with
    author := "agent", reviewer := "reviewer", reviewedAt := some revision, ciGreen := true
    ciAssessedAt := some revision
    statedGaps := (judgedOpen.assess V6.policy).gaps.map fun g => (g.criterion, g.reason) }

def delegated (w : World) (pr : PullRequest) : List (World × Event) :=
  [(w, .assess judgedOpen), (w, .approve (record "agent" "snapshot-1") pr), (w, .admit pr)]

/-- The request has gaps: the judged criteria are unknown. -/
theorem delegated_insufficient : judgedOpen.outcome V6.policy = .insufficient ∧
    (judgedOpen.assess V6.policy).gaps.length = 6 := by
  decide

/-- Before the first release, the delegation approves and admits it. -/
theorem delegated_admits :
    (run authorized researching (delegated early delegatedPullRequest)).map (·.stage) =
      some (some .admitted) := by
  decide

/-- After the first release, the same trace is rejected. -/
theorem delegated_rejected_after_release :
    (run authorized researching (delegated world delegatedPullRequest)).isNone := by
  decide

/-- A review by the author is not independent: rejected. -/
theorem delegated_rejected_of_self_review :
    (run authorized researching
      (delegated early { delegatedPullRequest with reviewer := "agent" })).isNone := by
  decide

/-- A pull request that cites the `placement report` of an earlier head: rejected. -/
theorem delegated_rejected_of_stale_head :
    (run authorized researching
      (delegated early { delegatedPullRequest with ciAssessedAt := some revision2 })).isNone := by
  decide

/-- A pull request that cites no `placement report` run: rejected. -/
theorem delegated_rejected_without_ci_assessment :
    (run authorized researching
      (delegated early { delegatedPullRequest with ciAssessedAt := none })).isNone := by
  decide

/-- An approval record for another revision than the head the pull request places, with the
assessment of CI at that head: rejected by `binds` (the record does not bind to the head), not by
the check of `ciAssessedAt`. -/
theorem delegated_rejected_of_other_revision :
    (run authorized researching
      [(early, .assess judgedOpen), (early, .approve { record "agent" "snapshot-1" with revision := revision2 }
        delegatedPullRequest), (early, .admit delegatedPullRequest)]).isNone := by
  decide

/-- A pull request that does not state the gaps of the assessment: rejected. -/
theorem delegated_rejected_of_unstated_gaps :
    (run authorized researching
      (delegated early { delegatedPullRequest with statedGaps := [] })).isNone := by
  decide

/-- An approval made under the delegation before the first release does not admit after it:
the result is approved before the release, and the `admit` in a world after it is rejected. -/
theorem delegated_approval_expires :
    (run authorized researching ((delegated early delegatedPullRequest).take 2)).map (·.stage) =
      some (some .approved) ∧
    (run authorized researching ((delegated early delegatedPullRequest).take 2 ++
      [(world, .admit delegatedPullRequest)])).isNone := by
  decide

/-- A placement under the delegation, invalidated after the first release (the evidence
changed), needs revalidation and its approval record is not a maintainer's: the premises of
`revalidate_not_admitted_of_delegated`. An eligible reassessment on the same basis, which keeps
a maintainer's placement admitted (`revalidation_readmits`), leaves it eligible. -/
theorem delegated_revalidation_needs_maintainer :
    (run authorized researching (delegated early delegatedPullRequest ++
      [(changed, .invalidate)])).map
        (fun s => (s.stage, s.placement.map fun p => byMaintainer authorized p.record p.assessment)) =
      some (some .needsRevalidation, some false) ∧
    (run authorized researching (delegated early delegatedPullRequest ++
      [(changed, .invalidate), (changed, .assess (request "snapshot-2"))])).map (·.stage) =
      some (some .eligible) := by
  decide

/-! A delegated pull request may add one unit to `governance/units/`: the unit of the result
it places. It may not change an existing unit, add two units or add the unit of another result;
and a maintainer's approval, or the full rules after the first release, do not cover a unit added
alongside the placement. -/

/-- Another result, whose unit a pull request might add. -/
def otherResult : ResultId := ⟨"example/other"⟩

/-- The delegated pull request that also adds the unit of the result it places. -/
def withOwnUnit : PullRequest := { delegatedPullRequest with unitsAdded := [result] }

/-- Before the first release, a delegated pull request that adds only its own unit is approved
and admitted. -/
theorem delegated_admits_with_own_unit :
    (run authorized researching (delegated early withOwnUnit)).map (·.stage) =
      some (some .admitted) := by
  decide

/-- Adding the unit of another result: rejected. -/
theorem delegated_rejected_of_other_unit :
    (run authorized researching
      (delegated early { delegatedPullRequest with unitsAdded := [otherResult] })).isNone := by
  decide

/-- Adding two units, its own among them: rejected. -/
theorem delegated_rejected_of_two_units :
    (run authorized researching
      (delegated early { withOwnUnit with unitsAdded := [result, otherResult] })).isNone := by
  decide

/-- Changing an existing unit, besides adding its own: rejected. -/
theorem delegated_rejected_of_changed_unit :
    (run authorized researching
      (delegated early { withOwnUnit with changesUnits := true })).isNone := by
  decide

/-- A maintainer's approval of an eligible result does not cover its own unit added alongside
the placement: rejected after the first release, and before it too when the pull request does
not meet the conditions of the delegation. -/
theorem maintainer_rejected_of_own_unit :
    (run authorized researching
      [(world, .assess (request "snapshot-1")),
       (world, .approve (record "owner" "snapshot-1") { pullRequest with unitsAdded := [result] })]
      ).isNone ∧
    (run authorized researching
      [(early, .assess (request "snapshot-1")),
       (early, .approve (record "owner" "snapshot-1") { pullRequest with unitsAdded := [result] })]
      ).isNone := by
  decide

/-! Target-specific implementation of a new backend (version 6): the delegated pull request,
otherwise as above, that also puts such code on `main` is rejected before the first release;
the same placement by a maintainer's approval of an eligible assessment is admitted, before the
first release and after it. -/

/-- The delegated pull request that also puts target-specific implementation of a new backend
on `main`: rejected. -/
theorem delegated_rejected_of_new_target :
    (run authorized researching
      (delegated early { delegatedPullRequest with newTargetCode := true })).isNone := by
  decide

/-- The same code placed by a maintainer's approval: admitted, in either world. -/
theorem maintainer_admits_new_target :
    (run authorized researching
      [(early, .assess (request "snapshot-1")),
       (early, .approve (record "owner" "snapshot-1") { pullRequest with newTargetCode := true }),
       (early, .admit { pullRequest with newTargetCode := true })]).map (·.stage) =
      some (some .admitted) ∧
    (run authorized researching
      [(world, .assess (request "snapshot-1")),
       (world, .approve (record "owner" "snapshot-1") { pullRequest with newTargetCode := true }),
       (world, .admit { pullRequest with newTargetCode := true })]).map (·.stage) =
      some (some .admitted) := by
  decide

/-- A decision of the owner to retain the result. -/
def retainDecision : DecisionRecord := { result, actor := "owner", reference := "decision" }

/-- A result that the owner retained is not moved by the delegation: reassessed, it is
evaluated, and the delegated approval is rejected. -/
theorem delegated_rejected_of_retained :
    (run authorized researching
      [(early, .retain retainDecision "experiments/example/README.md"),
       (early, .assess judgedOpen)]).map (·.stage) = some (some .evaluated) ∧
    (run authorized researching
      ((early, .retain retainDecision "experiments/example/README.md") ::
        delegated early delegatedPullRequest)).isNone := by
  decide

end Example

end Lifecycle

end Governance
