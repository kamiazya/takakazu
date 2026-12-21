import Governance.Properties

/-!
# The lifecycle of a result as a transition system

`docs/placement-policy.md` (Lifecycle and authority) states the states of a result, the
events that move it and the guard of every transition. This module gives that table as a
function, `Lifecycle.step`, that returns `none` for a transition whose guard fails, and proves
of every finite trace from an initial state:

* every admitted result has an admission: an approval record bound to the assessment it was
  admitted on (same result, revision, destination, policy version and digest, evidence
  snapshot), placed by a pull request of exactly that revision and destination that changes
  neither the policy, the evaluator nor the evidence of another result (of
  `governance/units/` it may add the unit of the result it places, and only under the
  delegation, `unitAllowed`); its present assessment
  is at the revision and under the policy version and digest of that approval record, and
  current for the world of the step that entered `admitted`; and either the record was a
  maintainer's approval (an eligible assessment, an authorized actor) and the present
  assessment is eligible, or that step was before the first release 0.1 and the pull request
  met the conditions of the delegation (`admitted_safe`, `newly_admitted`);
* in worlds after the first release 0.1, a result that is not validated (researching,
  evaluated, needs revalidation, retained or withdrawn) becomes eligible, approved or admitted
  again only through an `assess` of that result at the current revision and evidence snapshot
  under the current policy, with outcome eligible (`validated_requires_assess`,
  `needsRevalidation_requires_assess`); before it, also by an `approve` of an evaluated result
  on its present, current assessment under the delegation (`step_validated_early`);
* a result with a retain record is approved and placed only by a maintainer's approval, and a
  placement into `retain` is a maintainer's (`retained_by_maintainer`,
  `retain_placed_by_maintainer`): the delegation does not cover the decision to retain;
* the bypass transitions are rejected (the theorems `*_rejected*` below). Of these,
  `step_admitted_from`, `step_approved_from`, `admit_rejected_of_stale`,
  `admit_rejected_of_other_pull_request` and `admit_rejected_of_unauthorized` (an approval
  under the delegation, admitted after the first release) reject transitions that a trace from
  an initial state can attempt. `admit_rejected_of_revision`, `_of_policy`, `_of_snapshot` and
  `approve_rejected_of_assessment` concern states that no trace from an initial state
  reaches: in every reachable state an approved result's approval record binds its
  assessment, and an eligible result's assessment is eligible (`Inv.approved`,
  `Inv.eligible`). They show that `admit` and `approve` check those guards again themselves,
  as defense in depth.

The delegation before the first release 0.1 (`docs/placement-policy.md`, Before 0.1): in a world
with `beforeFirstRelease`, `approve`, `admit` and `admit directly` are also authorized, instead
of by a maintainer's approval, by an approval record of any actor (an agent) for a pull request
that meets the conditions of the delegation for the assessment (`PullRequest.delegates`): its
destination is not `retain`, its outcome is eligible or insufficient (never invalid,
conflicting or refuted), the required checks of CI passed, a reviewer other than the author
found no blocking problem at the head revision, the assessment is the one that CI's `placement
report` job made for the pull request's current head (run on its merge commit) and the pull
request cites by the link to that run, the pull request states exactly the gaps of the
assessment, and it puts no target-specific implementation of a new backend on `main` (policy
version 6, `*_of_newTargetCode`); and the result has no retain record. Only such a pull request may add a unit to
`governance/units/`, and only the unit of the result it places (`PullRequest.clean`,
`unitAllowed`, `units_of_clean`, `approve_rejected_of_*unit*`). The assessment is the same computation as
always: the delegation changes who may place a result, not what the evidence shows. After the
first release only a maintainer's approval authorizes (`*_rejected_of_unauthorized`), and a
placement made under the delegation is not kept by a reassessment
(`revalidate_not_admitted_of_delegated`).

The states and events are `Governance.Lifecycle` and `Governance.LifecycleEvent` of
`Governance.Model`, with the document's names; the assessment, its eligibility and the
currency of an approval are those of `Governance.Evaluate` (`Request.assess`,
`AdmissionRecord.currentFor`), not redefined here.

What the model takes as given (Trust boundaries): the world of each step (the policy in force,
the result's revision and evidence snapshot, whether the first release 0.1 has been made) as
reported by the collector, the set of authorized actors (an agent is never in it), and what a
pull request changes, who wrote and reviewed it and at which revision, whether its CI passed,
whether the assessment it carries is the one CI produced, and which gaps it states. In
particular, the model does not tell a reviewer that did not write the change from one that did
beyond comparing their names: all pull requests come from one account, so that is a recorded
process rule (`docs/placement-policy.md`, Before 0.1), not something checked.

`auth` is one set of actors for every destination: the model does not represent authority per
destination (a reviewer the owner has named for one destination only). `auth` must therefore
hold only actors with authority for every destination, the owner for one; a reviewer named for
some destinations only is outside what is proven here.

Readings where the prose leaves room, each the stricter one:

* `admit directly` has no source state ("(none)"): it applies only to a result that does not
  exist yet (`stage = none`), never to one in an experiment.
* `approve` and `admit` (incubation) need a destination that admits by incubation; `admit
  directly` one that admits directly (the Admission column of Destinations).
* `admit` requires the same pull request that was approved, and the approval still current
  for an assessment that is current for the world of that step.
* `assess` from `needs revalidation` must be for the destination the result was admitted to.
  It keeps the result admitted ("still eligible") only when that assessment is eligible and is
  at the same revision and under the same policy version and digest as the approval record of
  the admission (`Placement.sameBasis`; only the evidence snapshot may differ). An eligible
  assessment of another revision or under another policy leads to `eligible`, without the
  placement, so that `approve` and `admit` run again; any other outcome leads to `evaluated`.
  A destination that admits directly only (`retain`) then has no event that readmits the
  result: `admit directly` needs a result that does not exist yet.
* `retain` and `withdraw` are decisions, so they need an authorized actor, like an approval;
  `retain` also needs a nonempty reference to the retain record. The delegation does not
  cover them, nor the destination `retain`, nor a result that has a retain record.
* Under the delegation, `approve` applies to an evaluated result as well as to an eligible one
  (a result whose judged criteria only a maintainer can attest is never eligible), and only to
  a result whose assessment is current. After the first release, a reassessment keeps an
  admitted result admitted only when its placement was a maintainer's approval.
* `assess` is not an event of `approved` (the table does not list it there): an approved
  result is first invalidated.
* The document has no state "archived"; `retained` is its name for a result that stays.
-/

/- Elaborate the theorems of this module one after another. With asynchronous elaboration
(the default) Lean 4.19 runs about one thread per theorem of the module at once, and each
thread reserves a stack and its own region of the allocator: with the 79 theorems here that
reserved about 4.1 GiB of virtual memory, above the bound of
governance/check.sh. One after another, the module stays below 1.5 GiB. -/
set_option Elab.async false

namespace Governance

namespace Lifecycle

/-- A pull request that places or creates a result, as far as the lifecycle needs it: what it
places, which units it adds to or changes in `governance/units/`, and whether it also
changes the rest of the policy (`docs/placement-policy.md`, `governance/` apart from those units,
the placement rule of `AGENTS.md`), the evaluator (`governance/check.sh` and `governance/checks/`,
and what defines the required checks of CI and the evidence they produce: `.github/workflows/`,
`scripts/experiments-matrix.py`, `scripts/placement-collect.py`, and `scripts/tested-claims.py`
and `scripts/check-axioms.py`, which verify the evidence of every experiment's tested claims and
axioms) or the evidence of another result. -/
structure PullRequest where
  result : ResultId
  destination : Destination
  /-- The revision of the result that the pull request places. -/
  head : Revision
  /-- The pull request changes the policy apart from the units of `governance/units/`. -/
  changesPolicy : Bool
  changesEvaluator : Bool
  changesOtherEvidence : Bool
  /-- The results whose units the pull request adds to `governance/units/`. -/
  unitsAdded : List ResultId := []
  /-- The pull request changes or removes a unit that `governance/units/` already has. Two
  changes to the unit of the result it places are not counted. One is the change that places
  that result: the owner set to the destination's owner, and the key `experiment` removed with
  the experiment, and, for a result moved into `Evident` or `Evidentc`, its modules and theorems
  renamed to where it now lies and its key `manifests` removed (`docs/placement-policy.md`,
  Before 0.1, condition 5). The other is the change to the file of that placed unit that an
  update makes, as `docs/placement-policy.md`, Updating a placed unit, defines one: a change of
  its kinds 1 to 4 or 5a, within the unit's responsibility of reference, that drops no theorem or
  guarantee and changes no other unit's file. Every other change to an existing unit is
  counted, a change to its responsibility (kind 5b), a retirement and a change to the files of
  more than one unit among them, since that section leaves those to a change to the policy
  approved on its own. Whether a change is only one of the two is read by the independent
  reviewer, as an added unit is. -/
  changesUnits : Bool := false
  /-- The author of the pull request (a person or an agent). -/
  author : String := ""
  /-- The actor of a review of the pull request that found no blocking problem, or `""` when
  there is none: a reviewer that did not write the change. -/
  reviewer : String := ""
  /-- The revision that review was of, as the review recorded on the pull request names it. -/
  reviewedAt : Option Revision := none
  /-- The required checks of CI passed at the head of the pull request. -/
  ciGreen : Bool := false
  /-- The head that the `placement report` run cited by the pull request was made for (run on
  the merge commit of that head, as CI checks out a pull request), or `none` when it cites
  none; the assessment it carries is that run's, cited by the link to the run and unedited. A
  run for an earlier head does not count (`delegates`). -/
  ciAssessedAt : Option Revision := none
  /-- The gaps of the assessment that the pull request states, by criterion and reason. -/
  statedGaps : List (CriterionId × GapReason) := []
  /-- The pull request puts the target-specific implementation of a new backend on `main`:
  code that only a new target uses, an output language or format that no existing backend emits
  (`docs/placement-policy.md`, Before 0.1, What is not delegated; policy version 6). Whether it
  does is what the pull request states and the independent reviewer confirms, as for an added
  unit. The default `false` is only the model's value for a pull request that states "none";
  it is never a basis for approving a pull request that states nothing. -/
  newTargetCode : Bool := false
  deriving DecidableEq, Repr

/-- The units the pull request adds to `governance/units/` are none, or exactly one: the
unit of the result it places. -/
def PullRequest.addsOwnUnitAtMost (pr : PullRequest) : Bool :=
  pr.unitsAdded == [] || pr.unitsAdded == [pr.result]

/-- The pull request changes neither the policy, nor the evaluator (with what defines the
required checks and their evidence), nor the evidence of another result; of
`governance/units/` it changes no unit there and adds at most the unit of the result it
places. Whether that addition is allowed is decided by `unitAllowed`. -/
def PullRequest.clean (pr : PullRequest) : Bool :=
  !pr.changesPolicy && !pr.changesEvaluator && !pr.changesOtherEvidence && !pr.changesUnits &&
    pr.addsOwnUnitAtMost

/-- The pull request is one an approval record may be valid for: it is clean, and places
exactly the result, destination and revision of the record. -/
def PullRequest.places (pr : PullRequest) (rec : AdmissionRecord) : Bool :=
  pr.clean && pr.result == rec.result && pr.destination == rec.destination &&
    pr.head == rec.revision

/-- The record approves and is bound to the assessment: the same result, revision, destination,
policy version and digest and evidence snapshot. Unlike `AdmissionRecord.currentFor`, it says
nothing about the outcome or the actor. -/
def _root_.Governance.AdmissionRecord.binds (rec : AdmissionRecord) (a : Assessment) : Bool :=
  rec.decision == .approve && rec.result == a.result && rec.revision == a.revision &&
    rec.destination == a.destination && decide (rec.policyVersion = a.policy.version) &&
    rec.policyDigest == a.policy.digest && rec.evidenceSnapshot == a.evidenceSnapshot

/-- The conditions of the delegation before the first release 0.1, on the pull request and the
assessment it carries: the destination is not `retain` (a decision to retain stays the
maintainer's), the outcome is eligible or insufficient (no invalid input, no conflict, no
refutation), the required checks of CI passed, a reviewer other than the author found no
blocking problem at the head revision, the assessment is the one CI made for the current head
(run on its merge commit, cited by run link), the pull request states exactly the gaps of the
assessment, and it puts no target-specific implementation of a new backend on `main` (version
6), which stays the maintainer's. -/
def PullRequest.delegates (pr : PullRequest) (a : Assessment) : Bool :=
  a.destination != .retain && !pr.newTargetCode &&
    (a.outcome == .eligible || a.outcome == .insufficient) && pr.ciGreen && pr.reviewer != "" &&
    pr.reviewer != pr.author && pr.reviewedAt == some pr.head && pr.ciAssessedAt == some pr.head &&
    pr.statedGaps == a.gaps.map fun g => (g.criterion, g.reason)

/-- A maintainer's approval, apart from the binding of the record: an eligible assessment and an
authorized actor (an agent is never one). -/
def byMaintainer (auth : String → Bool) (rec : AdmissionRecord) (a : Assessment) : Bool :=
  a.outcome == .eligible && auth rec.actor

/-- What authorizes a placement, apart from the binding of the record, whatever the world: a
maintainer's approval, or the conditions of the delegation. Which of the two may authorize
depends on the world of the step (`World.beforeFirstRelease`), which `step` checks. -/
def grants (auth : String → Bool) (rec : AdmissionRecord) (a : Assessment)
    (pr : PullRequest) : Bool :=
  byMaintainer auth rec a || pr.delegates a

/-- A decision of a person (to retain or to withdraw a result). -/
structure DecisionRecord where
  result : ResultId
  actor : String
  reference : String
  deriving Repr

/-- The admission of a result: the approval record, the assessment it was current for, and
the pull request that placed it. -/
structure Placement where
  record : AdmissionRecord
  assessment : Assessment
  pullRequest : PullRequest
  deriving Repr

/-- The assessment is at the revision and under the policy version and digest of the
placement's approval record: of what the record binds besides the result and the destination,
only the evidence snapshot may differ. -/
def Placement.sameBasis (p : Placement) (a : Assessment) : Bool :=
  p.record.revision == a.revision && p.record.policyVersion == a.policy.version &&
    p.record.policyDigest == a.policy.digest

/-- What is true of the repository when an event happens, as the collector reports it: the
policy in force, the result's current revision and its current evidence snapshot. -/
structure World where
  policy : Policy
  revision : Revision
  evidenceSnapshot : String
  /-- No release 0.1 has been made yet (the repository has no tag `v0.1.0`): the maintainer's
  delegation of approval to agents is in force. -/
  beforeFirstRelease : Bool

/-- An assessment is current for the world when it was made under the policy in force (its
version and digest), at the current revision and on the current evidence snapshot. -/
def _root_.Governance.Assessment.currentIn (a : Assessment) (w : World) : Bool :=
  a.policy == w.policy.version && a.revision == w.revision &&
    a.evidenceSnapshot == w.evidenceSnapshot

/-- A pull request adds a unit to `governance/units/` only under the delegation: when it adds
one, the world is before the first release 0.1 and the pull request meets the conditions of the
delegation for the assessment. A maintainer's approval does not cover a unit added alongside the
placement, which is a change to the policy approved on its own. -/
def unitAllowed (w : World) (a : Assessment) (pr : PullRequest) : Bool :=
  pr.unitsAdded == [] || w.beforeFirstRelease && pr.delegates a

/-- How the policy admits into a destination, when it has exactly one policy for it. -/
def admissionOf (P : Policy) (d : Destination) : Option Admission :=
  match P.destinations.filter (·.destination == d) with
  | [p] => some p.admission
  | _ => none

/-- The destination admits by incubation. -/
def byIncubation (P : Policy) (d : Destination) : Bool :=
  match admissionOf P d with
  | some .incubation | some .directOrIncubation => true
  | _ => false

/-- The destination admits directly. -/
def direct (P : Policy) (d : Destination) : Bool :=
  match admissionOf P d with
  | some .direct | some .directOrIncubation => true
  | _ => false

/-- An event with what it carries. -/
inductive Event where
  /-- An assessment of the result by a request. -/
  | assess (q : Request)
  /-- An approval record, for a pull request. -/
  | approve (rec : AdmissionRecord) (pr : PullRequest)
  /-- The merge of the approved pull request. -/
  | admit (pr : PullRequest)
  /-- The merge of the pull request that creates the result, with its assessment and an
  approval. -/
  | admitDirectly (q : Request) (rec : AdmissionRecord) (pr : PullRequest)
  /-- The world changed since the assessment. -/
  | invalidate
  /-- A decision to retain, and where the retain record is. -/
  | retain (d : DecisionRecord) (record : String)
  /-- A decision to withdraw. -/
  | withdraw (d : DecisionRecord)

/-- The event of the document that an event is. -/
def Event.kind : Event → LifecycleEvent
  | .assess _ => .assess
  | .approve _ _ => .approve
  | .admit _ => .admit
  | .admitDirectly _ _ _ => .admitDirectly
  | .invalidate => .invalidate
  | .retain _ _ => .retain
  | .withdraw _ => .withdraw

/-- The state of one result. `stage = none` is a result that does not exist yet, which only
`admit directly` can place. -/
structure State where
  result : ResultId
  stage : Option Lifecycle
  assessment : Option Assessment := none
  approval : Option (AdmissionRecord × PullRequest) := none
  placement : Option Placement := none
  decision : Option DecisionRecord := none
  retainRecord : Option String := none

/-- The initial states: a result in an experiment, or one that does not exist yet. -/
inductive Initial : State → Prop
  | researching (r : ResultId) : Initial { result := r, stage := some .researching }
  | absent (r : ResultId) : Initial { result := r, stage := none }

/-- The request is about this result, at the current revision and evidence snapshot. -/
def fits (s : State) (w : World) (q : Request) : Bool :=
  q.result == s.result && q.revision == w.revision && q.evidenceSnapshot == w.evidenceSnapshot

/-- One transition of the table of `docs/placement-policy.md` (Lifecycle and authority), or
`none` when the event is not one of the current state or its guard fails. `auth` is the set of
authorized actors. -/
def step (auth : String → Bool) (w : World) (s : State) : Event → Option State
  | .assess q =>
    if fits s w q then
      match s.stage with
      | some .researching | some .evaluated | some .eligible | some .retained =>
        some { s with
          stage := some (if (q.assess w.policy).outcome == .eligible then .eligible else .evaluated)
          assessment := some (q.assess w.policy), approval := none }
      | some .needsRevalidation =>
        match s.placement with
        | some p =>
          if q.destination == p.record.destination then
            if (q.assess w.policy).outcome == .eligible then
              if p.sameBasis (q.assess w.policy) &&
                  (byMaintainer auth p.record p.assessment || w.beforeFirstRelease) then
                some { s with stage := some .admitted, assessment := some (q.assess w.policy) }
              else
                some { s with
                  stage := some .eligible, assessment := some (q.assess w.policy), placement := none }
            else
              some { s with
                stage := some .evaluated, assessment := some (q.assess w.policy), placement := none }
          else none
        | none => none
      | _ => none
    else none
  | .approve rec pr =>
    match s.stage, s.assessment with
    | some .eligible, some a | some .evaluated, some a =>
      if (s.stage == some .eligible || w.beforeFirstRelease) && a.currentIn w && rec.binds a &&
          grants auth rec a pr &&
          (byMaintainer auth rec a || w.beforeFirstRelease && s.retainRecord.isNone) &&
          pr.places rec && unitAllowed w a pr && byIncubation w.policy a.destination then
        some { s with stage := some .approved, approval := some (rec, pr) }
      else none
    | _, _ => none
  | .admit pr =>
    match s.stage, s.assessment, s.approval with
    | some .approved, some a, some (rec, pr0) =>
      if pr = pr0 then
        if a.currentIn w && rec.binds a && grants auth rec a pr &&
            (byMaintainer auth rec a || w.beforeFirstRelease && s.retainRecord.isNone) &&
            pr.places rec && unitAllowed w a pr then
          some { s with stage := some .admitted, approval := none, placement := some ⟨rec, a, pr⟩ }
        else none
      else none
    | _, _, _ => none
  | .admitDirectly q rec pr =>
    match s.stage with
    | none =>
      if fits s w q && rec.binds (q.assess w.policy) &&
          grants auth rec (q.assess w.policy) pr &&
          (byMaintainer auth rec (q.assess w.policy) ||
            w.beforeFirstRelease && s.retainRecord.isNone) && pr.places rec &&
          unitAllowed w (q.assess w.policy) pr && direct w.policy q.destination then
        some { s with
          stage := some .admitted, assessment := some (q.assess w.policy)
          placement := some ⟨rec, q.assess w.policy, pr⟩ }
      else none
    | some _ => none
  | .invalidate =>
    match s.stage, s.assessment with
    | some .eligible, some a | some .approved, some a =>
      if a.currentIn w then none else some { s with stage := some .evaluated, approval := none }
    | some .admitted, some a =>
      if a.currentIn w then none else some { s with stage := some .needsRevalidation }
    | _, _ => none
  | .retain d record =>
    match s.stage with
    | some st =>
      if st != .admitted && d.result == s.result && auth d.actor && record != "" then
        some { s with
          stage := some .retained, approval := none, placement := none, decision := some d
          retainRecord := some record }
      else none
    | none => none
  | .withdraw d =>
    match s.stage with
    | some _ =>
      if d.result == s.result && auth d.actor then
        some { s with
          stage := some .withdrawn, approval := none, placement := none, decision := some d }
      else none
    | none => none

/-- A finite trace of events, each with the world it happens in. -/
def run (auth : String → Bool) : State → List (World × Event) → Option State
  | s, [] => some s
  | s, (w, e) :: tr => (step auth w s e).bind fun t => run auth t tr

/-- Eligible, approved and admitted: the stages in which a result counts as validated. -/
def validated : Lifecycle → Bool
  | .eligible | .approved | .admitted => true
  | _ => false

variable {auth : String → Bool} {w : World} {s s' : State} {e : Event}

/-! ## Basic facts about a step -/

theorem fits_iff {q : Request} :
    fits s w q = true ↔
      q.result = s.result ∧ q.revision = w.revision ∧ q.evidenceSnapshot = w.evidenceSnapshot := by
  simp [fits, and_assoc]

theorem currentIn_iff {a : Assessment} :
    a.currentIn w = true ↔
      a.policy = w.policy.version ∧ a.revision = w.revision ∧
        a.evidenceSnapshot = w.evidenceSnapshot := by
  simp [Assessment.currentIn, and_assoc]

theorem sameBasis_iff {p : Placement} {a : Assessment} :
    p.sameBasis a = true ↔
      p.record.revision = a.revision ∧ p.record.policyVersion = a.policy.version ∧
        p.record.policyDigest = a.policy.digest := by
  simp [Placement.sameBasis, and_assoc]

theorem places_iff {pr : PullRequest} {rec : AdmissionRecord} :
    pr.places rec = true ↔
      pr.clean = true ∧ pr.result = rec.result ∧ pr.destination = rec.destination ∧
        pr.head = rec.revision := by
  simp [PullRequest.places, and_assoc]

/-- An assessment made from a request that fits the world is current for it. -/
theorem currentIn_assess {q : Request} (h : fits s w q = true) :
    (q.assess w.policy).currentIn w = true := by
  obtain ⟨_, h2, h3⟩ := fits_iff.mp h
  exact currentIn_iff.mpr ⟨rfl, h2, h3⟩

theorem run_append (s : State) (tr : List (World × Event)) (w : World) (e : Event) :
    run auth s (tr ++ [(w, e)]) = (run auth s tr).bind fun t => step auth w t e := by
  induction tr generalizing s with
  | nil => simp [run]
  | cons x tr ih =>
    obtain ⟨w', e'⟩ := x
    simp only [List.cons_append, run]
    cases step auth w' s e' with
    | none => rfl
    | some t => exact ih t

/-- Splits `h : step auth w s e = some s'` into the transitions of `step`: the cases that
return `none` are closed, and `s'` is replaced by the state that each other case returns. -/
local macro "transitions" e:ident h:ident : tactic =>
  `(tactic| (cases $e:ident <;> simp only [step] at $h:ident <;> (repeat' split at $h:ident) <;>
    first
      | (simp at $h:ident; done)
      | (injection $h:ident with $h:ident; subst $h:ident)))

/-- A step never changes which result the state is about. -/
theorem step_result (h : step auth w s e = some s') : s'.result = s.result := by
  transitions e h <;> rfl

/-- A step always leads to a stage. -/
theorem step_stage (h : step auth w s e = some s') : ∃ x, s'.stage = some x := by
  transitions e h <;> exact ⟨_, rfl⟩

/-! ## The safety invariant -/

/-- What every reachable state satisfies, whatever the world. -/
structure Inv (auth : String → Bool) (s : State) : Prop where
  assessment : ∀ a, s.assessment = some a → a.result = s.result
  placement : ∀ p, s.placement = some p →
    p.record.binds p.assessment = true ∧ grants auth p.record p.assessment p.pullRequest = true ∧
      p.assessment.result = s.result ∧ p.pullRequest.places p.record = true
  admitted : s.stage = some .admitted → ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
    (a.outcome = .eligible ∨ a = p.assessment) ∧ a.destination = p.record.destination
  needsRevalidation : s.stage = some .needsRevalidation → ∃ p, s.placement = some p
  eligible : s.stage = some .eligible → ∃ a, s.assessment = some a ∧ a.outcome = .eligible
  approved : s.stage = some .approved → ∃ a rec pr, s.assessment = some a ∧
    s.approval = some (rec, pr) ∧ rec.binds a = true ∧ grants auth rec a pr = true
  retained : s.stage = some .retained → ∃ d r, s.decision = some d ∧ s.retainRecord = some r ∧
    auth d.actor = true ∧ d.result = s.result ∧ r ≠ ""
  withdrawn : s.stage = some .withdrawn → ∃ d, s.decision = some d ∧ auth d.actor = true ∧
    d.result = s.result

theorem Inv.initial (h : Initial s) : Inv auth s := by
  cases h <;> constructor <;> simp

theorem binds_iff {rec : AdmissionRecord} {a : Assessment} :
    rec.binds a = true ↔
      rec.decision = .approve ∧ rec.result = a.result ∧ rec.revision = a.revision ∧
        rec.destination = a.destination ∧ rec.policyVersion = a.policy.version ∧
        rec.policyDigest = a.policy.digest ∧ rec.evidenceSnapshot = a.evidenceSnapshot := by
  simp [AdmissionRecord.binds, and_assoc]

/-- The conditions of the delegation: a destination other than `retain`, no target-specific
implementation of a new backend, an outcome that is eligible or insufficient, green CI, a
reviewer other than the author who reviewed the head revision, the assessment that CI made for
the current head (run on its merge commit), and its gaps stated exactly. -/
theorem delegates_iff {pr : PullRequest} {a : Assessment} :
    pr.delegates a = true ↔
      a.destination ≠ .retain ∧ pr.newTargetCode = false ∧
        (a.outcome = .eligible ∨ a.outcome = .insufficient) ∧ pr.ciGreen = true ∧
        pr.reviewer ≠ "" ∧ pr.reviewer ≠ pr.author ∧ pr.reviewedAt = some pr.head ∧
        pr.ciAssessedAt = some pr.head ∧
        pr.statedGaps = a.gaps.map fun g => (g.criterion, g.reason) := by
  simp [PullRequest.delegates, and_assoc]

/-- A maintainer's approval is exactly a record that binds an eligible assessment, by an
authorized actor. -/
theorem currentFor_iff_binds {rec : AdmissionRecord} {a : Assessment} :
    rec.currentFor a auth = true ↔
      rec.binds a = true ∧ a.outcome = .eligible ∧ auth rec.actor = true := by
  rw [Request.currentFor_iff, binds_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨⟨h2, h3, h4, h5, h6, h7, h8⟩, h1, h9⟩
  · rintro ⟨⟨h2, h3, h4, h5, h6, h7, h8⟩, h1, h9⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem byMaintainer_iff {rec : AdmissionRecord} {a : Assessment} :
    byMaintainer auth rec a = true ↔ a.outcome = .eligible ∧ auth rec.actor = true := by
  simp [byMaintainer]


@[simp] theorem assess_result {q : Request} {P : Policy} : (q.assess P).result = q.result := rfl
@[simp] theorem assess_revision {q : Request} {P : Policy} :
    (q.assess P).revision = q.revision := rfl
@[simp] theorem assess_destination {q : Request} {P : Policy} :
    (q.assess P).destination = q.destination := rfl
@[simp] theorem assess_policy {q : Request} {P : Policy} : (q.assess P).policy = P.version := rfl
@[simp] theorem assess_evidenceSnapshot {q : Request} {P : Policy} :
    (q.assess P).evidenceSnapshot = q.evidenceSnapshot := rfl

/-- A step into `eligible` leaves an eligible assessment. -/
theorem step_eligible (h : step auth w s e = some s') :
    s'.stage = some .eligible → ∃ a, s'.assessment = some a ∧ a.outcome = .eligible := by
  transitions e h <;> simp_all

/-- A step into `approved` leaves an approval record bound to the assessment and authorized. -/
theorem step_approved (h : step auth w s e = some s') :
    s'.stage = some .approved → ∃ a rec pr, s'.assessment = some a ∧
      s'.approval = some (rec, pr) ∧ rec.binds a = true ∧ grants auth rec a pr = true := by
  transitions e h <;> simp_all [and_assoc]


/-- A step into `admitted` leaves a placement whose approval record is at the revision and
under the policy version and digest of the assessment. -/
theorem step_admitted_basis (h : step auth w s e = some s') :
    s'.stage = some .admitted → ∃ a p, s'.assessment = some a ∧ s'.placement = some p ∧
      p.record.revision = a.revision ∧ p.record.policyVersion = a.policy.version ∧
      p.record.policyDigest = a.policy.digest := by
  transitions e h <;> simp_all [binds_iff, sameBasis_iff]

/-! Each field of `Inv` after a step, proved on its own so that each case split stays small. -/

private theorem step_inv_assessment (h1 : ∀ a, s.assessment = some a → a.result = s.result)
    (h : step auth w s e = some s') : ∀ a, s'.assessment = some a → a.result = s'.result := by
  transitions e h <;> simp_all [fits_iff, Request.currentFor_iff]

private theorem step_inv_placement (h1 : ∀ a, s.assessment = some a → a.result = s.result)
    (h2 : ∀ p, s.placement = some p →
      p.record.binds p.assessment = true ∧ grants auth p.record p.assessment p.pullRequest = true ∧
        p.assessment.result = s.result ∧ p.pullRequest.places p.record = true)
    (h : step auth w s e = some s') : ∀ p, s'.placement = some p →
      p.record.binds p.assessment = true ∧ grants auth p.record p.assessment p.pullRequest = true ∧
        p.assessment.result = s'.result ∧ p.pullRequest.places p.record = true := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all [fits_iff]


private theorem step_inv_admitted (h : step auth w s e = some s') :
    s'.stage = some .admitted → ∃ a p, s'.assessment = some a ∧ s'.placement = some p ∧
      (a.outcome = .eligible ∨ a = p.assessment) ∧ a.destination = p.record.destination := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all [fits_iff, binds_iff]

private theorem step_inv_needsRevalidation
    (h3 : s.stage = some .admitted → ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
      (a.outcome = .eligible ∨ a = p.assessment) ∧ a.destination = p.record.destination)
    (h : step auth w s e = some s') :
    s'.stage = some .needsRevalidation → ∃ p, s'.placement = some p := by
  transitions e h
  all_goals first
    | (simp_all; done)
    | (intro; obtain ⟨_, p, _, hp, _⟩ := h3 ‹_›; exact ⟨p, hp⟩)

private theorem step_inv_retained (h : step auth w s e = some s') :
    s'.stage = some .retained → ∃ d r, s'.decision = some d ∧ s'.retainRecord = some r ∧
      auth d.actor = true ∧ d.result = s'.result ∧ r ≠ "" := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all

private theorem step_inv_withdrawn (h : step auth w s e = some s') :
    s'.stage = some .withdrawn → ∃ d, s'.decision = some d ∧ auth d.actor = true ∧
      d.result = s'.result := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all

theorem Inv.step (hi : Inv auth s) (h : step auth w s e = some s') : Inv auth s' :=
  ⟨step_inv_assessment hi.assessment h, step_inv_placement hi.assessment hi.placement h,
    step_inv_admitted h, step_inv_needsRevalidation hi.admitted h,
    step_eligible h, step_approved h, step_inv_retained h, step_inv_withdrawn h⟩

theorem Inv.run {tr : List (World × Event)} (hi : Inv auth s) (h : run auth s tr = some s') :
    Inv auth s' := by
  induction tr generalizing s with
  | nil => cases h; exact hi
  | cons x tr ih =>
    obtain ⟨w', e'⟩ := x
    simp only [Lifecycle.run] at h
    cases hs : Lifecycle.step auth w' s e' with
    | none => simp [hs] at h
    | some t => rw [hs] at h; exact ih (hi.step hs) h

/-- A step into `admitted` leaves an assessment current for the world of that step. -/
theorem step_admitted_currentIn (h : step auth w s e = some s')
    (ha : s'.stage = some .admitted) : ∃ a, s'.assessment = some a ∧ a.currentIn w = true := by
  transitions e h <;> simp_all [currentIn_iff, fits_iff, Bool.and_eq_true]

/-- A step into `admitted` is authorized by a maintainer's approval, or happens in a world
before the first release 0.1. -/
theorem step_admitted_authority (h : step auth w s e = some s')
    (ha : s'.stage = some .admitted) : ∃ p, s'.placement = some p ∧
      (byMaintainer auth p.record p.assessment = true ∨ w.beforeFirstRelease = true) := by
  transitions e h
  all_goals simp_all
  all_goals
    rename_i hg
    first
      | exact hg.1.2.imp_right And.left | exact hg.1.1.2.imp_right And.left
      | exact hg.1.1.1.2.imp_right And.left

/-- **Safety.** At the end of every finite trace from an initial state whose last step is
`(w, e)`, an admitted result has a placement whose approval record binds the assessment it was
admitted on (the same result, revision, destination, policy version and digest and evidence
snapshot, an approving decision), placed by a clean pull request of exactly that result,
destination and revision. Its present assessment, the latest one, is for the same result and
destination, at the revision and under the policy version and digest of that approval record
(only the evidence snapshot may differ from the record's), and current for `w`, the world of
that last step, which is the step that entered `admitted` (no event keeps an admitted result
admitted, `step_admitted_from`). And one of two holds:

* the approval record was current for that assessment (an eligible assessment, an authorized
  actor), and the present assessment is eligible; or
* `w` is before the first release 0.1, the pull request met the conditions of the delegation
  for the assessment it was admitted on (`delegates_iff`), and the present assessment is
  eligible or is that assessment.

So after the first release a result enters `admitted` only by the first. It is not claimed to
be current now, for any later world: a later change of the world is noticed only through
`invalidate`. -/
theorem admitted_safe {s0 : State} {tr : List (World × Event)} (h0 : Initial s0)
    (h : run auth s0 (tr ++ [(w, e)]) = some s) (ha : s.stage = some .admitted) :
    ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
      p.record.binds p.assessment = true ∧ p.pullRequest.places p.record = true ∧
      a.currentIn w = true ∧ a.result = s.result ∧
      p.record.result = s.result ∧ a.destination = p.record.destination ∧
      p.record.revision = a.revision ∧ p.record.policyVersion = a.policy.version ∧
      p.record.policyDigest = a.policy.digest ∧
      (p.record.currentFor p.assessment auth = true ∧ a.outcome = .eligible ∨
        w.beforeFirstRelease = true ∧ p.pullRequest.delegates p.assessment = true ∧
          (a.outcome = .eligible ∨ a = p.assessment)) := by
  rw [run_append] at h
  cases hm : run auth s0 tr with
  | none => simp [hm] at h
  | some t =>
    rw [hm] at h
    have hs : step auth w t e = some s := h
    have hi := ((Inv.initial h0).run hm).step hs
    obtain ⟨a, p, hsa, hsp, he, hd⟩ := hi.admitted ha
    obtain ⟨a'', p', ha'', hp', hrv, hpv, hpd⟩ := step_admitted_basis hs ha
    rw [hsa] at ha''
    rw [hsp] at hp'
    cases ha''
    cases hp'
    obtain ⟨a', ha', hc⟩ := step_admitted_currentIn hs ha
    rw [hsa] at ha'
    cases ha'
    obtain ⟨p'', hp'', hw⟩ := step_admitted_authority hs ha
    rw [hsp] at hp''
    cases hp''
    obtain ⟨hpb, hpg, hpr, hpl⟩ := hi.placement p hsp
    have hr := binds_iff.mp hpb
    refine ⟨a, p, hsa, hsp, hpb, hpl, hc, hi.assessment a hsa, hr.2.1.trans hpr, hd, hrv, hpv,
      hpd, ?_⟩
    -- A maintainer's approval, or the delegation in a world before the first release.
    have maintainer : byMaintainer auth p.record p.assessment = true →
        p.record.currentFor p.assessment auth = true ∧ a.outcome = .eligible := fun hm => by
      have hm := byMaintainer_iff.mp hm
      refine ⟨currentFor_iff_binds.mpr ⟨hpb, hm⟩, ?_⟩
      rcases he with he | he
      · exact he
      · rw [he]; exact hm.1
    simp only [grants, Bool.or_eq_true] at hpg
    rcases hw with hw | hw
    · exact Or.inl (maintainer hw)
    · rcases hpg with hg | hg
      · exact Or.inl (maintainer hg)
      · exact Or.inr ⟨hw, hg, he⟩

/-- The guards `grants` and the world of a step together: a maintainer's approval, or the
delegation in a world before the first release. -/
private theorem or_of_guard {M D B C : Prop} (h1 : M ∨ D) (h2 : M ∨ B ∧ C) :
    M ∨ (B ∧ D) := by
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2.1, h1⟩

/-- The same, keeping the second part of the guard of the world. -/
private theorem or_and_of_guard {M D B C : Prop} (h1 : M ∨ D) (h2 : M ∨ B ∧ C) :
    M ∨ (D ∧ C) := by
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2.2⟩

/-- **Newly admitted.** A step into `admitted` other than a reassessment of an admitted result
(from `needs revalidation`) places it on exactly its present assessment, which is current for
the world of the step, with an approval record bound to that assessment, by a pull request that
places exactly that revision; the placement is authorized by a maintainer's approval, or by the
conditions of the delegation in a world before the first release 0.1. -/
theorem newly_admitted (h : step auth w s e = some s')
    (hs : s.stage ≠ some .needsRevalidation) (ha : s'.stage = some .admitted) :
    ∃ p, s'.placement = some p ∧ s'.assessment = some p.assessment ∧
      p.record.binds p.assessment = true ∧ p.assessment.currentIn w = true ∧
      p.pullRequest.places p.record = true ∧
      (p.record.currentFor p.assessment auth = true ∨
        w.beforeFirstRelease = true ∧ p.pullRequest.delegates p.assessment = true) := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, Bool.or_eq_true, grants, currentFor_iff_binds,
      byMaintainer_iff] at *
    simp_all [currentIn_iff, fits_iff]
  all_goals
    rename_i hg
    first
      | exact or_of_guard hg.1.1.1.2 hg.1.1.2
      | exact or_of_guard hg.1.1.1.1.2 hg.1.1.1.2

/-! ## No validation without a fresh assessment -/

/-- In a world after the first release 0.1, a step from a stage that is not validated into one
that is happens only by an `assess` of the current revision and evidence snapshot, under the
policy in force, with outcome eligible, and the new assessment is that one. Before the first
release, an `approve` under the delegation also takes an evaluated result to approved. -/
theorem step_validated {x y : Lifecycle} (hs : s.stage = some x) (hx : x.validated = false)
    (hw : w.beforeFirstRelease = false)
    (h : step auth w s e = some s') (hy : s'.stage = some y) (hv : y.validated = true) :
    ∃ q, e = .assess q ∧ fits s w q = true ∧ (q.assess w.policy).outcome = .eligible ∧
      s'.assessment = some (q.assess w.policy) := by
  transitions e h
  all_goals simp only [hs, Option.some.injEq, reduceCtorEq] at *
  all_goals subst_vars
  all_goals simp_all [Lifecycle.validated]

/-- **No validation without a fresh assessment.** A trace whose worlds are all after the first
release 0.1 that takes a result from a stage that is not validated (researching, evaluated,
needs revalidation, retained, withdrawn) to one that is (eligible, approved, admitted) contains
an `assess` of that result, of the revision and evidence snapshot current at that step, under
the policy in force, with outcome eligible. Before the first release, the delegation also
approves and admits a result whose assessment is insufficient (`admitted_safe`). -/
theorem validated_requires_assess {x y : Lifecycle} {tr : List (World × Event)}
    (hs : s.stage = some x) (hx : x.validated = false)
    (hw : ∀ st ∈ tr, st.1.beforeFirstRelease = false) (h : run auth s tr = some s')
    (hy : s'.stage = some y) (hv : y.validated = true) :
    ∃ pre w q post, tr = pre ++ (w, .assess q) :: post ∧ q.result = s.result ∧
      q.revision = w.revision ∧ q.evidenceSnapshot = w.evidenceSnapshot ∧
      (q.assess w.policy).outcome = .eligible := by
  induction tr generalizing s x with
  | nil => cases h; rw [hs] at hy; cases hy; simp [hx] at hv
  | cons st tr ih =>
    obtain ⟨w', e'⟩ := st
    simp only [Lifecycle.run] at h
    cases ht : step auth w' s e' with
    | none => simp [ht] at h
    | some t =>
      rw [ht] at h
      obtain ⟨z, hz⟩ := step_stage ht
      cases hzv : z.validated with
      | false =>
        obtain ⟨pre, w, q, post, htr, h0, h1, h2, h3⟩ :=
          ih hz hzv (fun st hst => hw st (List.mem_cons_of_mem _ hst)) h
        exact ⟨(w', e') :: pre, w, q, post, by simp [htr], h0.trans (step_result ht), h1, h2, h3⟩
      | true =>
        obtain ⟨q, rfl, hf, he, _⟩ :=
          step_validated hs hx (hw (w', e') (by simp)) ht hz hzv
        obtain ⟨h0, h1, h2⟩ := fits_iff.mp hf
        exact ⟨[], w', q, tr, rfl, h0, h1, h2, he⟩

/-- After the first release 0.1, an invalidated admitted result (`needs revalidation`) is
eligible, approved or admitted again only after a fresh eligible assessment of that result at
the current revision and evidence. -/
theorem needsRevalidation_requires_assess {y : Lifecycle} {tr : List (World × Event)}
    (hs : s.stage = some .needsRevalidation) (hw : ∀ st ∈ tr, st.1.beforeFirstRelease = false)
    (h : run auth s tr = some s')
    (hy : s'.stage = some y) (hv : y.validated = true) :
    ∃ pre w q post, tr = pre ++ (w, .assess q) :: post ∧ q.result = s.result ∧
      q.revision = w.revision ∧ q.evidenceSnapshot = w.evidenceSnapshot ∧
      (q.assess w.policy).outcome = .eligible :=
  validated_requires_assess hs rfl hw h hy hv

/-- **Before the first release.** In any world, a step from a stage that is not validated into
one that is happens by an `assess` as in `step_validated`, or by an `approve` of an evaluated
result in a world before the first release 0.1, on its present assessment, current for that
world, with an approval record bound to it, and authorized by a maintainer's approval or by the
conditions of the delegation for a result that no maintainer retained. There is no trace form
of this step, as there is of `validated_requires_assess`: the delegation approves an evaluated
result on the assessment it already has, which may have been made before the trace. -/
theorem step_validated_early {x y : Lifecycle} (hs : s.stage = some x) (hx : x.validated = false)
    (h : step auth w s e = some s') (hy : s'.stage = some y) (hv : y.validated = true) :
    (∃ q, e = .assess q ∧ fits s w q = true ∧ (q.assess w.policy).outcome = .eligible ∧
      s'.assessment = some (q.assess w.policy)) ∨
    (∃ rec pr a, e = .approve rec pr ∧ w.beforeFirstRelease = true ∧
      s.stage = some .evaluated ∧ s.assessment = some a ∧ a.currentIn w = true ∧
      rec.binds a = true ∧
      (byMaintainer auth rec a = true ∨ pr.delegates a = true ∧ s.retainRecord = none)) := by
  transitions e h
  all_goals simp only [hs, Option.some.injEq, reduceCtorEq] at *
  all_goals subst_vars
  all_goals simp_all [Lifecycle.validated, grants]
  all_goals
    rename_i hg
    exact ⟨_, _, ⟨rfl, rfl⟩, hg.1.1.1.1.1.2, or_and_of_guard hg.1.1.1.1.2 hg.1.1.1.2⟩

/-! ## Bypass transitions are rejected -/

/-- Only `approved` (by `admit`), a result that does not exist yet (by `admit directly`) and
`needs revalidation` (by `assess`) lead to `admitted`: every other source state, reachable or
not, is rejected. -/
theorem step_admitted_from (h : step auth w s e = some s') (ha : s'.stage = some .admitted) :
    s.stage = some .approved ∨ s.stage = none ∨ s.stage = some .needsRevalidation := by
  transitions e h <;> simp_all

/-- Researching → admitted is rejected, whatever the event. -/
theorem researching_admitted_rejected (hs : s.stage = some .researching)
    (ha : s'.stage = some .admitted) : step auth w s e ≠ some s' := fun h => by
  rcases step_admitted_from h ha with h' | h' | h' <;> rw [hs] at h' <;> cases h'

/-- `admit` is rejected unless the result is approved. -/
theorem admit_rejected_of_not_approved {pr : PullRequest} (hs : s.stage ≠ some .approved) :
    step auth w s (.admit pr) = none := by
  simp only [step]
  split
  · rename_i hst _ _; exact absurd hst hs
  · rfl

/-- After the first release 0.1, `approve` is rejected unless the result is eligible: evaluated
→ approved is rejected. -/
theorem approve_rejected_of_not_eligible_after_release {rec : AdmissionRecord} {pr : PullRequest}
    (hs : s.stage ≠ some .eligible) (hw : w.beforeFirstRelease = false) :
    step auth w s (.approve rec pr) = none := by
  simp only [step]
  split <;> simp_all

/-- Only `eligible` leads to `approved`, by `approve`, and before the first release 0.1 also
`evaluated`: every other source state, reachable or not, is rejected. -/
theorem step_approved_from (h : step auth w s e = some s') (ha : s'.stage = some .approved) :
    s.stage = some .eligible ∨ (s.stage = some .evaluated ∧ w.beforeFirstRelease = true) := by
  refine Decidable.byContradiction fun hne => ?_
  transitions e h
  all_goals simp_all

/-- After the first release 0.1, `approve` is rejected when the assessment it is bound to is not
eligible.

Defense in depth: no trace from an initial state reaches an eligible state whose assessment is
not eligible (`Inv.eligible`), and after the first release `approve` is rejected in every other
state; the theorem shows that `approve` checks the outcome again itself. -/
theorem approve_rejected_of_assessment {rec : AdmissionRecord} {pr : PullRequest}
    {a : Assessment} (ha : s.assessment = some a) (he : a.outcome ≠ .eligible)
    (hw : w.beforeFirstRelease = false) : step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split <;> simp_all [byMaintainer]

/-- After the first release 0.1, `approve` by an actor who is not authorized (an agent, for one)
is rejected. -/
theorem approve_rejected_of_unauthorized {rec : AdmissionRecord} {pr : PullRequest}
    (hu : auth rec.actor = false) (hw : w.beforeFirstRelease = false) :
    step auth w s (.approve rec pr) = none := by
  simp only [step]
  split <;> simp_all [byMaintainer]

/-- `approve` by an actor who is not authorized, for a pull request that does not meet the
conditions of the delegation for the assessment (`delegates_iff`), is rejected in every
world. -/
theorem approve_rejected_of_not_delegated {rec : AdmissionRecord} {pr : PullRequest}
    {a : Assessment} (ha : s.assessment = some a) (hu : auth rec.actor = false)
    (hd : pr.delegates a = false) : step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split <;> simp_all [grants, byMaintainer]

/-- `approve` for a pull request that also changes the policy, the evaluator or the evidence
of another result is rejected. -/
theorem approve_rejected_of_unclean {rec : AdmissionRecord} {pr : PullRequest}
    (hc : pr.clean = false) : step auth w s (.approve rec pr) = none := by
  simp only [step]
  split <;> simp_all [PullRequest.places]

/-! ### Units added by the pull request that places a result -/

/-- A pull request that changes or removes a unit `governance/units/` already has is not
clean. -/
theorem not_clean_of_changesUnits {pr : PullRequest} (h : pr.changesUnits = true) :
    pr.clean = false := by
  simp [PullRequest.clean, h]

/-- A pull request that adds two units or more to `governance/units/` is not clean. -/
theorem not_clean_of_two_units {pr : PullRequest} {r r' : ResultId} {rs : List ResultId}
    (h : pr.unitsAdded = r :: r' :: rs) : pr.clean = false := by
  simp [PullRequest.clean, PullRequest.addsOwnUnitAtMost, h]

/-- A pull request that adds the unit of a result other than the one it places is not clean. -/
theorem not_clean_of_other_unit {pr : PullRequest} {r : ResultId} (h : r ∈ pr.unitsAdded)
    (hr : r ≠ pr.result) : pr.clean = false := by
  cases hu : pr.unitsAdded with
  | nil => simp [hu] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [hu, List.mem_singleton] at h
      subst h
      simp [PullRequest.clean, PullRequest.addsOwnUnitAtMost, hu, hr]
    | cons y ys => exact not_clean_of_two_units hu

/-- What a clean pull request may do to `governance/units/`: change no unit there, and add
none, or only the unit of the result it places. -/
theorem units_of_clean {pr : PullRequest} (h : pr.clean = true) :
    pr.changesUnits = false ∧ (pr.unitsAdded = [] ∨ pr.unitsAdded = [pr.result]) := by
  simp only [PullRequest.clean, PullRequest.addsOwnUnitAtMost, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- `approve` for a pull request that changes or removes an existing unit of
`governance/units/` is rejected in every world, under the delegation or not. -/
theorem approve_rejected_of_changesUnits {rec : AdmissionRecord} {pr : PullRequest}
    (h : pr.changesUnits = true) : step auth w s (.approve rec pr) = none :=
  approve_rejected_of_unclean (not_clean_of_changesUnits h)

/-- `approve` for a pull request that adds two units or more is rejected in every world. -/
theorem approve_rejected_of_two_units {rec : AdmissionRecord} {pr : PullRequest}
    {r r' : ResultId} {rs : List ResultId} (h : pr.unitsAdded = r :: r' :: rs) :
    step auth w s (.approve rec pr) = none :=
  approve_rejected_of_unclean (not_clean_of_two_units h)

/-- `approve` for a pull request that adds the unit of another result is rejected in every
world. -/
theorem approve_rejected_of_other_unit {rec : AdmissionRecord} {pr : PullRequest} {r : ResultId}
    (h : r ∈ pr.unitsAdded) (hr : r ≠ pr.result) : step auth w s (.approve rec pr) = none :=
  approve_rejected_of_unclean (not_clean_of_other_unit h hr)

/-- `approve` for a pull request that adds a unit is rejected after the first release 0.1, even
with a maintainer's approval: the unit is a change to the policy, approved on its own. -/
theorem approve_rejected_of_unit_after_release {rec : AdmissionRecord} {pr : PullRequest}
    (h : pr.unitsAdded ≠ []) (hw : w.beforeFirstRelease = false) :
    step auth w s (.approve rec pr) = none := by
  simp only [step]
  split <;> simp_all [unitAllowed]

/-- `approve` for a pull request that adds a unit and does not meet the conditions of the
delegation for the assessment is rejected in every world, even with a maintainer's approval. -/
theorem approve_rejected_of_unit_not_delegated {rec : AdmissionRecord} {pr : PullRequest}
    {a : Assessment} (ha : s.assessment = some a) (h : pr.unitsAdded ≠ [])
    (hd : pr.delegates a = false) : step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split <;> simp_all [unitAllowed]

/-- `approve` on an assessment that is no longer current (the policy, the revision or the
evidence changed) is rejected. -/
theorem approve_rejected_of_stale {rec : AdmissionRecord} {pr : PullRequest} {a : Assessment}
    (ha : s.assessment = some a) (hc : a.currentIn w = false) :
    step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split <;> simp_all

/-- The common shape of a rejected `admit`: a guard on the approved state fails. -/
private theorem admit_rejected {pr pr0 : PullRequest} {rec : AdmissionRecord} {a : Assessment}
    (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hg : (decide (pr = pr0) && a.currentIn w && rec.binds a && grants auth rec a pr &&
      (byMaintainer auth rec a || w.beforeFirstRelease && s.retainRecord.isNone) &&
      pr.places rec) = false) :
    step auth w s (.admit pr) = none := by
  simp only [step, ha, hp]
  split
  · rename_i a' rec' pr' _ h1 h2
    cases h1; cases h2
    by_cases hq : pr = pr0
    · subst hq; simp_all
    · simp [hq]
  · rfl

/-- `admit` with an approval of another revision than the assessed one is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
does not bind its assessment (`Inv.approved`), so this guard of `admit` is never the one that
rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_revision {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.revision ≠ a.revision) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [AdmissionRecord.binds, hr])

/-- `admit` with an approval under another policy version or digest is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
does not bind its assessment (`Inv.approved`), so this guard of `admit` is never the one that
rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_policy {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.policyVersion ≠ a.policy.version ∨ rec.policyDigest ≠ a.policy.digest) :
    step auth w s (.admit pr) = none := by
  have : rec.binds a = false := by
    cases hb : rec.binds a
    · rfl
    · have hb := binds_iff.mp hb
      rcases hr with hr | hr
      · exact absurd hb.2.2.2.2.1 hr
      · exact absurd hb.2.2.2.2.2.1 hr
  exact admit_rejected ha hp (by simp [this])

/-- `admit` with an approval on another evidence snapshot is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
does not bind its assessment (`Inv.approved`), so this guard of `admit` is never the one that
rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_snapshot {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.evidenceSnapshot ≠ a.evidenceSnapshot) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [AdmissionRecord.binds, hr])

/-- After the first release 0.1, `admit` by an approval whose actor is not authorized is
rejected, even when the approval was made under the delegation before the release: the full
rules apply to every admission after it. -/
theorem admit_rejected_of_unauthorized {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hu : auth rec.actor = false) (hw : w.beforeFirstRelease = false) :
    step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [byMaintainer, hu, hw])

/-- `admit` by an approval whose actor is not authorized, by a pull request that does not meet
the conditions of the delegation for the assessment, is rejected in every world. -/
theorem admit_rejected_of_not_delegated {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hu : auth rec.actor = false) (hd : pr.delegates a = false) :
    step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [grants, byMaintainer, hu, hd])

/-- `admit` when the policy, the revision or the evidence changed after the approval is
rejected (the result must be invalidated and reassessed). A trace from an initial state can
attempt this transition: it is one of the bypass rejections that matter. -/
theorem admit_rejected_of_stale {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hc : a.currentIn w = false) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [hc])

/-- `admit` by a pull request other than the approved one is rejected. A trace from an initial
state can attempt this transition: it is one of the bypass rejections that matter. -/
theorem admit_rejected_of_other_pull_request {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hne : pr ≠ pr0) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [hne])

/-- `admit` by a pull request that places another revision than the approved one is
rejected. -/
theorem admit_rejected_of_head {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hne : pr.head ≠ rec.revision) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [PullRequest.places, hne])

/-- `admit directly` into a destination that admits by incubation only is rejected. -/
theorem admitDirectly_rejected_of_incubation {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hd : direct w.policy q.destination = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [hd]
  · rfl

/-- `admit directly` of a result that already exists (in an experiment or anywhere else in
its lifecycle) is rejected. -/
theorem admitDirectly_rejected_of_existing {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} {x : Lifecycle} (hs : s.stage = some x) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step, hs]

/-- After the first release 0.1, `admit directly` with an approval by an actor who is not
authorized is rejected. -/
theorem admitDirectly_rejected_of_unauthorized {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hu : auth rec.actor = false) (hw : w.beforeFirstRelease = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [byMaintainer, hu, hw]
  · rfl

/-- `admit directly` with an approval by an actor who is not authorized, by a pull request that
does not meet the conditions of the delegation for the assessment, is rejected in every
world. -/
theorem admitDirectly_rejected_of_not_delegated {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hu : auth rec.actor = false)
    (hd : pr.delegates (q.assess w.policy) = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [grants, byMaintainer, hu, hd]
  · rfl

/-- After the first release 0.1, `admit directly` without an eligible assessment at the head
revision is rejected. -/
theorem admitDirectly_rejected_of_not_eligible {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (he : (q.assess w.policy).outcome ≠ .eligible)
    (hw : w.beforeFirstRelease = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [byMaintainer, he, hw]
  · rfl

/-- `admit directly` by a pull request that also changes the policy, the evaluator or the
evidence of another result is rejected. -/
theorem admitDirectly_rejected_of_unclean {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hc : pr.clean = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [PullRequest.places, hc]
  · rfl

/-- An assessment of another revision or evidence snapshot than the current one (a replay of
an old assessment) is rejected in every stage, `needs revalidation` included. -/
theorem assess_rejected_of_stale {q : Request}
    (hq : q.revision ≠ w.revision ∨ q.evidenceSnapshot ≠ w.evidenceSnapshot) :
    step auth w s (.assess q) = none := by
  have : fits s w q = false := by
    cases hf : fits s w q
    · rfl
    · obtain ⟨_, h2, h3⟩ := fits_iff.mp hf
      rcases hq with hq | hq <;> contradiction
  simp [step, this]

/-- Reassessing an invalidated admitted result for another destination is rejected. -/
theorem revalidate_rejected_of_destination {q : Request} {p : Placement}
    (hs : s.stage = some .needsRevalidation) (hp : s.placement = some p)
    (hd : q.destination ≠ p.record.destination) : step auth w s (.assess q) = none := by
  simp [step, hs, hp, hd]

/-- Reassessing an invalidated admitted result at another revision, or under another policy
version or digest, than its approval record never keeps it admitted, even when the new
assessment is eligible: the new revision or policy needs its own approval and admission. -/
theorem revalidate_not_admitted_of_basis {q : Request} {p : Placement}
    (hs : s.stage = some .needsRevalidation) (hp : s.placement = some p)
    (hb : p.sameBasis (q.assess w.policy) = false) (h : step auth w s (.assess q) = some s') :
    s'.stage ≠ some .admitted := by
  simp only [step, hs, hp, hb] at h
  repeat' split at h
  all_goals first | (simp_all; done) | (injection h with h; subst h; simp)

/-- After the first release 0.1, reassessing an invalidated admitted result whose placement was
not approved by a maintainer (one admitted under the delegation) never keeps it admitted, even
when the new assessment is eligible: it needs a maintainer's approval and a new admission. -/
theorem revalidate_not_admitted_of_delegated {q : Request} {p : Placement}
    (hs : s.stage = some .needsRevalidation) (hp : s.placement = some p)
    (hm : byMaintainer auth p.record p.assessment = false) (hw : w.beforeFirstRelease = false)
    (h : step auth w s (.assess q) = some s') : s'.stage ≠ some .admitted := by
  simp only [step, hs, hp, hm, hw] at h
  repeat' split at h
  all_goals first | (simp_all; done) | (injection h with h; subst h; simp)

/-- From `needs revalidation`, `approve`, `admit` and `admit directly` are rejected: the
result is reassessed first. -/
theorem needsRevalidation_rejects {rec : AdmissionRecord} {pr : PullRequest} {q : Request}
    (hs : s.stage = some .needsRevalidation) :
    step auth w s (.approve rec pr) = none ∧ step auth w s (.admit pr) = none ∧
      step auth w s (.admitDirectly q rec pr) = none :=
  ⟨by simp [step, hs], admit_rejected_of_not_approved (by simp [hs]),
    admitDirectly_rejected_of_existing hs⟩

/-! ## Target-specific implementation of a new backend stays the maintainer's (version 6)

The delegation does not place target-specific implementation of a new backend on `main`: such a
pull request is approved and placed only by a maintainer's approval, in every world. -/

/-- The delegation never covers a pull request that puts target-specific implementation of a
new backend on `main`. -/
theorem not_delegates_of_newTargetCode {pr : PullRequest} {a : Assessment}
    (h : pr.newTargetCode = true) : pr.delegates a = false := by
  simp [PullRequest.delegates, h]

/-- `approve` of such a pull request by an actor who is not authorized is rejected in every
world. -/
theorem approve_rejected_of_newTargetCode {rec : AdmissionRecord} {pr : PullRequest}
    {a : Assessment} (ha : s.assessment = some a) (hu : auth rec.actor = false)
    (h : pr.newTargetCode = true) : step auth w s (.approve rec pr) = none :=
  approve_rejected_of_not_delegated ha hu (not_delegates_of_newTargetCode h)

/-- `admit directly` by such a pull request, with an approval by an actor who is not
authorized, is rejected in every world. -/
theorem admitDirectly_rejected_of_newTargetCode {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hu : auth rec.actor = false) (h : pr.newTargetCode = true) :
    step auth w s (.admitDirectly q rec pr) = none :=
  admitDirectly_rejected_of_not_delegated hu (not_delegates_of_newTargetCode h)

/-! ## Retain stays the maintainer's

The delegation does not place a result into `retain`, and does not move a result that a
maintainer retained: once a result has a retain record, it is approved and admitted again only
by a maintainer's approval, in every world. -/

/-- The delegation never covers the destination `retain`. -/
theorem not_delegates_of_retain {pr : PullRequest} {a : Assessment}
    (hd : a.destination = .retain) :
    pr.delegates a = false := by
  simp [PullRequest.delegates, hd]

/-- `approve` of a retained result (one with a retain record) without a maintainer's approval is
rejected, in every world. -/
theorem approve_rejected_of_retained {rec : AdmissionRecord} {pr : PullRequest} {a : Assessment}
    (hr : s.retainRecord ≠ none) (ha : s.assessment = some a)
    (hm : byMaintainer auth rec a = false) : step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split <;> simp_all

/-- `admit` of a retained result without a maintainer's approval is rejected, in every world. -/
theorem admit_rejected_of_retained {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : s.retainRecord ≠ none) (hm : byMaintainer auth rec a = false) :
    step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [hm, Option.isNone_iff_eq_none, hr])

/-- What a retain record keeps true: every placement and every approval of the result is a
maintainer's. -/
def RetainedByMaintainer (auth : String → Bool) (s : State) : Prop :=
  s.retainRecord ≠ none →
    (∀ p, s.placement = some p → byMaintainer auth p.record p.assessment = true) ∧
    (∀ a rec pr, s.stage = some .approved → s.assessment = some a →
      s.approval = some (rec, pr) → byMaintainer auth rec a = true)

theorem RetainedByMaintainer.step (hi : RetainedByMaintainer auth s)
    (h : step auth w s e = some s') : RetainedByMaintainer auth s' := by
  unfold RetainedByMaintainer at *
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at *
    simp_all
  -- The steps into `approved` and `admit directly`: the guard of the world.
  all_goals
    intro hr
    rename_i hg
    first
      | exact hg.1.1.2.resolve_right fun h => hr h.2
      | exact hg.1.1.1.2.resolve_right fun h => hr h.2

/-- **Retain stays the maintainer's.** At the end of every finite trace from an initial state,
a result with a retain record (one that a maintainer retained, at any step of the trace) is
approved and placed only by a maintainer's approval: the delegation before the first release
0.1 does not move it. -/
theorem retained_by_maintainer {s0 : State} {tr : List (World × Event)} (h0 : Initial s0)
    (h : run auth s0 tr = some s) : RetainedByMaintainer auth s := by
  have base : RetainedByMaintainer auth s0 := by
    cases h0 <;> simp [RetainedByMaintainer]
  clear h0
  induction tr generalizing s0 with
  | nil => cases h; exact base
  | cons x tr ih =>
    obtain ⟨w', e'⟩ := x
    simp only [Lifecycle.run] at h
    cases hs : Lifecycle.step auth w' s0 e' with
    | none => simp [hs] at h
    | some t => rw [hs] at h; exact ih h (base.step hs)

/-- At the end of every finite trace from an initial state, a result placed into `retain` was
placed by a maintainer's approval: the delegation does not cover that destination. -/
theorem retain_placed_by_maintainer {s0 : State} {tr : List (World × Event)} (h0 : Initial s0)
    (h : run auth s0 tr = some s) {p : Placement} (hp : s.placement = some p)
    (hd : p.record.destination = .retain) : byMaintainer auth p.record p.assessment = true := by
  obtain ⟨hb, hg, _, _⟩ := ((Inv.initial h0).run h).placement p hp
  have hd' : p.assessment.destination = .retain := (binds_iff.mp hb).2.2.2.1 ▸ hd
  simpa [grants, not_delegates_of_retain hd'] using hg

end Lifecycle

end Governance
