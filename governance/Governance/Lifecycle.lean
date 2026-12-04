import Governance.Properties

/-!
# The lifecycle of a result as a transition system

`docs/placement-policy.md` (Lifecycle and authority) states the states of a result, the
events that move it and the guard of every transition. This module gives that table as a
function, `Lifecycle.step`, that returns `none` for a transition whose guard fails, and proves
of every finite trace from an initial state:

* every admitted result has an admission: an approval record that was current for the
  eligible assessment it was admitted on (same result, revision, destination, policy version
  and digest, evidence snapshot, by an authorized actor), placed by a pull request of exactly
  that revision and destination that changes neither the policy, the evaluator nor the
  evidence of another result; and its present assessment is eligible, at the revision and
  under the policy version and digest of that approval record, and current for the world of
  the step that entered `admitted` (`admitted_safe`, `newly_admitted`);
* a result that is not validated (researching, evaluated, needs revalidation, retained or
  withdrawn) becomes eligible, approved or admitted again only through an `assess` of that
  result at the current revision and evidence snapshot under the current policy, with outcome
  eligible (`validated_requires_assess`, `needsRevalidation_requires_assess`);
* the bypass transitions are rejected (the theorems `*_rejected*` below). Of these,
  `step_admitted_from`, `step_approved_from`, `admit_rejected_of_stale` and
  `admit_rejected_of_other_pull_request` reject transitions that a trace from an initial state
  can attempt. `admit_rejected_of_revision`, `_of_policy`, `_of_snapshot`, `_of_unauthorized`
  and `approve_rejected_of_assessment` concern states that no trace from an initial state
  reaches: in every reachable state an approved result's approval record is current for its
  assessment, and an eligible result's assessment is eligible (`Inv.approved`,
  `Inv.eligible`). They show that `admit` and `approve` check those guards again themselves,
  as defense in depth.

The states and events are `Governance.Lifecycle` and `Governance.LifecycleEvent` of
`Governance.Model`, with the document's names; the assessment, its eligibility and the
currency of an approval are those of `Governance.Evaluate` (`Request.assess`,
`AdmissionRecord.currentFor`), not redefined here.

What the model takes as given (Trust boundaries): the world of each step (the policy in force,
the result's revision and evidence snapshot) as reported by the collector, the set of
authorized actors (an agent is never in it), and what a pull request changes.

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
  `retain` also needs a nonempty reference to the retain record.
* `assess` is not an event of `approved` (the table does not list it there): an approved
  result is first invalidated.
* The document has no state "archived"; `retained` is its name for a result that stays.
-/

namespace Governance

namespace Lifecycle

/-- A pull request that places or creates a result, as far as the lifecycle needs it: what it
places, and whether it also changes the policy (`docs/placement-policy.md`, `governance/`),
the evaluator (`experiments/placement-policy/`) or the evidence of another result. -/
structure PullRequest where
  result : ResultId
  destination : Destination
  /-- The revision of the result that the pull request places. -/
  head : Revision
  changesPolicy : Bool
  changesEvaluator : Bool
  changesOtherEvidence : Bool
  deriving DecidableEq, Repr

/-- The pull request changes neither the policy, nor the evaluator, nor the evidence of
another result. -/
def PullRequest.clean (pr : PullRequest) : Bool :=
  !pr.changesPolicy && !pr.changesEvaluator && !pr.changesOtherEvidence

/-- The pull request is one an approval record may be valid for: it is clean, and places
exactly the result, destination and revision of the record. -/
def PullRequest.places (pr : PullRequest) (rec : AdmissionRecord) : Bool :=
  pr.clean && pr.result == rec.result && pr.destination == rec.destination &&
    pr.head == rec.revision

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

/-- An assessment is current for the world when it was made under the policy in force (its
version and digest), at the current revision and on the current evidence snapshot. -/
def _root_.Governance.Assessment.currentIn (a : Assessment) (w : World) : Bool :=
  a.policy == w.policy.version && a.revision == w.revision &&
    a.evidenceSnapshot == w.evidenceSnapshot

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
              if p.sameBasis (q.assess w.policy) then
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
    | some .eligible, some a =>
      if a.currentIn w && rec.currentFor a auth && pr.places rec &&
          byIncubation w.policy a.destination then
        some { s with stage := some .approved, approval := some (rec, pr) }
      else none
    | _, _ => none
  | .admit pr =>
    match s.stage, s.assessment, s.approval with
    | some .approved, some a, some (rec, pr0) =>
      if pr = pr0 then
        if a.currentIn w && rec.currentFor a auth && pr.places rec then
          some { s with stage := some .admitted, approval := none, placement := some ⟨rec, a, pr⟩ }
        else none
      else none
    | _, _, _ => none
  | .admitDirectly q rec pr =>
    match s.stage with
    | none =>
      if fits s w q && rec.currentFor (q.assess w.policy) auth && pr.places rec &&
          direct w.policy q.destination then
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
    p.record.currentFor p.assessment auth = true ∧ p.assessment.result = s.result ∧
      p.pullRequest.places p.record = true
  admitted : s.stage = some .admitted → ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
    a.outcome = .eligible ∧ a.destination = p.record.destination
  needsRevalidation : s.stage = some .needsRevalidation → ∃ p, s.placement = some p
  eligible : s.stage = some .eligible → ∃ a, s.assessment = some a ∧ a.outcome = .eligible
  approved : s.stage = some .approved → ∃ a rec pr, s.assessment = some a ∧
    s.approval = some (rec, pr) ∧ rec.currentFor a auth = true
  retained : s.stage = some .retained → ∃ d r, s.decision = some d ∧ s.retainRecord = some r ∧
    auth d.actor = true ∧ d.result = s.result ∧ r ≠ ""
  withdrawn : s.stage = some .withdrawn → ∃ d, s.decision = some d ∧ auth d.actor = true ∧
    d.result = s.result

theorem Inv.initial (h : Initial s) : Inv auth s := by
  cases h <;> constructor <;> simp

/-- The record of a placement approves, and binds the result, revision, destination, policy
and evidence snapshot of the assessment it was current for. -/
theorem placement_record {rec : AdmissionRecord} {a : Assessment}
    (h : rec.currentFor a auth = true) : rec.result = a.result ∧ rec.destination = a.destination :=
  ⟨(Request.currentFor_iff.mp h).2.2.1, (Request.currentFor_iff.mp h).2.2.2.2.1⟩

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

/-- A step into `approved` leaves an approval record current for the assessment. -/
theorem step_approved (h : step auth w s e = some s') :
    s'.stage = some .approved → ∃ a rec pr, s'.assessment = some a ∧
      s'.approval = some (rec, pr) ∧ rec.currentFor a auth = true := by
  transitions e h <;> simp_all

/-- A step into `admitted` leaves a placement whose approval record is at the revision and
under the policy version and digest of the assessment. -/
theorem step_admitted_basis (h : step auth w s e = some s') :
    s'.stage = some .admitted → ∃ a p, s'.assessment = some a ∧ s'.placement = some p ∧
      p.record.revision = a.revision ∧ p.record.policyVersion = a.policy.version ∧
      p.record.policyDigest = a.policy.digest := by
  transitions e h <;> simp_all [Request.currentFor_iff, sameBasis_iff]

/-! Each field of `Inv` after a step, proved on its own so that each case split stays small. -/

private theorem step_inv_assessment (h1 : ∀ a, s.assessment = some a → a.result = s.result)
    (h : step auth w s e = some s') : ∀ a, s'.assessment = some a → a.result = s'.result := by
  transitions e h <;> simp_all [fits_iff, Request.currentFor_iff]

private theorem step_inv_placement (h1 : ∀ a, s.assessment = some a → a.result = s.result)
    (h2 : ∀ p, s.placement = some p →
      p.record.currentFor p.assessment auth = true ∧ p.assessment.result = s.result ∧
        p.pullRequest.places p.record = true)
    (h : step auth w s e = some s') : ∀ p, s'.placement = some p →
      p.record.currentFor p.assessment auth = true ∧ p.assessment.result = s'.result ∧
        p.pullRequest.places p.record = true := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all [fits_iff, Request.currentFor_iff]

private theorem step_inv_admitted (h : step auth w s e = some s') :
    s'.stage = some .admitted → ∃ a p, s'.assessment = some a ∧ s'.placement = some p ∧
      a.outcome = .eligible ∧ a.destination = p.record.destination := by
  transitions e h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *
    simp_all [fits_iff, Request.currentFor_iff]

private theorem step_inv_needsRevalidation
    (h3 : s.stage = some .admitted → ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
      a.outcome = .eligible ∧ a.destination = p.record.destination)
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

/-- **Safety.** At the end of every finite trace from an initial state whose last step is
`(w, e)`, an admitted result has a placement whose approval record was current for the eligible
assessment it was admitted on (the same result, revision, destination, policy version and digest
and evidence snapshot, an approving decision, an authorized actor), placed by a clean pull
request of exactly that result, destination and revision. Its present assessment, the latest
one, is eligible, for the same result and destination, at the revision and under the policy
version and digest of that approval record (only the evidence snapshot may differ from the
record's), and current for `w`, the world of that last step, which is the step that entered
`admitted` (no event keeps an admitted result admitted, `step_admitted_from`). It is not claimed
to be current now, for any later world: a later change of the world is noticed only through
`invalidate`. -/
theorem admitted_safe {s0 : State} {tr : List (World × Event)} (h0 : Initial s0)
    (h : run auth s0 (tr ++ [(w, e)]) = some s) (ha : s.stage = some .admitted) :
    ∃ a p, s.assessment = some a ∧ s.placement = some p ∧
      p.record.currentFor p.assessment auth = true ∧ p.pullRequest.places p.record = true ∧
      a.outcome = .eligible ∧ a.currentIn w = true ∧ a.result = s.result ∧
      p.record.result = s.result ∧ a.destination = p.record.destination ∧
      p.record.revision = a.revision ∧ p.record.policyVersion = a.policy.version ∧
      p.record.policyDigest = a.policy.digest := by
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
    obtain ⟨hpc, hpr, hpl⟩ := hi.placement p hsp
    have hr := placement_record hpc
    exact ⟨a, p, hsa, hsp, hpc, hpl, he, hc, hi.assessment a hsa, hr.1.trans hpr, hd, hrv, hpv,
      hpd⟩

/-- **Newly admitted.** A step into `admitted` other than a reassessment of an admitted result
(from `needs revalidation`) places it on exactly its present assessment, with an approval
record current for that assessment, which is current for the world of the step, by a pull
request that places exactly that revision. -/
theorem newly_admitted (h : step auth w s e = some s')
    (hs : s.stage ≠ some .needsRevalidation) (ha : s'.stage = some .admitted) :
    ∃ p, s'.placement = some p ∧ s'.assessment = some p.assessment ∧
      p.record.currentFor p.assessment auth = true ∧ p.assessment.currentIn w = true ∧
      p.pullRequest.places p.record = true := by
  transitions e h <;> simp_all [currentIn_iff, fits_iff, Bool.and_eq_true]

/-! ## No validation without a fresh assessment -/

/-- A step from a stage that is not validated into one that is happens only by an `assess` of
the current revision and evidence snapshot, under the policy in force, with outcome eligible,
and the new assessment is that one. -/
theorem step_validated {x y : Lifecycle} (hs : s.stage = some x) (hx : x.validated = false)
    (h : step auth w s e = some s') (hy : s'.stage = some y) (hv : y.validated = true) :
    ∃ q, e = .assess q ∧ fits s w q = true ∧ (q.assess w.policy).outcome = .eligible ∧
      s'.assessment = some (q.assess w.policy) := by
  transitions e h
  all_goals simp only [hs, Option.some.injEq, reduceCtorEq] at *
  all_goals subst_vars
  all_goals simp_all [Lifecycle.validated]

/-- **No validation without a fresh assessment.** A trace that takes a result from a stage that
is not validated (researching, evaluated, needs revalidation, retained, withdrawn) to one that
is (eligible, approved, admitted) contains an `assess` of that result, of the revision and
evidence snapshot current at that step, under the policy in force, with outcome eligible. -/
theorem validated_requires_assess {x y : Lifecycle} {tr : List (World × Event)}
    (hs : s.stage = some x) (hx : x.validated = false) (h : run auth s tr = some s')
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
        obtain ⟨pre, w, q, post, htr, h0, h1, h2, h3⟩ := ih hz hzv h
        exact ⟨(w', e') :: pre, w, q, post, by simp [htr], h0.trans (step_result ht), h1, h2, h3⟩
      | true =>
        obtain ⟨q, rfl, hf, he, _⟩ := step_validated hs hx ht hz hzv
        obtain ⟨h0, h1, h2⟩ := fits_iff.mp hf
        exact ⟨[], w', q, tr, rfl, h0, h1, h2, he⟩

/-- An invalidated admitted result (`needs revalidation`) is eligible, approved or admitted
again only after a fresh eligible assessment of that result at the current revision and
evidence. -/
theorem needsRevalidation_requires_assess {y : Lifecycle} {tr : List (World × Event)}
    (hs : s.stage = some .needsRevalidation) (h : run auth s tr = some s')
    (hy : s'.stage = some y) (hv : y.validated = true) :
    ∃ pre w q post, tr = pre ++ (w, .assess q) :: post ∧ q.result = s.result ∧
      q.revision = w.revision ∧ q.evidenceSnapshot = w.evidenceSnapshot ∧
      (q.assess w.policy).outcome = .eligible :=
  validated_requires_assess hs rfl h hy hv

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

/-- `approve` is rejected unless the result is eligible: evaluated → approved is rejected. -/
theorem approve_rejected_of_not_eligible {rec : AdmissionRecord} {pr : PullRequest}
    (hs : s.stage ≠ some .eligible) : step auth w s (.approve rec pr) = none := by
  simp only [step]
  split
  · rename_i hst _; exact absurd hst hs
  · rfl

/-- Only `eligible` leads to `approved`, by `approve`: every other source state, reachable or
not, is rejected. -/
theorem step_approved_from (h : step auth w s e = some s') (ha : s'.stage = some .approved) :
    s.stage = some .eligible := by
  refine Decidable.byContradiction fun hne => ?_
  transitions e h
  all_goals simp_all

/-- `approve` is rejected when the assessment it is bound to is not eligible.

Defense in depth: no trace from an initial state reaches an eligible state whose assessment is
not eligible (`Inv.eligible`), and `approve` is rejected in every other state; the theorem shows
that `approve` checks the outcome again itself. -/
theorem approve_rejected_of_assessment {rec : AdmissionRecord} {pr : PullRequest}
    {a : Assessment} (ha : s.assessment = some a) (he : a.outcome ≠ .eligible) :
    step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split
  · rename_i a' _ h'; cases h'
    simp [Request.not_currentFor_of_not_eligible he]
  · rfl

/-- `approve` by an actor who is not authorized (an agent, for one) is rejected. -/
theorem approve_rejected_of_unauthorized {rec : AdmissionRecord} {pr : PullRequest}
    (hu : auth rec.actor = false) : step auth w s (.approve rec pr) = none := by
  simp only [step]
  split
  · simp [AdmissionRecord.currentFor, hu]
  · rfl

/-- `approve` for a pull request that also changes the policy, the evaluator or the evidence
of another result is rejected. -/
theorem approve_rejected_of_unclean {rec : AdmissionRecord} {pr : PullRequest}
    (hc : pr.clean = false) : step auth w s (.approve rec pr) = none := by
  simp only [step]
  split
  · simp [PullRequest.places, hc]
  · rfl

/-- `approve` on an assessment that is no longer current (the policy, the revision or the
evidence changed) is rejected. -/
theorem approve_rejected_of_stale {rec : AdmissionRecord} {pr : PullRequest} {a : Assessment}
    (ha : s.assessment = some a) (hc : a.currentIn w = false) :
    step auth w s (.approve rec pr) = none := by
  simp only [step, ha]
  split
  · rename_i a' _ h'; cases h'; simp [hc]
  · rfl

/-- The common shape of a rejected `admit`: a guard on the approved state fails. -/
private theorem admit_rejected {pr pr0 : PullRequest} {rec : AdmissionRecord} {a : Assessment}
    (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hg : (decide (pr = pr0) && a.currentIn w && rec.currentFor a auth && pr.places rec) = false) :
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
is not current for its assessment (`Inv.approved`), so this guard of `admit` is never the one
that rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_revision {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.revision ≠ a.revision) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [Request.not_currentFor_of_revision hr])

/-- `admit` with an approval under another policy version or digest is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
is not current for its assessment (`Inv.approved`), so this guard of `admit` is never the one
that rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_policy {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.policyVersion ≠ a.policy.version ∨ rec.policyDigest ≠ a.policy.digest) :
    step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [Request.not_currentFor_of_policy hr])

/-- `admit` with an approval on another evidence snapshot is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
is not current for its assessment (`Inv.approved`), so this guard of `admit` is never the one
that rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_snapshot {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hr : rec.evidenceSnapshot ≠ a.evidenceSnapshot) : step auth w s (.admit pr) = none := by
  have : rec.currentFor a auth = false := by
    cases hc : rec.currentFor a auth
    · rfl
    · exact absurd (Request.currentFor_iff.mp hc).2.2.2.2.2.2.2.1 hr
  exact admit_rejected ha hp (by simp [this])

/-- `admit` by an approval whose actor is not authorized is rejected.
Defense in depth: no trace from an initial state reaches an approved state whose approval record
is not current for its assessment (`Inv.approved`), so this guard of `admit` is never the one
that rejects in such a trace; the theorem shows that `admit` checks it again itself. -/
theorem admit_rejected_of_unauthorized {pr pr0 : PullRequest} {rec : AdmissionRecord}
    {a : Assessment} (ha : s.assessment = some a) (hp : s.approval = some (rec, pr0))
    (hu : auth rec.actor = false) : step auth w s (.admit pr) = none :=
  admit_rejected ha hp (by simp [AdmissionRecord.currentFor, hu])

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

/-- `admit directly` with an approval by an actor who is not authorized is rejected. -/
theorem admitDirectly_rejected_of_unauthorized {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (hu : auth rec.actor = false) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [AdmissionRecord.currentFor, hu]
  · rfl

/-- `admit directly` without an eligible assessment at the head revision is rejected. -/
theorem admitDirectly_rejected_of_not_eligible {q : Request} {rec : AdmissionRecord}
    {pr : PullRequest} (he : (q.assess w.policy).outcome ≠ .eligible) :
    step auth w s (.admitDirectly q rec pr) = none := by
  simp only [step]
  split
  · simp [Request.not_currentFor_of_not_eligible he]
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

/-- From `needs revalidation`, `approve`, `admit` and `admit directly` are rejected: the
result is reassessed first. -/
theorem needsRevalidation_rejects {rec : AdmissionRecord} {pr : PullRequest} {q : Request}
    (hs : s.stage = some .needsRevalidation) :
    step auth w s (.approve rec pr) = none ∧ step auth w s (.admit pr) = none ∧
      step auth w s (.admitDirectly q rec pr) = none :=
  ⟨approve_rejected_of_not_eligible (by simp [hs]), admit_rejected_of_not_approved (by simp [hs]),
    admitDirectly_rejected_of_existing hs⟩

/-! ## Concrete traces

Non-vacuity: the guards can be met. A result for `model-kernel` with one piece of mechanical,
proven evidence for each requirement is eligible under `V0.policy`; it goes from researching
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

def world : World := ⟨V0.policy, revision, "snapshot-1"⟩
/-- The evidence changed: a new snapshot. -/
def changed : World := ⟨V0.policy, revision, "snapshot-2"⟩
/-- The result changed: a new revision, with its evidence on a new snapshot. -/
def moved : World := ⟨V0.policy, revision2, "snapshot-2"⟩

/-- A request of the result at `rev` for the destination of `dp`, with one piece of mechanical,
proven evidence for each requirement of `dp`. -/
def request (snapshot : String) (rev : Revision := revision)
    (dp : DestinationPolicy := V0.modelKernel) : Request where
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
  policyVersion := V0.policy.version.version
  policyDigest := V0.policy.version.digest
  evidenceSnapshot := snapshot
  actor := actor
  decision := .approve
  reference := "review"

def pullRequest : PullRequest :=
  ⟨result, .modelKernel, revision, false, false, false⟩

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
    (request "snapshot-1" (dp := V0.sharedMath)).outcome V0.policy = .eligible := by
  decide

/-- Direct admission into `shared-math`, which admits by incubation only, is rejected, with an
eligible assessment, an authorized approval current for it and a clean pull request. -/
theorem sharedMath_direct_rejected :
    ({ record "owner" "snapshot-1" with destination := .sharedMath }).currentFor
      ((request "snapshot-1" (dp := V0.sharedMath)).assess V0.policy) authorized ∧
    (step authorized world absent
      (.admitDirectly (request "snapshot-1" (dp := V0.sharedMath))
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

end Example

end Lifecycle

end Governance
