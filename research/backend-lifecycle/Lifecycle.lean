/-!
# A model of scoped backend admission, support, revalidation and retirement

A small, self-contained model of the proposal in `PROPOSAL.md`. It depends on Lean core only and
is checked with `lean research/backend-lifecycle/Lifecycle.lean` (no Lake build, no mathlib).

* **Stages.** `Stage` is the lifecycle of a backend fragment; production readiness is a separate
  flag of `State`, not a stage.
* **Conditions.** A `Condition` of the admission profile has a status `CondStatus`: met, unmet,
  not applicable or unknown. Applicability (`Condition.applies`) follows the properties that the
  fragment claims and the decision level (`Level`: admission to main, public support, production
  readiness), never the backend: `Candidate` has no name field, so the evaluator cannot treat
  one backend differently from another.
* **Evidence.** An `Evidence` item names the condition, its kind, whether it holds and the
  identity it was produced under (shared IR, adapter, toolchain, runtime, consumer revisions).
  It is fresh for the condition only if the identity agrees with the candidate's current one on
  the components the condition depends on (`Condition.deps`); stale evidence neither supports
  nor opposes. Only accepted kinds count (`Condition.accepts`): a passing sample is not a proof,
  and an agent's reading or a project-level statement is no attestation. Fresh failed evidence
  makes its condition unmet even where the claims make it not applicable. Beyond that, every
  failed piece of evidence (fresh or stale, of any kind, applicable or not) is an open problem
  (`openProblems`) that keeps the candidate ineligible until a `Resolution` records an
  independent review and fresh, accepted, holding evidence of the fix.
* **Evaluation.** `evaluate` returns `eligibleForReview` or the list of gaps. It never moves a
  stage.
* **Transitions.** `step` moves a stage only with a valid recorded review (role, decision,
  rationale, the evidence snapshot it is bound to, the evidence it cites); entering
  `admittedFragment` or `supported`, and setting `productionReady`, also need eligibility at the
  matching level and a maintainer's review.
* **Mutated rules.** `Rules` has four switches; `base` is the proposal, `m1` to `m4` are the
  mutated rules of the pre-registration.

Everything below is decided by the kernel (`decide`, `rfl`) or proven; no `native_decide`, no
`sorry`. The model checks the logic of the criteria, not the evidence: the evidence items of the
Rust, WGSL and Go candidates at the end are transcribed from `APPLICATION.md` (assumed).
-/

namespace BackendLifecycle

/-! ## Stages, statuses, properties, levels -/

inductive Stage where
  | candidate | researchProbe | deferred | admittedFragment | supported | deprecated | retired
  deriving DecidableEq, Repr

inductive CondStatus where
  | met | unmet | notApplicable | unknown
  deriving DecidableEq, Repr

/-- Properties that a fragment may claim, and that a target may provide. -/
inductive Property where
  | u32 | f32 | refinedInput | declaredFailure
  deriving DecidableEq, Repr

/-- The three separate decisions. -/
inductive Level where
  | admission | support | production
  deriving DecidableEq, Repr

def Level.rank : Level → Nat
  | .admission => 0
  | .support => 1
  | .production => 2

/-! ## Identity and evidence -/

inductive Component where
  | sharedIr | adapter | toolchain | runtime | consumer
  deriving DecidableEq, Repr

/-- Revisions (as numbers) of what evidence can depend on. -/
structure Identity where
  sharedIr : Nat
  adapter : Nat
  toolchain : Nat
  runtime : Nat
  consumer : Nat
  deriving DecidableEq, Repr

def Identity.get (i : Identity) : Component → Nat
  | .sharedIr => i.sharedIr
  | .adapter => i.adapter
  | .toolchain => i.toolchain
  | .runtime => i.runtime
  | .consumer => i.consumer

def Identity.bump (i : Identity) : Component → Identity
  | .sharedIr => { i with sharedIr := i.sharedIr + 1 }
  | .adapter => { i with adapter := i.adapter + 1 }
  | .toolchain => { i with toolchain := i.toolchain + 1 }
  | .runtime => { i with runtime := i.runtime + 1 }
  | .consumer => { i with consumer := i.consumer + 1 }

inductive Kind where
  | proof | sampleRun | toolCheck | oracleRun | controlRun | witness | targetExecution | record
  | maintainerAttestation | agentReading
  /-- a project-level statement that is not a per-fragment decision (accepted by nothing) -/
  | projectStatement
  deriving DecidableEq, Repr

inductive Condition where
  /-- every claimed property is a declared capability of the target (computed) -/
  | capability
  /-- the lowering is an instance of the shared semantic/transform contracts -/
  | sharedContract
  /-- unsupported requests are refused explicitly, with a refusal kind -/
  | refusal
  /-- scoped proof that the lowering preserves the semantics -/
  | loweringProof
  /-- a witness that the checked lowering accepts some program of the fragment -/
  | nonVacuity
  /-- the printed text passes the target toolchain -/
  | toolchainValidation
  /-- executed output agrees with an independent oracle -/
  | oracleAgreement
  /-- negative controls (wrong lowering, invalid source, unsupported requests) are caught -/
  | negativeControls
  /-- a concrete consumer benefit over alternatives, judged by a maintainer -/
  | consumerBenefit
  /-- dependencies, licensing, security and maintenance burden, judged by a maintainer -/
  | maintenance
  | floatSemantics
  | contractionPolicy
  | refinementBoundary
  | declaredFailure
  /-- a feature coverage and regression record for the fragment -/
  | coverageRecord
  /-- documented compatibility and migration expectations -/
  | compatibility
  /-- execution on each stated target environment -/
  | targetExecution
  deriving DecidableEq, Repr

def Condition.all : List Condition :=
  [.capability, .sharedContract, .refusal, .loweringProof, .nonVacuity, .toolchainValidation,
   .oracleAgreement, .negativeControls, .consumerBenefit, .maintenance, .floatSemantics,
   .contractionPolicy, .refinementBoundary, .declaredFailure, .coverageRecord, .compatibility,
   .targetExecution]

/-- Applicability follows the claimed properties and the level, nothing else. -/
def Condition.applies (claims : List Property) (L : Level) : Condition → Bool
  | .floatSemantics | .contractionPolicy => claims.contains .f32
  | .refinementBoundary => claims.contains .refinedInput
  | .declaredFailure => claims.contains .declaredFailure
  | .coverageRecord | .compatibility => decide (1 ≤ L.rank)
  | .targetExecution => decide (2 ≤ L.rank)
  | _ => true

/-- Which kinds of evidence can support or oppose a condition. -/
def Condition.accepts : Condition → Kind → Bool
  | .sharedContract, .proof => true
  | .refusal, .proof | .refusal, .controlRun => true
  | .loweringProof, .proof => true
  | .nonVacuity, .witness => true
  | .toolchainValidation, .toolCheck => true
  | .oracleAgreement, .oracleRun => true
  | .negativeControls, .controlRun => true
  | .consumerBenefit, .maintainerAttestation => true
  | .maintenance, .maintainerAttestation => true
  | .floatSemantics, .proof => true
  | .contractionPolicy, .proof | .contractionPolicy, .targetExecution => true
  | .refinementBoundary, .proof | .refinementBoundary, .controlRun => true
  | .declaredFailure, .proof => true
  | .coverageRecord, .record => true
  | .compatibility, .maintainerAttestation => true
  | .targetExecution, .targetExecution => true
  | _, _ => false

/-- The components whose change makes evidence for the condition stale (scoped invalidation). -/
def Condition.deps : Condition → List Component
  | .capability => []
  | .sharedContract => [.sharedIr]
  | .refusal | .loweringProof | .nonVacuity | .floatSemantics | .refinementBoundary
  | .declaredFailure => [.sharedIr, .adapter]
  | .toolchainValidation | .negativeControls | .coverageRecord => [.sharedIr, .adapter, .toolchain]
  | .oracleAgreement | .contractionPolicy | .targetExecution =>
      [.sharedIr, .adapter, .toolchain, .runtime]
  | .consumerBenefit | .compatibility => [.consumer]
  | .maintenance => [.consumer, .toolchain]

structure Evidence where
  cond : Condition
  kind : Kind
  holds : Bool
  ident : Identity
  deriving DecidableEq, Repr

def Evidence.fresh (cur : Identity) (e : Evidence) : Bool :=
  e.cond.deps.all (fun c => e.ident.get c == cur.get c)

inductive Role where
  | author | independentReviewer | maintainer
  deriving DecidableEq, Repr

/-- The record that resolves a failed piece of evidence: an independent review (not by the
author) with a rationale, and the evidence that shows the problem fixed. -/
structure Resolution where
  failed : Evidence
  reviewer : Role
  rationale : String
  resolving : Evidence
  deriving DecidableEq, Repr

/-- A backend fragment proposed for a level. No name: the evaluator sees only data. -/
structure Candidate where
  claims : List Property
  provides : List Property
  current : Identity
  evidence : List Evidence
  resolutions : List Resolution
  deriving Repr

/-- A resolution counts when it is independent, has a rationale, names failed evidence of the
candidate, and the resolving evidence is the candidate's own, for the same condition, of an
accepted kind, fresh and holding. -/
def Resolution.valid (c : Candidate) (r : Resolution) : Bool :=
  r.reviewer != .author && !r.rationale.isEmpty && c.evidence.contains r.failed &&
    !r.failed.holds && c.evidence.contains r.resolving && r.resolving.cond == r.failed.cond &&
    r.failed.cond.accepts r.resolving.kind && r.resolving.fresh c.current && r.resolving.holds

def resolved (c : Candidate) (e : Evidence) : Bool :=
  c.resolutions.any (fun r => r.failed == e && r.valid c)

/-- Open problems: every failed piece of evidence, fresh or stale, of an accepted kind or not,
for an applicable condition or not, that no valid resolution covers. -/
def openProblems (c : Candidate) : List Evidence :=
  c.evidence.filter (fun e => !e.holds && !resolved c e)

/-! ## Evaluation, with the switches of the mutated rules -/

structure Rules where
  unknownAsMet : Bool := false
  ignoreApplicability : Bool := false
  checkStale : Bool := true
  requireReview : Bool := true

/-- The proposal. -/
def base : Rules := {}
/-- M1: `unknown` counted as `met`. -/
def m1 : Rules := { unknownAsMet := true }
/-- M2: applicability ignored (every condition applies: parity). -/
def m2 : Rules := { ignoreApplicability := true }
/-- M3: the review step removed from transitions. -/
def m3 : Rules := { requireReview := false }
/-- M4: staleness not checked. -/
def m4 : Rules := { checkStale := false }

def relevant (R : Rules) (c : Candidate) (k : Condition) : List Evidence :=
  c.evidence.filter (fun e => e.cond == k && k.accepts e.kind && (!R.checkStale || e.fresh c.current))

/-- Fresh failed evidence is checked first: a failed control makes its condition unmet even
when the claims do not make the condition applicable (a failed control is never ignored). -/
def status (R : Rules) (c : Candidate) (L : Level) (k : Condition) : CondStatus :=
  if (relevant R c k).any (fun e => !e.holds) then .unmet
  else if !R.ignoreApplicability && !k.applies c.claims L then .notApplicable
  else if k == .capability then
    (if c.claims.all (fun p => c.provides.contains p) then .met else .unmet)
  else if (relevant R c k).any (fun e => e.holds) then .met
  else .unknown

def CondStatus.counts (R : Rules) : CondStatus → Bool
  | .met | .notApplicable => true
  | .unknown => R.unknownAsMet
  | .unmet => false

def gaps (R : Rules) (c : Candidate) (L : Level) : List (Condition × CondStatus) :=
  Condition.all.filterMap (fun k =>
    let s := status R c L k
    if s.counts R then none else some (k, s))

def eligible (R : Rules) (c : Candidate) (L : Level) : Bool :=
  (gaps R c L).isEmpty && (openProblems c).isEmpty

/-- The only outcomes of an evaluation. Neither is a stage. -/
inductive Outcome where
  | eligibleForReview
  | notEligible (gaps : List (Condition × CondStatus)) (openProblems : List Evidence)
  deriving DecidableEq, Repr

def evaluate (R : Rules) (c : Candidate) (L : Level) : Outcome :=
  if eligible R c L then .eligibleForReview else .notEligible (gaps R c L) (openProblems c)

/-! ## Reviews and transitions -/

inductive Decision where
  | approve | reject
  deriving DecidableEq, Repr

structure Review where
  role : Role
  decision : Decision
  rationale : String
  /-- the evidence identity the review is bound to -/
  snapshot : Identity
  cited : List Evidence

/-- A recorded approval, bound to the current evidence identity, with a rationale and cited
evidence that the candidate actually has. -/
def Review.valid (c : Candidate) (r : Review) : Bool :=
  r.decision == .approve && !r.rationale.isEmpty && r.snapshot == c.current &&
    !r.cited.isEmpty && r.cited.all (fun e => c.evidence.contains e)

/-- Who may approve entering a stage. -/
def roleFor : Stage → Role → Bool
  | .candidate, r | .researchProbe, r | .deferred, r => r != .author
  | _, r => r == .maintainer

/-- The allowed edges. -/
def edge : Stage → Stage → Bool
  | .candidate, .researchProbe | .candidate, .deferred | .candidate, .retired => true
  | .researchProbe, .deferred | .researchProbe, .admittedFragment | .researchProbe, .retired => true
  | .deferred, .researchProbe | .deferred, .admittedFragment | .deferred, .retired => true
  | .admittedFragment, .supported | .admittedFragment, .deferred => true
  | .admittedFragment, .deprecated | .admittedFragment, .retired => true
  | .supported, .admittedFragment | .supported, .deprecated => true
  | .deprecated, .supported | .deprecated, .retired => true
  | .retired, .candidate => true
  | _, _ => false

/-- The level whose eligibility entering a stage needs. -/
def entryLevel : Stage → Option Level
  | .admittedFragment => some .admission
  | .supported => some .support
  | _ => none

structure State where
  stage : Stage
  productionReady : Bool
  deriving DecidableEq, Repr

inductive Event where
  | move (to : Stage)
  | markProductionReady
  | clearProductionReady
  deriving DecidableEq, Repr

def reviewOk (R : Rules) (c : Candidate) (roleOk : Role → Bool) : Option Review → Bool
  | none => !R.requireReview
  | some r => r.valid c && roleOk r.role

def levelOk (R : Rules) (c : Candidate) : Option Level → Bool
  | none => true
  | some L => eligible R c L

def step (R : Rules) (c : Candidate) (s : State) (r : Option Review) : Event → Option State
  | .move t =>
      if edge s.stage t && reviewOk R c (roleFor t) r && levelOk R c (entryLevel t) then
        some { stage := t, productionReady := s.productionReady && t == .supported }
      else none
  | .markProductionReady =>
      if s.stage == .supported && reviewOk R c (· == .maintainer) r && eligible R c .production then
        some { s with productionReady := true }
      else none
  | .clearProductionReady =>
      if reviewOk R c (· != .author) r then some { s with productionReady := false } else none

def run (R : Rules) (c : Candidate) : State → List (Option Review × Event) → Option State
  | s, [] => some s
  | s, (r, e) :: tr => match step R c s r e with
    | some s' => run R c s' tr
    | none => none

/-! ## Revalidation -/

inductive Trigger where
  /-- shared IR or semantic/transform contract changed -/
  | sharedChange
  /-- the backend's own lowering, printer or adapter changed -/
  | adapterChange
  /-- target compiler, validator or linker changed -/
  | toolchainChange
  /-- runtime, driver or ISA changed -/
  | runtimeChange
  /-- consumer, maintainer or dependency situation changed (incl. a security incident) -/
  | consumerChange
  deriving DecidableEq, Repr

def Trigger.component : Trigger → Component
  | .sharedChange => .sharedIr
  | .adapterChange => .adapter
  | .toolchainChange => .toolchain
  | .runtimeChange => .runtime
  | .consumerChange => .consumer

def Candidate.after (c : Candidate) (t : Trigger) : Candidate :=
  { c with current := c.current.bump t.component }

/-- An admitted or supported fragment whose evidence no longer makes it eligible needs a
review (keep, fix, narrow, suspend or retire); production readiness likewise. -/
def needsRevalidation (R : Rules) (c : Candidate) (s : State) : Bool :=
  (match s.stage with
   | .admittedFragment => !eligible R c .admission
   | .supported => !eligible R c .support
   | _ => false) || (s.productionReady && !eligible R c .production)

/-! ## General theorems -/

/-- Eligibility is exactly: every condition counts under the rules. -/
theorem gaps_nil_iff (R : Rules) (c : Candidate) (L : Level) :
    gaps R c L = [] ↔ ∀ k ∈ Condition.all, (status R c L k).counts R = true := by
  unfold gaps
  rw [List.filterMap_eq_nil_iff]
  constructor
  · intro h k hk
    have := h k hk
    simp only at this
    split at this
    · assumption
    · cases this
  · intro h k hk
    simp only [h k hk, ite_true]

/-- Eligibility is exactly: every condition counts under the rules, and no open problem. -/
theorem eligible_iff (R : Rules) (c : Candidate) (L : Level) :
    eligible R c L = true ↔
      (∀ k ∈ Condition.all, (status R c L k).counts R = true) ∧ openProblems c = [] := by
  unfold eligible
  rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff, gaps_nil_iff]

/-- Meeting every applicable condition yields `eligibleForReview`, and only that: an evaluation
is not a stage. -/
theorem evaluate_eligible (c : Candidate) (L : Level)
    (h : ∀ k ∈ Condition.all, status base c L k = .met ∨ status base c L k = .notApplicable)
    (ho : openProblems c = []) :
    evaluate base c L = .eligibleForReview := by
  have he : eligible base c L = true := by
    rw [eligible_iff]
    refine ⟨?_, ho⟩
    intro k hk
    rcases h k hk with h1 | h1 <;> rw [h1] <;> rfl
  unfold evaluate
  rw [he]
  rfl

/-- The maintainer's rule: failed evidence keeps every candidate ineligible, under any rules,
whether fresh or stale, of an accepted kind or not, for an applicable condition or not, until a
valid resolution covers it. -/
theorem failed_blocks_until_resolved (R : Rules) (c : Candidate) (L : Level) (e : Evidence)
    (he : e ∈ c.evidence) (hn : e.holds = false) (hr : resolved c e = false) :
    eligible R c L = false := by
  cases hel : eligible R c L
  · rfl
  · have ho := ((eligible_iff R c L).1 hel).2
    have : e ∈ openProblems c := by
      unfold openProblems
      rw [List.mem_filter]
      exact ⟨he, by simp [hn, hr]⟩
    rw [ho] at this
    cases this

/-- Under the proposal, `unknown` never counts: one unknown applicable condition blocks
eligibility. -/
theorem unknown_blocks (c : Candidate) (L : Level) (k : Condition) (hk : k ∈ Condition.all)
    (hu : status base c L k = .unknown) : eligible base c L = false := by
  cases he : eligible base c L
  · rfl
  · have := ((eligible_iff base c L).1 he).1 k hk
    rw [hu] at this
    cases this

theorem unmet_blocks (R : Rules) (c : Candidate) (L : Level) (k : Condition)
    (hk : k ∈ Condition.all) (hu : status R c L k = .unmet) : eligible R c L = false := by
  cases he : eligible R c L
  · rfl
  · have := ((eligible_iff R c L).1 he).1 k hk
    rw [hu] at this
    cases this

/-- A fresh failed piece of accepted evidence blocks eligibility, whatever the claims. -/
theorem failed_evidence_blocks (c : Candidate) (L : Level) (k : Condition) (e : Evidence)
    (hk : k ∈ Condition.all) (he : e ∈ c.evidence) (hc : e.cond = k)
    (ha : k.accepts e.kind = true) (hf : e.fresh c.current = true) (hn : e.holds = false) :
    eligible base c L = false := by
  have hany : (relevant base c k).any (fun e => !e.holds) = true := by
    rw [List.any_eq_true]
    refine ⟨e, ?_, by simp [hn]⟩
    unfold relevant
    rw [List.mem_filter]
    exact ⟨he, by simp [hc, ha, hf, base]⟩
  apply unmet_blocks base c L k hk
  unfold status
  rw [hany]
  rfl

/-- Under the proposal, a condition all of whose evidence is stale is not met. -/
theorem stale_not_met (c : Candidate) (L : Level) (k : Condition)
    (hstale : ∀ e ∈ c.evidence, e.cond = k → e.fresh c.current = false) (hcap : k ≠ .capability) :
    status base c L k ≠ .met := by
  have hrel : relevant base c k = [] := by
    unfold relevant
    rw [List.filter_eq_nil_iff]
    intro e he
    by_cases hc : e.cond = k
    · simp [base, hstale e he hc]
    · simp [hc]
  unfold status
  rw [hrel]
  have : (k == Condition.capability) = false := by simpa using hcap
  simp [this]
  split <;> simp

/-- Scoped invalidation: a change of components that a condition does not depend on leaves its
status unchanged. -/
theorem status_scoped (R : Rules) (c : Candidate) (L : Level) (k : Condition) (cur' : Identity)
    (h : ∀ x ∈ k.deps, c.current.get x = cur'.get x) :
    status R { c with current := cur' } L k = status R c L k := by
  have hrel : relevant R { c with current := cur' } k = relevant R c k := by
    unfold relevant
    apply List.filter_congr
    intro e _
    by_cases hc : e.cond = k
    · have hf : e.fresh cur' = e.fresh c.current := by
        unfold Evidence.fresh
        rw [hc]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, beq_iff_eq]
        constructor
        · intro H x hx
          rw [H x hx, h x hx]
        · intro H x hx
          rw [H x hx]
          exact h x hx
      simp only [hf]
    · have hb : (e.cond == k) = false := by simpa using hc
      simp [hb]
  unfold status
  simp only [hrel]

/-- H3, part 1: under the proposal, no event happens without a review record. -/
theorem step_requires_review (c : Candidate) (s : State) (e : Event) :
    step base c s none e = none := by
  cases e <;> simp [step, reviewOk, base]

/-- H3, part 2: entering `admittedFragment` or `supported` needs a valid maintainer review and
eligibility at the matching level. -/
theorem entry_requires_review (c : Candidate) (s s' : State) (r : Option Review) (t : Stage)
    (ht : t = .admittedFragment ∨ t = .supported) (h : step base c s r (.move t) = some s') :
    ∃ rv, r = some rv ∧ rv.valid c = true ∧ rv.role = .maintainer ∧
      ∃ L, entryLevel t = some L ∧ eligible base c L = true := by
  simp only [step] at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨_, hrev⟩, hlev⟩ := hg
    cases r with
    | none => simp [reviewOk, base] at hrev
    | some rv =>
      simp only [reviewOk, Bool.and_eq_true] at hrev
      refine ⟨rv, rfl, hrev.1, ?_, ?_⟩
      · rcases ht with rfl | rfl <;> simpa [roleFor] using hrev.2
      · rcases ht with rfl | rfl
        · exact ⟨.admission, rfl, hlev⟩
        · exact ⟨.support, rfl, hlev⟩
  · cases h

/-- H3, part 3: setting production readiness needs a valid maintainer review, the stage
`supported` and eligibility at the production level; and the flag is never set outside
`supported`. -/
theorem productionReady_requires_review (c : Candidate) (s s' : State) (r : Option Review)
    (e : Event) (h : step base c s r e = some s') (hp : s'.productionReady = true)
    (hs : s.productionReady = false) :
    s'.stage = .supported ∧ ∃ rv, r = some rv ∧ rv.valid c = true ∧ rv.role = .maintainer ∧
      eligible base c .production = true := by
  cases e with
  | move t =>
    simp only [step] at h
    split at h
    · cases h; simp [hs] at hp
    · cases h
  | markProductionReady =>
    simp only [step] at h
    split at h
    · rename_i hg
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      obtain ⟨⟨hst, hrev⟩, hel⟩ := hg
      refine ⟨hst, ?_⟩
      cases r with
      | none => simp [reviewOk, base] at hrev
      | some rv =>
        simp only [reviewOk, Bool.and_eq_true, beq_iff_eq] at hrev
        exact ⟨rv, rfl, hrev.1, hrev.2, hel⟩
    · cases h
  | clearProductionReady =>
    simp only [step] at h
    split at h
    · cases h; simp at hp
    · cases h

/-- H3 over traces: every event of a run under the proposal carried a valid review. -/
theorem run_all_reviewed (c : Candidate) :
    ∀ (s s' : State) (tr : List (Option Review × Event)), run base c s tr = some s' →
      ∀ x ∈ tr, ∃ rv, x.1 = some rv ∧ rv.valid c = true := by
  intro s s' tr
  induction tr generalizing s with
  | nil => intro _ x hx; cases hx
  | cons hd tl ih =>
    intro h x hx
    obtain ⟨r, e⟩ := hd
    simp only [run] at h
    split at h
    · rename_i s1 hs1
      rcases List.mem_cons.1 hx with rfl | hx
      · cases r with
        | none => rw [step_requires_review] at hs1; cases hs1
        | some rv =>
          refine ⟨rv, rfl, ?_⟩
          cases e <;> simp only [step] at hs1 <;> split at hs1 <;>
            first
            | (rename_i hg; simp only [reviewOk, Bool.and_eq_true] at hg; simp [hg])
            | cases hs1
      · exact ih s1 h x hx
    · cases h

/-! ## The examples of the pre-registration (H1) -/

def cur0 : Identity := ⟨1, 1, 1, 1, 1⟩

def ev (k : Condition) (kind : Kind) (holds : Bool := true) (i : Identity := cur0) : Evidence :=
  ⟨k, kind, holds, i⟩

/-- Evidence for the admission level of an integer-only fragment. No float evidence. -/
def intEvidence : List Evidence :=
  [ev .sharedContract .proof, ev .refusal .proof, ev .loweringProof .proof,
   ev .nonVacuity .witness, ev .toolchainValidation .toolCheck, ev .oracleAgreement .oracleRun,
   ev .negativeControls .controlRun, ev .consumerBenefit .maintainerAttestation,
   ev .maintenance .maintainerAttestation]

/-- Positive control: an integer-only backend, refusing everything else. -/
def pos : Candidate := ⟨[.u32], [.u32], cur0, intEvidence, []⟩

/-- 1. A passing sample without proof: the lowering's only evidence is a sample run. -/
def neg1 : Candidate :=
  ⟨[.u32], [.u32], cur0,
   intEvidence.map (fun e => if e.cond == .loweringProof then { e with kind := .sampleRun } else e), []⟩

/-- 2. An unsupported floating-point feature requested from an integer-only backend. -/
def neg2 : Candidate := ⟨[.u32, .f32], [.u32], cur0, intEvidence, []⟩

/-- 3. Stale toolchain evidence: the toolchain moved on since the evidence was produced. -/
def neg3 : Candidate := ⟨[.u32], [.u32], cur0.bump .toolchain, intEvidence, []⟩

/-- 4. A backend that always refuses: its soundness proof holds vacuously; the search for an
accepted program of the fragment found none. -/
def neg4 : Candidate :=
  ⟨[.u32], [.u32], cur0,
   intEvidence.map (fun e => if e.cond == .nonVacuity then { e with holds := false } else e), []⟩

/-- 5. An independent adapter that cannot preserve a refinement: the zero-value control reaches
the division. -/
def neg5 : Candidate :=
  ⟨[.u32, .refinedInput], [.u32, .refinedInput], cur0,
   intEvidence ++ [ev .refinementBoundary .controlRun false], []⟩

theorem pos_eligible : eligible base pos .admission = true := by decide
theorem pos_evaluate : evaluate base pos .admission = .eligibleForReview := by decide

/-- H1, no parity: the integer-only fragment needs no float evidence. -/
theorem pos_float_notApplicable :
    status base pos .admission .floatSemantics = .notApplicable ∧
    status base pos .admission .contractionPolicy = .notApplicable ∧
    pos.evidence.all (fun e => e.cond != .floatSemantics && e.cond != .contractionPolicy) := by
  decide

theorem neg1_gaps : gaps base neg1 .admission = [(.loweringProof, .unknown)] := by decide
theorem neg2_gaps : gaps base neg2 .admission =
    [(.capability, .unmet), (.floatSemantics, .unknown), (.contractionPolicy, .unknown)] := by
  decide
theorem neg3_gaps : gaps base neg3 .admission =
    [(.toolchainValidation, .unknown), (.oracleAgreement, .unknown),
     (.negativeControls, .unknown), (.maintenance, .unknown)] := by decide
theorem neg4_gaps : gaps base neg4 .admission = [(.nonVacuity, .unmet)] := by decide
theorem neg5_gaps : gaps base neg5 .admission = [(.refinementBoundary, .unmet)] := by decide

/-- 5u. The same adapter, which does not declare the refined input: the failed control is
still seen. -/
def neg5u : Candidate :=
  ⟨[.u32], [.u32], cur0, intEvidence ++ [ev .refinementBoundary .controlRun false], []⟩

theorem neg5u_gaps : gaps base neg5u .admission = [(.refinementBoundary, .unmet)] := by decide

theorem negatives_rejected :
    [neg1, neg2, neg3, neg4, neg5, neg5u].all (fun c => !eligible base c .admission) = true := by
  decide

/-! ## Failed evidence stays an open problem until resolved -/

/-- The identity before the adapter's version changed. -/
def oldAdapter : Identity := { cur0 with adapter := 0 }

/-- The failed zero-value control of the old adapter version. -/
def oldFailure : Evidence := ev .refinementBoundary .controlRun false oldAdapter

/-- 6. A stale failed control on an undeclared property after an adapter version change. -/
def neg6 : Candidate := ⟨[.u32], [.u32], cur0, intEvidence ++ [oldFailure], []⟩

/-- 7. A failed sample run (a kind no condition accepts for the lowering proof). -/
def failedSample : Evidence := ev .loweringProof .sampleRun false

def neg7 : Candidate := ⟨[.u32], [.u32], cur0, intEvidence ++ [failedSample], []⟩

/-- Both pass every condition of the profile, and are still rejected: an open problem is a
category of its own, neither unmet nor unknown. -/
theorem neg6_neg7_rejected :
    gaps base neg6 .admission = [] ∧ openProblems neg6 = [oldFailure] ∧
    eligible base neg6 .admission = false ∧
    gaps base neg7 .admission = [] ∧ openProblems neg7 = [failedSample] ∧
    eligible base neg7 .admission = false := by
  decide

/-- The rerun of the control on the current adapter, which holds. -/
def rerun : Evidence := ev .refinementBoundary .controlRun true

def resolution (role : Role) (fix : Evidence) (failed : Evidence := oldFailure) : Resolution :=
  ⟨failed, role, "zero-value bypass fixed by the boundary check; control rerun", fix⟩

/-- Positive control: an independent review with resolving evidence clears the open problem. -/
def posResolved : Candidate :=
  ⟨[.u32], [.u32], cur0, intEvidence ++ [oldFailure, rerun],
   [resolution .independentReviewer rerun]⟩

theorem resolution_clears :
    openProblems posResolved = [] ∧ eligible base posResolved .admission = true := by decide

/-- What a resolution needs: not the author; resolving evidence that the candidate has; of an
accepted kind (a passing sample does not resolve a failed sample); fresh. -/
theorem resolution_requirements :
    eligible base { posResolved with resolutions := [resolution .author rerun] } .admission
      = false ∧
    eligible base { posResolved with resolutions := [] } .admission = false ∧
    eligible base { neg6 with resolutions := [resolution .maintainer rerun] } .admission = false ∧
    eligible base
      { neg7 with evidence := neg7.evidence ++ [ev .loweringProof .sampleRun true],
                  resolutions := [resolution .maintainer (ev .loweringProof .sampleRun true)
                    failedSample] } .admission = false ∧
    eligible base
      { posResolved with evidence := intEvidence ++ [oldFailure, { rerun with ident := oldAdapter }],
                         resolutions := [resolution .maintainer { rerun with ident := oldAdapter }] }
      .admission = false := by
  decide

/-- Every mutated rule still rejects 6 and 7: the rule does not depend on the switches. -/
theorem mutations_keep_open_problems :
    [base, m1, m2, m3, m4].all (fun R => !eligible R neg6 .admission && !eligible R neg7 .admission)
      = true := by
  decide

/-! ## Mutated rules -/

/-- M1 lets the passing sample without proof through. -/
theorem m1_lets_neg1 : eligible m1 neg1 .admission = true := by decide

/-- M4 lets the stale toolchain evidence through. -/
theorem m4_lets_neg3 : eligible m4 neg3 .admission = true := by decide

/-- M2 forces parity: the integer-only positive control is rejected for missing float evidence. -/
theorem m2_forces_parity : gaps m2 pos .admission =
    [(.floatSemantics, .unknown), (.contractionPolicy, .unknown), (.refinementBoundary, .unknown),
     (.declaredFailure, .unknown), (.coverageRecord, .unknown), (.compatibility, .unknown),
     (.targetExecution, .unknown)] := by decide

/-- M2 lets none of the five negative examples through (a finding: it is caught by the positive
control, not by a negative one). -/
theorem m2_rejects_negatives :
    [neg1, neg2, neg3, neg4, neg5, neg5u].all (fun c => !eligible m2 c .admission) = true := by decide

/-- A review that would pass every check, for the transition examples. -/
def approval (c : Candidate) (role : Role) : Review :=
  ⟨role, .approve, "consumer need recorded; evidence snapshot reviewed", c.current, c.evidence⟩

def probing : State := ⟨.researchProbe, false⟩

/-- M3 adopts the eligible positive control with no review at all (automatic adoption). -/
theorem m3_admits_without_review :
    step m3 pos probing none (.move .admittedFragment) = some ⟨.admittedFragment, false⟩ := by
  decide

/-- Under the proposal, the same transition needs the review, and then happens. -/
theorem base_needs_review :
    step base pos probing none (.move .admittedFragment) = none ∧
    step base pos probing (some (approval pos .maintainer)) (.move .admittedFragment) =
      some ⟨.admittedFragment, false⟩ ∧
    step base pos probing (some (approval pos .author)) (.move .admittedFragment) = none ∧
    step base pos probing (some (approval pos .independentReviewer)) (.move .admittedFragment) =
      none ∧
    step base pos probing (some { approval pos .maintainer with rationale := "" })
      (.move .admittedFragment) = none ∧
    step base pos probing (some { approval pos .maintainer with snapshot := cur0.bump .adapter })
      (.move .admittedFragment) = none := by
  decide

/-- M3 still admits none of the five negative examples, even with no review (a finding: it is
caught by the H3 control above, not by a negative example). -/
theorem m3_rejects_negatives :
    [neg1, neg2, neg3, neg4, neg5, neg5u].all
      (fun c => step m3 c probing none (.move .admittedFragment) == none) = true := by decide

/-- Even with a maintainer's approval, no negative example is admitted under the proposal. -/
theorem negatives_not_admitted :
    [neg1, neg2, neg3, neg4, neg5, neg5u].all
      (fun c => step base c probing (some (approval c .maintainer)) (.move .admittedFragment)
        == none) = true := by decide

/-! ## Revalidation: scoped invalidation on an example -/

/-- `pos` with the evidence of the support and production levels. -/
def posSupported : Candidate :=
  { pos with evidence := pos.evidence ++
      [ev .coverageRecord .record, ev .compatibility .maintainerAttestation,
       ev .targetExecution .targetExecution] }

theorem posSupported_eligible :
    eligible base posSupported .support = true ∧ eligible base posSupported .production = true := by
  decide

/-- A toolchain change invalidates the toolchain-dependent conditions only: the lowering proof
stays met, the supported fragment needs revalidation, production readiness too. -/
theorem toolchain_change_scoped :
    status base (posSupported.after .toolchainChange) .support .loweringProof = .met ∧
    status base (posSupported.after .toolchainChange) .support .toolchainValidation = .unknown ∧
    needsRevalidation base posSupported ⟨.supported, true⟩ = false ∧
    needsRevalidation base (posSupported.after .toolchainChange) ⟨.supported, true⟩ = true := by
  decide

/-- A consumer change touches only the judged conditions. -/
theorem consumer_change_scoped :
    gaps base (posSupported.after .consumerChange) .support =
      [(.consumerBenefit, .unknown), (.maintenance, .unknown), (.compatibility, .unknown)] := by
  decide

/-- Retirement and deprecation need a review too, but no eligibility. -/
theorem deprecate_needs_review_only :
    step base (posSupported.after .runtimeChange) ⟨.supported, true⟩
      (some (approval (posSupported.after .runtimeChange) .maintainer)) (.move .deprecated) =
      some ⟨.deprecated, false⟩ ∧
    step base posSupported ⟨.supported, true⟩ none (.move .deprecated) = none := by
  decide

/-! ## The existing backends and the deferred candidate (transcribed from APPLICATION.md)

Identities are abstract: `cur0` stands for the pinned revision 72b0559 and its CI environment;
`lavapipeOld` for the by-hand GPU records made on an earlier runner image (Mesa 25.2.8), which
the current CI image (Mesa 26.2.4) does not match. -/

def lavapipeOld : Identity := { cur0 with runtime := 0 }

/-- Consumer benefit and maintenance of Rust and WGSL rest on the project's scope (`README.md`)
and the decision on #604, not on a per-fragment maintainer attestation. -/
def projectJudged (es : List Evidence) : List Evidence :=
  es.map (fun e => if e.cond == .consumerBenefit || e.cond == .maintenance
    then { e with kind := .projectStatement } else e)

/-- Rust, the `u32` fragment (`Ir.Program`, `Ir.ArrayProgram`), at the pinned revision. -/
def rustU32 : Candidate :=
  ⟨[.u32], [.u32, .f32], cur0,
   projectJudged intEvidence ++ [ev .targetExecution .targetExecution], []⟩

/-- WGSL, the same fragment. The only executed comparison with an independent oracle (the
native `u64` SplitMix64 on lavapipe) is a by-hand record on an older runtime; the CI run
compares with the Rust output and the Lean vectors, which #377 does not count as independent. -/
def wgslU32 : Candidate :=
  ⟨[.u32], [.u32, .f32], cur0,
   (projectJudged intEvidence).filter (fun e => e.cond != .oracleAgreement) ++
     [ev .oracleAgreement .oracleRun true lavapipeOld], []⟩

/-- Go, the deferred `u32` candidate of the third-target probe (the readiness record of the
Go follow-up). It declares no capability: the shared capability interface is closed over Rust
and WGSL, so the `u32` claim is not a declared capability. Its build and vet of three emitted
programs is a sample, not a toolchain validation of the fragment; the consumer benefit has only
an agent's reading; nothing about maintenance is recorded. The probe's runs (oracle agreement,
the Go side of the negative controls) name their versions in a README but no check binds them
to an identity and fails on drift (as `scripts/tested-claims.py` does for Rust and WGSL), so
they are modelled as bound to no current identity (`unbound`): the stricter reading of the
readiness record, where shared conformance and evidence binding are partly met. -/
def unbound : Identity := { cur0 with toolchain := 0, runtime := 0 }

def goU32 : Candidate :=
  ⟨[.u32], [], cur0,
   [ev .sharedContract .proof, ev .refusal .proof, ev .loweringProof .proof,
    ev .nonVacuity .witness, ev .negativeControls .controlRun true unbound,
    ev .oracleAgreement .oracleRun true unbound,
    ev .toolchainValidation .sampleRun, ev .consumerBenefit .agentReading], []⟩

theorem rust_gaps :
    gaps base rustU32 .admission = [(.consumerBenefit, .unknown), (.maintenance, .unknown)] ∧
    gaps base rustU32 .support =
      [(.consumerBenefit, .unknown), (.maintenance, .unknown), (.coverageRecord, .unknown),
       (.compatibility, .unknown)] := by
  decide

theorem wgsl_gaps :
    gaps base wgslU32 .admission =
      [(.oracleAgreement, .unknown), (.consumerBenefit, .unknown), (.maintenance, .unknown)] ∧
    gaps base wgslU32 .production =
      [(.oracleAgreement, .unknown), (.consumerBenefit, .unknown), (.maintenance, .unknown),
       (.coverageRecord, .unknown), (.compatibility, .unknown), (.targetExecution, .unknown)] := by
  decide

theorem go_gaps :
    gaps base goU32 .admission =
      [(.capability, .unmet), (.toolchainValidation, .unknown), (.oracleAgreement, .unknown),
       (.negativeControls, .unknown), (.consumerBenefit, .unknown), (.maintenance, .unknown)] := by
  decide

end BackendLifecycle

/-! ## Axioms -/

#print axioms BackendLifecycle.gaps_nil_iff
#print axioms BackendLifecycle.eligible_iff
#print axioms BackendLifecycle.evaluate_eligible
#print axioms BackendLifecycle.unknown_blocks
#print axioms BackendLifecycle.unmet_blocks
#print axioms BackendLifecycle.failed_evidence_blocks
#print axioms BackendLifecycle.failed_blocks_until_resolved
#print axioms BackendLifecycle.stale_not_met
#print axioms BackendLifecycle.status_scoped
#print axioms BackendLifecycle.step_requires_review
#print axioms BackendLifecycle.entry_requires_review
#print axioms BackendLifecycle.productionReady_requires_review
#print axioms BackendLifecycle.run_all_reviewed
#print axioms BackendLifecycle.pos_eligible
#print axioms BackendLifecycle.pos_evaluate
#print axioms BackendLifecycle.pos_float_notApplicable
#print axioms BackendLifecycle.neg1_gaps
#print axioms BackendLifecycle.neg2_gaps
#print axioms BackendLifecycle.neg3_gaps
#print axioms BackendLifecycle.neg4_gaps
#print axioms BackendLifecycle.neg5_gaps
#print axioms BackendLifecycle.neg5u_gaps
#print axioms BackendLifecycle.negatives_rejected
#print axioms BackendLifecycle.neg6_neg7_rejected
#print axioms BackendLifecycle.resolution_clears
#print axioms BackendLifecycle.resolution_requirements
#print axioms BackendLifecycle.mutations_keep_open_problems
#print axioms BackendLifecycle.m1_lets_neg1
#print axioms BackendLifecycle.m4_lets_neg3
#print axioms BackendLifecycle.m2_forces_parity
#print axioms BackendLifecycle.m2_rejects_negatives
#print axioms BackendLifecycle.m3_admits_without_review
#print axioms BackendLifecycle.base_needs_review
#print axioms BackendLifecycle.m3_rejects_negatives
#print axioms BackendLifecycle.negatives_not_admitted
#print axioms BackendLifecycle.posSupported_eligible
#print axioms BackendLifecycle.toolchain_change_scoped
#print axioms BackendLifecycle.consumer_change_scoped
#print axioms BackendLifecycle.deprecate_needs_review_only
#print axioms BackendLifecycle.rust_gaps
#print axioms BackendLifecycle.wgsl_gaps
#print axioms BackendLifecycle.go_gaps
