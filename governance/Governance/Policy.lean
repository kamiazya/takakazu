import Governance.Model

/-!
# The placement policy, version 7, as data

This is the data of `docs/placement-policy.md`: the criteria with their stable identifiers,
and, for every destination, which criteria are mandatory requirements (with the evidence
classes and statuses that meet them) and which do not apply, with the reason. The tables of
the document are checked against `policy` by `governance/check.sh`, so the
two cannot drift apart.

The sanity theorems at the end are proven by `decide`: identifiers are unique, every managed
destination has a mandatory requirement and accepts some status for each, and every
criterion is classified, exactly once, for every destination.
-/

namespace Governance

open Evident.Verification.Assurance (Status)

namespace V7

private def c (name : String) : CriterionId := ⟨name⟩

/-- The criteria of the policy, in the order of the document. -/
def criteria : List Criterion :=
  [ ⟨c "common.mission", "Serves the mission of the destination"⟩
  , ⟨c "common.responsibility", "Has one responsibility and a stated boundary"⟩
  , ⟨c "common.semantic-assurance", "Its claims have the assurance the destination requires"⟩
  , ⟨c "common.generality", "Is independent of one model or generator"⟩
  , ⟨c "common.composition", "Composes with what is already there, without a parallel copy"⟩
  , ⟨c "common.prior-work", "Prior work and upstream equivalents were checked"⟩
  , ⟨c "common.boundaries", "Its scope, assumptions and failure modes are stated"⟩
  , ⟨c "common.reproducible", "Builds and checks from a clean checkout"⟩
  , ⟨c "common.ownership", "Has a maintainer who accepts it"⟩
  , ⟨c "core.dependency-closure", "Depends on Lean core, evident and evidentc only"⟩
  , ⟨c "std.dependency-closure", "Depends on Lean core and evident only"⟩
  , ⟨c "math.dependency-closure", "Depends on Lean core, mathlib and evident only"⟩
  , ⟨c "model.claim-scope", "Every claim names its domain and target"⟩
  , ⟨c "model.conformance", "Generated code is checked against the model"⟩
  , ⟨c "test.negative-controls", "Has negative controls that it must reject"⟩
  , ⟨c "test.limits", "States what it does not detect"⟩
  , ⟨c "external.upstream-fit", "The upstream capability covers the need"⟩
  , ⟨c "external.adapter", "The adapter and its version pin are documented"⟩
  , ⟨c "retain.record", "The question, the result and why it stays are recorded"⟩ ]

/-- A judgement of the policy's criteria, met by an attestation (which counts as
`assumed`), or by anything stronger. -/
private def judged (name : String) : Requirement :=
  { criterion := c name, claim := ⟨name⟩, accepts := [.attestation, .mechanical, .empirical],
    meetsWith := [.assumed] }

/-- A fact computed from the repository at the revision. -/
private def computed (name : String) : Requirement :=
  { criterion := c name, claim := ⟨name⟩, accepts := [.mechanical], meetsWith := [.proven] }

/-- A fact observed on a stated scope, or computed. -/
private def observed (name : String) : Requirement :=
  { criterion := c name, claim := ⟨name⟩, accepts := [.mechanical, .empirical],
    meetsWith := [.tested] }

/-- The semantic assurance a destination requires of a result's claims. -/
private def assurance (meetsWith : List Status) : Requirement :=
  { criterion := c "common.semantic-assurance", claim := ⟨"common.semantic-assurance"⟩,
    accepts := [.mechanical, .empirical, .attestation], meetsWith }

/-- The requirements every maintained destination shares, except the assurance and the
generality, which differ. -/
private def maintained : List Requirement :=
  [judged "common.mission", judged "common.responsibility", judged "common.composition",
    judged "common.prior-work", judged "common.boundaries", observed "common.reproducible",
    judged "common.ownership"]

/-- Not applicable, with the reason. -/
private def na (name reason : String) : NotApplicable := ⟨c name, reason⟩

/-- The destination-specific criteria of the other destinations do not apply. -/
private def others (keep : List String) : List NotApplicable :=
  [ "core.dependency-closure", "std.dependency-closure", "math.dependency-closure"
  , "model.claim-scope", "model.conformance", "test.negative-controls", "test.limits"
  , "external.upstream-fit", "external.adapter", "retain.record" ].filter (· ∉ keep)
    |>.map fun n => na n "specific to another destination"

def evidentcCore : DestinationPolicy where
  destination := .evidentcCore
  admission := .incubation
  requirements :=
    maintained ++ [assurance [.proven], judged "common.generality",
      computed "core.dependency-closure"]
  notApplicable := others ["core.dependency-closure"]

def evidentStdCore : DestinationPolicy where
  destination := .evidentStdCore
  admission := .incubation
  requirements :=
    maintained ++ [assurance [.proven], judged "common.generality",
      computed "std.dependency-closure"]
  notApplicable := others ["std.dependency-closure"]

def sharedMath : DestinationPolicy where
  destination := .sharedMath
  admission := .incubation
  requirements :=
    maintained ++ [assurance [.proven], judged "common.generality",
      computed "math.dependency-closure"]
  notApplicable := others ["math.dependency-closure"]

def modelKernel : DestinationPolicy where
  destination := .modelKernel
  admission := .directOrIncubation
  requirements :=
    maintained ++ [assurance [.tested], computed "model.claim-scope",
      observed "model.conformance"]
  notApplicable :=
    na "common.generality" "a model kernel solves one problem by design"
      :: others ["model.claim-scope", "model.conformance"]

def testInfrastructure : DestinationPolicy where
  destination := .testInfrastructure
  admission := .directOrIncubation
  requirements :=
    maintained ++ [assurance [.tested], judged "common.generality",
      observed "test.negative-controls", judged "test.limits"]
  notApplicable := others ["test.negative-controls", "test.limits"]

def externalIntegration : DestinationPolicy where
  destination := .externalIntegration
  admission := .directOrIncubation
  requirements :=
    maintained ++ [assurance [.tested, .assumed], judged "external.upstream-fit",
      judged "external.adapter"]
  notApplicable :=
    na "common.generality" "the generality is the upstream's, not ours"
      :: others ["external.upstream-fit", "external.adapter"]

def retain : DestinationPolicy where
  destination := .retain
  admission := .direct
  requirements := [computed "retain.record"]
  notApplicable :=
    let why := "nothing enters a maintained location"
    [ "common.mission", "common.responsibility", "common.semantic-assurance"
    , "common.generality", "common.composition", "common.prior-work", "common.boundaries"
    , "common.reproducible", "common.ownership" ].map (na · why)
      ++ others ["retain.record"]

/-- Version 7 of the policy. Version 1 allowed the destination's own package in the closures of
`evidentc-core` and `evident-std-core` (`Closure.allowedFor`). Version 2 added the delegation of
approval to agents before the first release 0.1, which is part of the lifecycle
(`Lifecycle.step`, `Lifecycle.World.beforeFirstRelease`), not of this data. Version 3 rewords
`core.dependency-closure` and `std.dependency-closure` for the package's new name `evident`
(formerly `evident-std`), and lets a result be incubated on a branch with a draft pull request
as well as in an experiment, and names the owner of a result (checked by the collector, not used
by the assessment); it changes no requirement and no applicability. Version 4 changes the
requirement `math.dependency-closure`: shared mathematics may also depend on `evident`, and still
not on `evidentc` (`Closure.allowedFor`). Version 5 lets a result moved into `Evident` or
`Evidentc` be read without its experiment, with the evidence of the library suite (checked by the
collector, not used by the assessment); it changes no requirement and no applicability. Version 6
narrows the delegation before the first release 0.1: it does not cover a pull request that puts
target-specific implementation of a new backend on `main`, which is part of the lifecycle
(`Lifecycle.PullRequest.newTargetCode`), not of this data; it changes no requirement and no
applicability. Version 7 lets incubation be shown by a trial in an external research repository
or on a branch with a draft pull request, with an incubation record and its independent review
(process rules of the document, not of this data); it changes no criterion, requirement,
applicability, kind or assurance. Version 7 also lets a pull request that updates a placed unit
change that unit's own file (`Lifecycle.PullRequest.changesUnits`, a process rule of the
document, not of this data). The digest is filled when the version is published. -/
def policy : Policy where
  version := { version := 7, digest := "unpublished" }
  criteria := criteria
  destinations :=
    [evidentcCore, evidentStdCore, sharedMath, modelKernel, testInfrastructure,
      externalIntegration, retain]

end V7

/-! ## Well-formedness -/

/-- The criterion identifiers that a destination policy classifies, requirements first. -/
def DestinationPolicy.classified (d : DestinationPolicy) : List String :=
  d.requirements.map (·.criterion.name) ++ d.notApplicable.map (·.criterion.name)

/-- Whether a list has no duplicates, as a Boolean. -/
def nodup {α} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

/-- A policy is well formed when criterion identifiers are unique and nonempty, every
destination appears exactly once, every managed destination has a mandatory requirement,
every requirement accepts some evidence class and some status, and every destination
classifies every criterion exactly once (as required or not applicable). -/
def Policy.wellFormed (p : Policy) : Bool :=
  let ids := p.criteria.map (·.id.name)
  nodup ids && ids.all (· ≠ "") &&
    (p.destinations.map (·.destination)) == Destination.all &&
    p.destinations.all fun d =>
      !d.requirements.isEmpty &&
        d.requirements.all (fun r => !r.accepts.isEmpty && !r.meetsWith.isEmpty) &&
        nodup d.classified && d.classified.length == ids.length &&
        ids.all (d.classified.contains ·)

theorem V7.policy_wellFormed : V7.policy.wellFormed = true := by decide

end Governance
