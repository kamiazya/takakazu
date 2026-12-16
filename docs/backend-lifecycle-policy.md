# Backend lifecycle policy

This policy decides when a target backend of takakazu (a printer, lowering and adapter that turn the shared IR into code for one target) is admitted, supported, certified for production, revalidated, narrowed, deprecated or retired, and who decides each step. It applies the same way to every target: a source language (Rust, WGSL, Go), a binary or intermediate format (SPIR-V, WebAssembly), an instruction set (RISC-V) or anything else. Naming a target in this document approves nothing for it.

It does not decide where code goes. Landing code in `Evidentc`, `evident`, a test suite or anywhere else is a placement under [the placement policy](placement-policy.md), with its own assessment, approval and delegation. A merged placement does not admit a fragment, and an admitted fragment does not place code. Research follows the branch-based workflow of [Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604) and [Evaluate branch-based incubation](https://github.com/kamiazya/takakazu/issues/589): probes run on research branches with non-merging draft pull requests.

The records of the existing backends, and the format and inheritance of records, are in [docs/backends/](backends/README.md).

## New targets on `main`

Placing the target-specific implementation of a new backend on `main` (its target AST, printer, lowering, legality check or adapter, or a new member of `Backend.Target`) needs the maintainer's approval. That approval is separate from the backend's first admission: it lets the code land, and admits nothing. A probe on a research branch, work on the shared IR and its contracts, and shared infrastructure that is useful to the existing backends stay within the authority the placement policy already gives. Code is target-specific when only the new target uses it. When a pull request involves a new target, code it presents as shared IR or shared infrastructure counts as shared only when an existing backend uses it in the same pull request; otherwise it is target-specific code of the new backend. The placement policy states the same rule only once its version 6 adds it ([Relation to the placement policy](#relation-to-the-placement-policy)). Until then, agents still do not place target-specific code of a new backend on `main` without the maintainer's approval: that the placement policy's evaluator does not check this rule is never a basis for authority.

## Principles

1. **The unit is a fragment, not a language.** A backend is admitted, supported or retired for a stated fragment: an IR family, the properties it claims, the features it refuses, and the target environments it states. No feature parity with another backend is required.
2. **Separate decisions.** Adopting this policy, admitting a fragment, promoting it to public support, and certifying it production-ready are four separate decisions. None follows from another, and none follows from meeting conditions.
3. **Conditions met trigger a review, not adoption.** Evaluating a fragment against the profile has only two outcomes: *eligible for review*, or a list of gaps. Every change of stage needs a recorded review by the role this policy names.
4. **Applicability follows claims, not the backend.** A condition applies because of a property the fragment claims or the decision level, never because of which backend asks. A feature that is not supported is refused explicitly with a refusal kind; it is never admitted with weaker evidence.
5. **Unknown is not met, stale is not met.** Evidence counts only when its kind is accepted for the condition and its identity matches the current one on what the condition depends on. A guess, an agent's reading or a project-level statement leaves a judged condition `unknown`.
6. **A failure stays open until it is resolved.** A failed piece of evidence never becomes resolved because it became stale, or because it is of a kind the profile does not accept for the condition ([Open problems](#open-problems)).
7. **No weakening.** A criterion is never relaxed, and no backend gets an exception, to make a fragment eligible. A gap is recorded as a gap.
8. **Reuse, do not redefine.** The semantic and transform contracts are those of `Evidentc.Transform` (`Checked`, `CheckedE`, `Refusal.Kind`) and `Evidentc.Backend`; conformance evidence is that of [Conformance checks are coupled to individual generators and targets](https://github.com/kamiazya/takakazu/issues/377) and [Investigate compiler feature coverage and regression evidence across targets](https://github.com/kamiazya/takakazu/issues/627); evidence identity and invalidation are those of [Investigate toolchain- and hardware-scoped assurance, evidence validity and revalidation](https://github.com/kamiazya/takakazu/issues/674) and [Investigate extension compatibility and lifecycle validation with scoped evidence invalidation](https://github.com/kamiazya/takakazu/issues/519); composition of independently developed providers is that of [Investigate typed capability composition](https://github.com/kamiazya/takakazu/issues/517). This policy defines no second semantic contract.

## Terms

| Term | Meaning |
| --- | --- |
| backend | The printer, lowering, legality check and adapter for one target, with its target AST and its stated semantics. |
| fragment | A bounded part of what a backend accepts: one or more IR families (for example `Ir.Program` and `Ir.ArrayProgram`), the properties claimed for them (for example `u32` words), the refused features with their refusal kinds, and the stated target environments. |
| target environment | What the emitted code is checked or run on: the target compiler, validator or linker and its version, the runtime, driver, device or instruction set, and the host. |
| claimed property | A property the fragment promises its output has: a numeric representation (`u32`, `f32`, a new width), a refined input with its boundary obligation, a declared failure, and any other property class a future fragment states. |
| identity | The revisions that evidence was produced under, per component: shared IR and contracts, the backend's adapter (lowering, printer, legality), the target toolchain, the runtime (driver, device, instruction set), and the consumer and maintenance context. |
| record | The admission record of a backend and its fragments ([Records](#records)). |
| assurance level | For a fragment: the status (proven, tested, assumed, unknown) and the evidence kind of each condition of its profile, the assumptions it lists (for example that a target AST semantics agrees with the target), and the assurance that its capability table and claim manifests declare. |

## Lifecycle

Stages of a fragment: `candidate`, `researchProbe`, `deferred`, `admittedFragment`, `supported`, `deprecated`, `retired`, and, only for fragments that existed when this policy was adopted, `transitional` ([Applying this policy to existing backends](#applying-this-policy-to-existing-backends)). No fragment enters `transitional` after the adoption. `productionReady` is a separate flag, set only on `supported`, cleared by any move out of `supported`, and otherwise removed only by the maintainer's decision.

| From | To | Who decides ([Authority](#authority)) | Evidence | Rationale recorded | Typical trigger |
| --- | --- | --- | --- | --- | --- |
| (none), retired | candidate | anyone may propose; from `retired`, the maintainer | a stated question or consumer need; for a retired fragment, what changed | why the target is worth asking about | a consumer question, a new need |
| candidate | researchProbe | an independent reviewer or the maintainer | a pre-registration: hypotheses, acceptance, negative controls | why the probe is worth running | a stated question |
| candidate, researchProbe | deferred | an independent reviewer or the maintainer | the probe's results and gap list | the blockers and the next review trigger | a probe that ended with gaps |
| deferred | researchProbe | an independent reviewer or the maintainer | the trigger that fired | which blocker changed | a shared change named in the trigger |
| candidate, researchProbe, deferred | admittedFragment | the maintainer; for a further fragment of an admitted backend, the maintainer or the [delegation](#delegated-fragment-additions) | the profile at the **admission** level eligible at the current identity, with no open problem | the fragment, its refused features, the consumer, the cost | eligibility reached |
| admittedFragment | supported | the maintainer | the profile at the **support** level eligible | the public commitment, the compatibility statement, the owner | a consumer relies on it |
| supported | `productionReady` set | the maintainer | the profile at the **production** level eligible: execution on each stated environment | the environments covered, incident response | a consumer deploys it |
| supported | admittedFragment | the maintainer | the revalidation gaps | narrowing or suspension of public support | revalidation failed in part |
| admittedFragment | deferred | the maintainer | the revalidation gaps | suspension while a blocker is fixed | a shared change broke a condition |
| admittedFragment, supported | deprecated | the maintainer | the revalidation result or the cost record | the migration path and date | unmet conditions, cost, a replacement |
| deprecated | supported | the maintainer | the profile at the support level eligible again | why it is reinstated | the gap is fixed |
| supported with `productionReady` | `productionReady` removed (stage unchanged) | the maintainer | the revalidation gaps at the production level, or the cost record | the environments no longer covered, and what consumers should do | revalidation flagged it, an environment dropped, an incident |
| transitional | admittedFragment | the maintainer | the profile at the admission level eligible at the current identity, with no open problem | as for any admission | migration step 4 |
| transitional | supported | the maintainer | the profile at the support level eligible (the admission level is part of it) | as for any promotion | migration step 4 |
| transitional | deferred, deprecated, retired | the maintainer | the fragment's record with its gaps, and the consumer impact | why support ends or is suspended, and the migration path | migration step 4, or an end-of-support decision |
| candidate, researchProbe, deferred, admittedFragment, deprecated | retired | the maintainer | the last profile and the consumer impact | why, and what stays reproducible | rejection, no consumer, an unfixable gap, security |

Narrowing a fragment (to a smaller fragment of the same stage) is the same decision as the move out of its stage: the removed requests are then refused explicitly, never routed to another target or to a weaker relation.

A transitional fragment that stays transitional needs no transition: it keeps its existing support until the maintainer decides one of the rows above. A failed revalidation never removes `productionReady`, never demotes a stage and never ends support on its own: it marks the fragment as *needing revalidation*, which is listed in its record and is the trigger for the maintainer's decision ([Revalidation](#revalidation-suspension-and-retirement)).

## Admission profile

Each row is one condition. Its status is `met`, `unmet`, `not applicable` or `unknown`. A condition applies at the first level named and at every higher level. Fresh failed evidence makes a condition `unmet` even where the claims make it not applicable: a failed control is never ignored.

| Condition | Applies | Accepted evidence | Reuses | Stale when this changes |
| --- | --- | --- | --- | --- |
| capability: every claimed property is a declared capability of the target | always | the capability declaration, computed | `Evidentc.Backend` capability tables ([Target support is implicit in individual lowerings](https://github.com/kamiazya/takakazu/issues/374)); for a library-backed or composed capability, the provider and requirement model of #517 | — |
| shared contract: the lowering is an instance of `Checked` or `CheckedE` | always | proof | `Evidentc.Transform` ([Compiler layers lack shared contracts](https://github.com/kamiazya/takakazu/issues/373)) | shared IR |
| refusal: every unsupported request is refused with a `Refusal.Kind` | always | proof, or a control run | `Evidentc.Transform.Refusal`, `Evidentc.Backend.ToChecked` | shared IR, adapter |
| lowering proof, scoped to the fragment, axioms reported | always | proof, never a sample run | theorems in the style of `Ir.Program.toRust_eval` | shared IR, adapter |
| non-vacuity: some program of the fragment is accepted | always | a witness (`AcceptsSome`) | `Evidentc.Transform.NonVacuous` | shared IR, adapter |
| toolchain validation of the printed text, beyond samples | always | a tool check over random or all accepted programs | `tests/ir-fuzz`, `scripts/check-generated.sh` | shared IR, adapter, toolchain |
| executed agreement with an independent oracle | always | an oracle run | `tests/conformance-harness` (#377) | shared IR, adapter, toolchain, runtime |
| negative controls: a wrong lowering, invalid source, an unsupported request, stale evidence | always | a control run | #374, #377, the mutants of #627 | shared IR, adapter, toolchain |
| consumer benefit over the alternatives | always | the maintainer's attestation | the judged criteria of the placement policy | consumer |
| dependencies, licensing, security and maintenance | always | the maintainer's attestation | `AGENTS.md`, `OUTPUT-EXCEPTION.md`, `SECURITY.md`, `tests/library/boundary.py` | consumer, toolchain |
| floating-point semantics | only if a floating-point property is claimed | proof | `Binary32Ops`, #674 | shared IR, adapter |
| contraction and rounding policy | only if a floating-point property is claimed | proof, or execution on the target (inspected assembly is not execution) | #674 | shared IR, adapter, toolchain, runtime |
| refinement boundary (for example a nonzero divisor) | only if refined inputs are claimed | proof, or a control run that a zero-value bypass is rejected | [Realizing mathematical types as machine types](https://github.com/kamiazya/takakazu/issues/302) | shared IR, adapter |
| declared failure | only if declared failures are claimed | proof | [Mathematical failures as first-class specifications](https://github.com/kamiazya/takakazu/issues/360) | shared IR, adapter |
| feature coverage and regression record | support and up | a record | #627 | shared IR, adapter, toolchain |
| compatibility and migration statement | support and up | the maintainer's attestation | #519 | consumer |
| execution on each stated target environment | production | execution on the target | #674 | shared IR, adapter, toolchain, runtime |

A property class that no row names (a new integer width, a memory model, a concurrency property) gets its own conditions in a change to this policy before a fragment that claims it can be admitted; until then the fragment refuses it. A conditional row never applies to a fragment that does not claim its property, so a fragment is never asked for evidence about features it refuses.

The record also states the fragment's representation and failure obligations (what a trap or an out-of-range value is in the target), its refused features with their refusal kinds, its pinned inputs, and the identity of every piece of evidence.

**Composition.** When a capability of a fragment is provided by something else (a library-backed operation, a pass from another provider, a rewrite before the lowering), the capability and shared-contract rows are discharged through the typed composition of #517, including its rejection of stale evidence, missing authority and incompatible requirements.

## Open problems

Every failed piece of evidence about a fragment or its backend is an **open problem**: a failed proof attempt that refutes a claim, a failed control, a mismatching oracle or execution run, a failed sample run, a security report. It does not matter whether the evidence is fresh or stale, whether its kind is accepted for any condition, or whether the condition it bears on applies to the fragment's claims.

- An open problem keeps the fragment ineligible at every level, whatever the status of the conditions.
- It is resolved only by a resolution record: an independent review (not by the author of the change or of the fix) with a rationale, and fresh evidence of an accepted kind, for the condition it bears on, that shows the problem fixed. A passing sample does not resolve a failed sample; a later run in another environment does not resolve a failure in the first one.
- Staleness, a changed version, a change of the fragment's claims, or the evidence being of a kind the profile does not accept never resolves it. Nor does deleting the record of the failure: failed evidence is kept as history.
- A gap between a target AST's semantics and the target (an assumption whose stated scope does not cover the fragment) is closed only by a specification, a formal model or verification evidence that covers it, recorded with an independent review. Widening the wording of an assumption closes nothing: it changes a trust boundary, which is the maintainer's decision.
- A run whose check did not execute (for example a job that failed while installing its tools) is not evidence about the property, failed or passing; the record says that it did not run.

## Revalidation, suspension and retirement

| Trigger | Component | Conditions invalidated (they become `unknown` until re-run) |
| --- | --- | --- |
| a change of the shared IR or of a shared contract | shared IR | every condition but capability and the judged ones |
| a change of the backend's lowering, printer, legality check or adapter | adapter | refusal, lowering proof, non-vacuity, the property-specific conditions, toolchain validation, oracle, negative controls, coverage, execution |
| a change of the target compiler, validator or linker | toolchain | toolchain validation, negative controls, coverage, oracle, contraction, execution, maintenance |
| a change of the runtime, driver, device or instruction set | runtime | oracle, contraction, execution |
| a change of consumer, maintainer or dependency; a security incident | consumer | consumer benefit, maintenance, compatibility |
| a regression: a failing control, oracle or execution run | — | the condition becomes `unmet`, and the failure is an open problem |

Invalidation is scoped: a change of a component that a condition does not depend on leaves its status unchanged. An admitted or supported fragment whose profile is no longer eligible **needs revalidation**; it is not demoted automatically, and a `productionReady` flag is not removed automatically. The maintainer then keeps it (after the evidence is re-run), narrows it, suspends it (`deferred`), deprecates it or retires it, each with a recorded review. A security incident in a dependency or in the emitted code may justify immediate suspension.

**Stage and validity are separate.** The stage (`supported`, `productionReady`) is a lifecycle decision, and it changes only by the maintainer's decision. Whether a guarantee holds now, in the current environment, is a separate question. While the evidence a guarantee requires is stale, or while verification of the property has failed (an open problem), that guarantee is not treated as valid, even while the maintainer's decision is pending: it is not cited as met, not used to meet a requirement, and not presented to a consumer as holding; where the stage is shown, the open problem or the stale evidence is shown with it. A request for a guarantee that cannot be met is refused explicitly, in the way the code already refuses a request for more assurance than is available (the diagnostic `assuranceTooLow` of `legalize`, `Evidentc/Backend/Capability.lean`; the refusal kind `evidence` of `Refusal.Kind`, `Evidentc/Transform/Refusal.lean`); it never falls back silently to a weaker guarantee. How validity and expiry are decided concretely (evidence binding, environment identity, invalidation) is research under #674; this policy adds no evaluator and no CI check for it.

## Compatibility and migration expectations

- Before the first release 0.1 there is no compatibility promise for any fragment. The statement required at the support level says what a consumer may rely on afterwards: pinned regeneration, the identity of the emitted text per revision, and an explicit refusal instead of a silent change.
- Deprecation states the replacement or the last revision that supports the fragment, and keeps the evidence reproducible at that revision.
- Narrowing refuses the removed requests explicitly.

## Authority

| Decision | Who decides |
| --- | --- |
| adopting or changing this policy, including the delegation scope of a backend | the maintainer |
| first admission of a new backend (its first `admittedFragment`) | the maintainer |
| a further fragment of an admitted backend | the maintainer, or an agent within the [delegation](#delegated-fragment-additions) |
| promotion to `supported` | the maintainer |
| setting `productionReady` | the maintainer |
| placing the target-specific implementation of a new backend on `main` | the maintainer (separate from its first admission) |
| strengthening the evidence of an existing guarantee: more proofs, stronger checks, re-recorded evidence, and updating a record from evidence (an `unknown` becomes `met` only with fresh evidence of a kind the condition accepts and an independent review) | an agent, with an independent review as condition 8 of [Delegated fragment additions](#delegated-fragment-additions) defines it; a change to the required checks of CI, the workflows or the evaluator needs the maintainer, even when it strengthens them; a check script that produces cited evidence may only gain new evidence, as condition 3 of [Development of existing backends](#development-of-existing-backends) allows, and any other change to it needs the maintainer |
| changing assurance commitments: declaring a new guarantee, or an assured capability (other than the declarations that accompany a delegated admission, [What a delegated admission may declare](#what-a-delegated-admission-may-declare)); changing a required level or a trust boundary (adding, removing or widening an assumption); any weakening of an existing guarantee | the maintainer |
| development of an existing backend under [Development of existing backends](#development-of-existing-backends) | an agent, within its conditions |
| removing `productionReady` from a supported fragment | the maintainer |
| end of support: narrowing, suspension, deprecation or retirement of an admitted or supported fragment, and retiring a candidate | the maintainer |
| a backend-level attestation (consumer benefit, maintenance responsibility, compatibility) | the maintainer; an agent never attests on the maintainer's behalf, and its reading leaves the condition `unknown` |
| adding a candidate, pre-registering and running a probe on a research branch, publishing an evaluation or a gap list, recording a candidate or probe as `deferred` or re-opening a deferred one for a probe | an agent, with an independent review where the lifecycle table asks for one |
| resolving an open problem | an independent reviewer, with fresh resolving evidence; the stage change that may follow is decided as above |

The delegation of approvals in [Before 0.1](placement-policy.md#before-01) of the placement policy covers placements only. It does not extend to any decision of this table. Conversely, the delegations of this policy are independent of it: they do not end with the first release 0.1 (the tag `v0.1.0`). Whether a decision is delegated depends on the stated scope, the assurance level, the dependencies, the licence, the public contract, the maintenance burden and the evidence, never on a version number. The maintainer may change or withdraw a delegation at any time.

## Delegated fragment additions

An agent may admit a further fragment to a backend that is already admitted, and merge the pull request that records it, only when all of these hold:

1. **Admitted backend.** The backend has a backend record whose first admission the maintainer approved, and every fragment of it that the new one builds on is `admittedFragment` or `supported`, with no open problem and not needing revalidation.
2. **Stated scope.** The backend record states a delegation scope, written by the maintainer: the IR families and property classes for which further fragments may be added without the maintainer. The new fragment is inside it.
3. **Inherited judgments.** Consumer benefit and dependencies, licensing, security and maintenance are inherited from the maintainer's current attestations in the backend record, and those attestations name the delegation scope; the fragment adds no judged item of its own.
4. **No new boundary.** The pull request adds no dependency (Lake, Cargo or other package), no toolchain, tool or tool version, no target environment beyond those the backend record states, no runtime library file, and changes no licence. The required checks of CI are not changed.
5. **Assurance unchanged.** No existing claim, capability entry, assumption or condition status of the backend or of its existing fragments changes; the only capability entries it may change are entries that are `Capability.unsupported`, which it enables for its own operations as [What a delegated admission may declare](#what-a-delegated-admission-may-declare) allows. Every condition that applies to the new fragment already has, in the backend record, a baseline from an admitted fragment (so a first fragment claiming a new property class, such as the first floating-point, refined-input or declared-failure fragment, is never delegated), and the new fragment's evidence for it has at least that baseline's kind and status. The fragment adds no assumption that the backend record does not list.
6. **Complete record.** The fragment's record lists every applicable condition at the admission level, each `met` with evidence of an accepted kind that is fresh at the head commit of the pull request (for evidence from CI, a run for that head); none is `unmet` or `unknown` (`unknown` is not met). It lists the refused features with their refusal kinds, the axiom report of every cited theorem (no `sorryAx`; `Lean.ofReduceBool` only where named), the non-vacuity witness and the negative controls with their counts, and no open problem of the backend or of the fragment is unresolved.
7. **CI green.** The required checks of CI pass at the head of the pull request.
8. **Independent review.** A reviewer that did not write the change (a separate agent run without the author's working context counts) reviewed the head revision, checked the fragment record against its sources (each cited theorem, record and run) and conditions 1 to 6, and found no blocking problem. The review is recorded on the pull request as a comment that names the head commit and its findings.
9. **Narrow change.** The pull request changes neither this policy, nor the files that condition 5 of [Before 0.1](placement-policy.md#before-01) of the placement policy lists (the placement policy, `governance/`, the workflows, the scripts that define the required checks and their evidence, the placement rule of `AGENTS.md`), nor the backend record or another fragment's record. It adds the new fragment's record, and the code and evidence of that fragment; any placement of code in it also follows the placement policy, and a unit it adds under `governance/units/` is the one that policy allows.
10. **Stated in the pull request.** The pull request says that it is made under this section, quotes the fragment's profile table unchanged, and links the review comment.

A fragment added under condition 5 does not change assurance commitments: it changes no existing claim, assumption, capability declaration or condition status, and its own evidence meets the baselines the backend record already has. Apart from the declarations that accompany its own admission ([What a delegated admission may declare](#what-a-delegated-admission-may-declare)), declaring a new guarantee, changing a required level or a trust boundary, or weakening anything is a change of assurance commitments and needs the maintainer; strengthening the evidence of an existing guarantee is not ([Authority](#authority)).

This delegation does not depend on the placement policy's [Before 0.1](placement-policy.md#before-01) and does not end at the first release 0.1; it lasts until the maintainer changes, narrows or withdraws a backend's delegation scope. The maintainer may revert such an admission at any time, by reverting its pull request; the fragment's record is kept as history and the fragment returns to `candidate`. The maintainer may narrow or withdraw a backend's delegation scope at any time by a change to its backend record. These are never delegated: the first admission of a backend; promotion to `supported`; `productionReady`; any change of assurance commitments; end of support; a new dependency, toolchain or target environment; a fragment outside the stated scope; resolving an open problem without an independent reviewer; and any change to this policy.

### What a delegated admission may declare

A fragment admitted under this section may, within its admitted scope and in the pull request that admits it, enable its own capability entries (an operation that was listed as `Capability.unsupported` in `rustBackend` or `wgslBackend` gets the level, relation, assurance and evidence its record supports, no stronger than the backend record's baselines) and its public routes (a direct lowering of `Evidentc/Ir/` widened to accept it, an import by the root module or an entry module, a claim in the reference consumer's manifest, a line in `README.md`). They count as the code of the fragment for condition 9. These are declarations that accompany the admission of a new fragment. They are distinct from changing an existing capability entry or guarantee, which stays the maintainer's decision. Admission needs the maintainer or an agent within an explicit delegation scope of this section; [Development of existing backends](#development-of-existing-backends) alone never admits a fragment or exposes it.

### Traceability of delegated decisions

Every decision taken under a delegation of this policy is traceable from the repository:

- an admission under [Delegated fragment additions](#delegated-fragment-additions) is recorded in the fragment's record, whose Review field names this section, the delegation scope it relied on (the backend record at a stated revision), the reviewer, the head commit reviewed, the pull request and the CI run;
- a change under [Development of existing backends](#development-of-existing-backends) is recorded in its pull request, which names that section, the conditions it meets, and the review comment with the head commit; a fragment record it updates from evidence names the same;
- a delegation scope changes only by the maintainer's change to the backend record, so its history is the history of that file. A delegation is never extended by a pull request that uses it.

## Records

A record is evidence bound to a revision, in the form of [docs/backends/README.md](backends/README.md): one directory per backend, whose `README.md` is the backend record and holds what all its fragments share, and one file per fragment, which states only what differs from it and holds the fragment's stage. Adding a fragment adds a file and changes no other record. A record is replaced at a new revision, not edited to track progress; progress and open questions belong in issues. Records are prose; this policy defines no machine-readable form of them and no evaluator. Either is considered separately, once a need is shown.

## Applying this policy to existing backends

Adopting this policy changes no check, claim, manifest, capability table, workflow or support commitment, and it stops no existing support. The backends that exist when it is adopted are migrated as follows.

1. **Transitional status.** Each existing backend, with the fragments its lowerings accept at the adoption revision, is recorded as *transitional*. Only those fragments are ever transitional; the status is never extended to a fragment added later. A transitional fragment is what its lowering accepted at that revision: anything the lowering accepts beyond it is a new fragment, a `candidate` ([Development of existing backends](#development-of-existing-backends), condition 5). A transitional fragment keeps every guarantee, check and commitment it had; it is neither reported as `admittedFragment` or `supported` under this policy nor demoted, suspended or retired by it.
2. **Initial records.** Each existing backend gets a backend record and fragment records at a pinned revision, filled from evidence that exists at that revision. A condition without such evidence stays `unknown`; nothing is inferred to be `met`. Known failures and evidence recorded in an older environment are kept as history and listed, not dropped.
3. **Maintainer's judgments.** The maintainer records, or declines, the backend-level attestations (consumer benefit; dependencies, licensing, security and maintenance) in a pull request that changes only the backend record. An agent may write its reading next to them, marked as a reading.
4. **Decisions per fragment.** For each transitional fragment the maintainer decides, when its record is eligible at the matching level: admit it, promote it, or keep it transitional. A fragment that is not eligible stays transitional with its gaps listed; the gaps are worked on in the issues that own them.
5. **Development continues.** Ordinary development of the existing backends is delegated to agents under [Development of existing backends](#development-of-existing-backends), during the migration and after it. The migration never stops it.
6. **End of support stays a decision.** A transitional fragment loses support only by the maintainer's decision under [Authority](#authority), never because of this policy, a gap in its record or a stale piece of evidence.
7. **Completion.** The migration of a backend ends when the maintainer has decided each of its transitional fragments. The policy sets no deadline.

### Development of existing backends

Placing code and admitting a fragment are separate. An agent may make and merge these changes to an existing backend (Rust or WGSL), whether its fragments are transitional, admitted or supported: improvements and fixes, bounded additions of a fragment's code, added proofs and tests, stronger checks, re-recorded evidence and refactoring. Every one of these must hold:

1. **Guarantees kept.** No existing claim, capability declaration, assumption or condition status is weakened, and no new guarantee is declared. Strengthening evidence is allowed ([Authority](#authority)).
2. **Boundaries kept.** No dependency, toolchain, tool version, target environment or runtime library file is added, and no licence changes.
3. **Checks pass, checks unchanged.** The required checks of CI pass at the head of the pull request, and the placement policy's rules hold for any code it places. The pull request changes neither the required checks of CI, nor the evaluator, nor the files that condition 5 of [Before 0.1](placement-policy.md#before-01) of the placement policy lists, nor the check scripts that produce the evidence a record cites (for example `tests/*/check.sh`, `scripts/check-generated.sh`, `tests/generation/mutants.py`, `tests/gpu-conformance/wesl-mutants.py`). The one exception applies to those check scripts only: a pull request may add new evidence to them without removing, skipping or loosening any existing step. It does not apply to the required checks, the workflows under `.github/workflows/`, the evaluator or `governance/`: adding a required job is a change to the required checks. Any other change, strengthening included, needs the maintainer's approval.
4. **Independent review.** An independent reviewer, as condition 8 of [Delegated fragment additions](#delegated-fragment-additions) defines one (not the author; a separate run without the author's working context counts), reviewed the head revision, confirmed conditions 1, 2, 3 and 5, and found no blocking problem; the review comment names the head commit.
5. **No exposure of an unadmitted fragment.** Anything a lowering accepts beyond what it accepted at the revision its record is pinned to (for a transitional fragment, the revision pinned at adoption) is a new fragment: a new IR family, a new operation or construct accepted in an existing family, or a new claimed property. It is recorded as a `candidate` (with its own fragment record) when a record is needed, never as `transitional` and never as part of an existing fragment, and placing its code admits it to nothing. Until it is admitted (by the maintainer, or under [Delegated fragment additions](#delegated-fragment-additions)), it is not exposed through a route by which consumers rely on the existing backends. In general: no existing public entry point is widened to accept it, and no manifest declares a guarantee for it. Research results about it may be recorded (below). The routes include:
   - the direct lowerings of `Evidentc/Ir/` (for example `Ir.Program.toRust?`, `Ir.ArrayProgram.toRust?`, `Ir.F32Program.toRust?`, `Ir.F32ArrayProgram.toRust?`, `Ir.IndexedProgram.toRust?` and their `toWgsl?` counterparts, and the native `u64` printing of `Evidentc/Ir/U64Native.lean`): none of them is widened to accept the new fragment; its code gets an entry point of its own;
   - the capability tables of the existing backends (`rustBackend` and `wgslBackend`, `Evidentc/Backend/Adapter.lean`), which give every `Op` a `Capability`: an operation of the new fragment is listed only as `Capability.unsupported` (level `unsupported`, assurance `none`), and no existing entry changes its level, relation, assurance or evidence, so `legalize`, the adapters `rustAdapter` and `wgslAdapter`, and the checked passes `Adapter.toCheckedE` built from them keep refusing it with a diagnostic; no target is added to `Backend.Target` (`Evidentc/Backend/Split.lean`), and no `OpenAdapter` (`Evidentc/Backend/Open.lean`) is presented as a backend of the project for it;
   - manifests (`Evidentc.Claim`, rendered by `claimsJson` and `claimsJsonWithBuildProfiles`): a claim's status is the record of its evidence, not a guarantee, but a consumer's requirement (`runCheck`) is met by a claim of the required id and level. So the fragment's research proofs and test results may be **recorded**: in the manifest of its own research entry point (a probe, an experiment, a suite), with its honest status (`proven`, `tested`, and so on), a scope that names the fragment as a candidate and says that the claim is not a guarantee of the backend, and an id that no claim about an admitted fragment's output uses. A recorded claim meets a requirement only inside that research entry point; it is never used to meet a requirement outside it. It is **declared**, which is not allowed until admission, when such a claim is put where consumers rely on the backend (the reference consumer's manifest `tests/generation/expected/manifest.json`, or any `lake exe generate` output of `tests/generation`), when its scope does not say it is a candidate, or when it reuses the id of a claim about an admitted fragment so that a requirement on that output could be met by it;
   - `README.md` and the design documents under `docs/` do not list it as a supported output, an IR feature of a backend or a capability; they may describe it as a candidate and link its record;
   - the public API: a module is built when Lake selects it (the globs `Evidentc` and `Evidentc.+` of `lakefile.toml`), verified when it is a module file of the library (its import boundary, `tests/library/boundary.py`, and its theorems' axioms, `tests/library/check.sh`), and in the public API only when the root module `Evidentc.lean` or an entry module imports or exports it (`AGENTS.md`, The shared libraries). The modules of a candidate fragment are built and verified like every module, and are not imported, directly or through another module, by the root module or any entry module; their module documentation says that the fragment is a candidate and declares no guarantee for it.
6. **Kept with the maintainer.** Declaring a new guarantee, the first admission of a backend, the admission of a fragment outside a delegation scope, support and `productionReady` stay the maintainer's decisions.

These conditions govern ordinary development before and after a fragment is admitted or supported; admission changes who takes the lifecycle decisions of [Authority](#authority), not how ordinary development proceeds. A change that touches an admitted or supported fragment also follows [Revalidation](#revalidation-suspension-and-retirement).

Each such change is traceable as [Traceability of delegated decisions](#traceability-of-delegated-decisions) states.

## What the research model proves and what this policy adds

The criteria were studied in a research record, [Define scoped backend admission, support, revalidation and retirement criteria](https://github.com/kamiazya/takakazu/issues/676), with a Lean model `research/backend-lifecycle/Lifecycle.lean` on the branch `research/backend-lifecycle` at commit `3816bfcc45ef138d6a06477986c22ad4804c7643` (non-merging draft pull request [#678](https://github.com/kamiazya/takakazu/pull/678)). The model depends on Lean core only and is checked with `lean research/backend-lifecycle/Lifecycle.lean`.

Its theorems are about the **decision model**, not about the correctness of any real evidence:

- **Rejection without parity** (proven in the model): each negative example is rejected for its own gap (`neg1_gaps` to `neg5_gaps`, `neg5u_gaps`, `negatives_rejected`), an integer-only fragment is eligible without floating-point evidence (`pos_eligible`, `pos_float_notApplicable`), and failed evidence stays an open problem until resolved (`failed_blocks_until_resolved`, `neg6_neg7_rejected`, `resolution_clears`, `resolution_requirements`, `mutations_keep_open_problems`).
- **Separate decisions** (proven in the model): no event happens without a valid review, and entering `admittedFragment` or `supported`, and setting `productionReady`, need a maintainer's valid review and eligibility at the matching level (`step_requires_review`, `entry_requires_review`, `productionReady_requires_review`, `run_all_reviewed`, `evaluate_eligible`, `base_needs_review`).
- **Scoped invalidation** (proven in the model): `stale_not_met`, `status_scoped`, `toolchain_change_scoped`, `consumer_change_scoped`.

What the model does not show:

- Whether a real record is true: the evidence of a real backend is transcribed into the model (assumed), and whether a cited theorem, run or resolution is sound is for the reviewer.
- The delegation of [Delegated fragment additions](#delegated-fragment-additions): in the model only the maintainer enters `admittedFragment`, so the delegated route is a rule of this policy that no theorem covers.
- The stage `transitional`, the removal of `productionReady` by itself (in the model any reviewer but the author may clear it; this policy is stricter and asks for the maintainer), and the records' file layout.
- Property classes beyond the four of the model (`u32`, `f32`, refined input, declared failure), more than one fragment of a backend, inheritance between records, composition through #517, roles with authority over some backends only, and evidence that changes during a trace.
- The model assumes that claims are declared honestly beyond what failed evidence reveals.

What this document adds as policy, with no theorem behind it: the delegated route of [Delegated fragment additions](#delegated-fragment-additions); the stage `transitional` and its restriction to fragments that existed at adoption; `candidate` for a fragment added after adoption, including a widened existing family; the delegation of [Development of existing backends](#development-of-existing-backends), its exposure conditions and the split between recording a candidate's research results and declaring a guarantee; the declarations that may accompany a delegated admission; the separation of a fragment's stage from the validity of a guarantee now (the model proves only that stale evidence is not `met`, `stale_not_met`); the split between strengthening evidence and changing assurance commitments; the approval for new-target code on `main`; [Traceability of delegated decisions](#traceability-of-delegated-decisions); and the rule that widening an assumption closes no semantic gap. Each is checked by the independent review of the pull request that uses it, against the [negative cases](#negative-cases) below, not by a model or an evaluator.

## Negative cases

Each case must be rejected, by the rule named.

| Case | Rejected by |
| --- | --- |
| An agent admits a fragment outside the backend's stated delegation scope | [Delegated fragment additions](#delegated-fragment-additions), condition 2, and "a fragment outside the stated scope" in the list of what is never delegated |
| The author approves or reviews their own change | condition 8 of [Delegated fragment additions](#delegated-fragment-additions) and condition 4 of [Development of existing backends](#development-of-existing-backends): the reviewer did not write the change; [Authority](#authority): the maintainer decides the rest |
| An unadmitted fragment is exposed through an existing route (a capability-table entry, a manifest claim, a generated output, `README.md`) | [Development of existing backends](#development-of-existing-backends), condition 5 |
| An existing guarantee is weakened, or a new one declared, in a delegated change | [Development of existing backends](#development-of-existing-backends), condition 1; [Delegated fragment additions](#delegated-fragment-additions), condition 5; [Authority](#authority): changing assurance commitments is the maintainer's |
| A condition goes from `unknown` to `met` without evidence of an accepted kind, or without an independent review | principle 5; [Authority](#authority): strengthening evidence needs fresh evidence of an accepted kind and an independent review |
| An agent attests consumer benefit or maintenance responsibility | [Authority](#authority): an agent never attests on the maintainer's behalf; its reading leaves the condition `unknown` |
| A fragment added after adoption is marked `transitional` | [Applying this policy to existing backends](#applying-this-policy-to-existing-backends), step 1; [Development of existing backends](#development-of-existing-backends), condition 5 (it is a `candidate`) |
| A failure counts as resolved because its evidence became stale, is of an unaccepted kind, or its record was deleted | [Open problems](#open-problems) |
| An assumption's wording is widened to close an AST-versus-target gap | [Open problems](#open-problems); [Authority](#authority): a trust boundary is the maintainer's |
| The target-specific implementation of a new backend is placed on `main` without the maintainer's approval | [New targets on `main`](#new-targets-on-main); [Authority](#authority) |
| A refactoring removes, skips or loosens a required check or a check script, and then "passes the checks" | [Development of existing backends](#development-of-existing-backends), condition 3; [Authority](#authority) |
| A direct lowering such as `Ir.ArrayProgram.toRust?` is widened to accept an unadmitted construct | [Development of existing backends](#development-of-existing-backends), condition 5 |
| New-target code is presented as shared infrastructure that no existing backend uses | [New targets on `main`](#new-targets-on-main): shared only when an existing backend uses it in the same pull request |
| An operation is added to an existing family and reported as still part of a transitional fragment | [Applying this policy to existing backends](#applying-this-policy-to-existing-backends), step 1; [Development of existing backends](#development-of-existing-backends), condition 5 |
| A development pull request enables a capability entry or a public route for its own new fragment, as if it were a delegated admission | [Development of existing backends](#development-of-existing-backends), condition 5; [What a delegated admission may declare](#what-a-delegated-admission-may-declare): only an admission enables them |
| A guarantee is used, cited as met or presented to a consumer after a failed revalidation, or while its evidence is stale, because the stage is still `supported` | [Stage and validity are separate](#revalidation-suspension-and-retirement): the request is refused explicitly |
| A candidate's modules are imported, directly or through another module, by `Evidentc.lean` or an entry module | [Development of existing backends](#development-of-existing-backends), condition 5 (the public API) |
| A candidate's manifest claim (of an experiment, a suite or the reference consumer, through `Evidentc.Claim`) is presented as a guarantee of the backend: put in the reference consumer's manifest, scoped without "candidate", or reusing an admitted output's claim id | [Development of existing backends](#development-of-existing-backends), condition 5 (manifests) |
| An agent acts because "the evaluator does not check it" (for example placing new-target code on `main` before version 6 of the placement policy) | [New targets on `main`](#new-targets-on-main); [Relation to the placement policy](#relation-to-the-placement-policy): what an evaluator does not check is never a basis for authority |
| A pull request that uses a delegation also widens it, or a delegation is extended without a change by the maintainer | [Traceability of delegated decisions](#traceability-of-delegated-decisions); [Delegated fragment additions](#delegated-fragment-additions), condition 9 |

## Relation to the placement policy

This document links to [the placement policy](placement-policy.md) and changes neither it, nor `governance/`, nor the evaluator `governance/check.sh`, nor the required checks of CI. Two changes on the placement policy's side are left to separate pull requests:

- a cross-reference from the placement policy to this document: a reference-only change, in a pull request of its own, that changes no placement rule and no version of the placement policy;
- the change of substance, as version 6 of the placement policy, approved on its own: that its [Before 0.1](placement-policy.md#before-01) delegation does not cover placing the target-specific implementation of a new backend on `main`, which needs the maintainer's approval. Version 6 carries only this change.

Until version 6 is adopted, the rule of [New targets on `main`](#new-targets-on-main) is a rule of this policy, and agents follow it: they do not place target-specific code of a new backend on `main` without the maintainer's approval. The placement policy's evaluator does not check the rule, and what an evaluator does not check is never a basis for authority.

## Relation to other decisions

- A deferred candidate keeps its blockers and next review trigger in its tracking issue; a trigger opens a re-evaluation, not an admission. The Go candidate of the third-target probe is deferred, with its record on [Track explicit conditions for reconsidering a bounded Go backend](https://github.com/kamiazya/takakazu/issues/677).
- Evidence binding to toolchain and environment identity, and the re-recording of evidence whose environment changed, belong to #674.
