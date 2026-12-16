# Backend lifecycle policy

This policy decides when a target backend of takakazu (a printer, lowering and adapter that turn the shared IR into code for one target) is admitted, supported, certified for production, revalidated, narrowed, deprecated or retired, and who decides each step. It applies the same way to every target: a source language (Rust, WGSL, Go), a binary or intermediate format (SPIR-V, WebAssembly), an instruction set (RISC-V) or anything else. Naming a target in this document approves nothing for it.

It does not decide where code goes. Landing code in `Evidentc`, `evident`, a test suite or anywhere else is a placement under [the placement policy](placement-policy.md), with its own assessment, approval and delegation. A merged placement does not admit a fragment, and an admitted fragment does not place code. Research follows the branch-based workflow of [Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604) and [Evaluate branch-based incubation](https://github.com/kamiazya/takakazu/issues/589): probes run on research branches with non-merging draft pull requests.

The records of the existing backends, and the format and inheritance of records, are in [docs/backends/](backends/README.md).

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
| any change of assurance level of a fragment or of the backend (raising or lowering a status, adding or removing an assumption, changing a declared capability's assurance) | the maintainer |
| removing `productionReady` from a supported fragment | the maintainer |
| end of support: narrowing, suspension, deprecation or retirement of an admitted or supported fragment, and retiring a candidate | the maintainer |
| a backend-level attestation (consumer benefit, maintenance, compatibility) | the maintainer; an agent never attests on the maintainer's behalf |
| adding a candidate, pre-registering and running a probe on a research branch, publishing an evaluation or a gap list, recording a candidate or probe as `deferred` or re-opening a deferred one for a probe | an agent, with an independent review where the lifecycle table asks for one |
| resolving an open problem | an independent reviewer, with fresh resolving evidence; the stage change that may follow is decided as above |

The delegation of approvals in [Before 0.1](placement-policy.md#before-01) of the placement policy covers placements only. It does not extend to any decision of this table. Conversely, the delegation of [Delegated fragment additions](#delegated-fragment-additions) is independent of it: it does not end with the first release 0.1 (the tag `v0.1.0`), and lasts until the maintainer narrows or withdraws it.

## Delegated fragment additions

An agent may admit a further fragment to a backend that is already admitted, and merge the pull request that records it, only when all of these hold:

1. **Admitted backend.** The backend has a backend record whose first admission the maintainer approved, and every fragment of it that the new one builds on is `admittedFragment` or `supported`, with no open problem and not needing revalidation.
2. **Stated scope.** The backend record states a delegation scope, written by the maintainer: the IR families and property classes for which further fragments may be added without the maintainer. The new fragment is inside it.
3. **Inherited judgments.** Consumer benefit and dependencies, licensing, security and maintenance are inherited from the maintainer's current attestations in the backend record, and those attestations name the delegation scope; the fragment adds no judged item of its own.
4. **No new boundary.** The pull request adds no dependency (Lake, Cargo or other package), no toolchain, tool or tool version, no target environment beyond those the backend record states, no runtime library file, and changes no licence. The required checks of CI are not changed.
5. **Assurance unchanged.** No claim, capability declaration, assumption or condition status of the backend or of its existing fragments changes. Every condition that applies to the new fragment already has, in the backend record, a baseline from an admitted fragment (so a first fragment claiming a new property class, such as the first floating-point, refined-input or declared-failure fragment, is never delegated), and the new fragment's evidence for it has at least that baseline's kind and status. The fragment adds no assumption that the backend record does not list.
6. **Complete record.** The fragment's record lists every applicable condition at the admission level, each `met` with evidence of an accepted kind that is fresh at the head commit of the pull request (for evidence from CI, a run for that head); none is `unmet` or `unknown` (`unknown` is not met). It lists the refused features with their refusal kinds, the axiom report of every cited theorem (no `sorryAx`; `Lean.ofReduceBool` only where named), the non-vacuity witness and the negative controls with their counts, and no open problem of the backend or of the fragment is unresolved.
7. **CI green.** The required checks of CI pass at the head of the pull request.
8. **Independent review.** A reviewer that did not write the change (a separate agent run without the author's working context counts) reviewed the head revision, checked the fragment record against its sources (each cited theorem, record and run) and conditions 1 to 6, and found no blocking problem. The review is recorded on the pull request as a comment that names the head commit and its findings.
9. **Narrow change.** The pull request changes neither this policy, nor the files that condition 5 of [Before 0.1](placement-policy.md#before-01) of the placement policy lists (the placement policy, `governance/`, the workflows, the scripts that define the required checks and their evidence, the placement rule of `AGENTS.md`), nor the backend record or another fragment's record. It adds the new fragment's record, and the code and evidence of that fragment; any placement of code in it also follows the placement policy, and a unit it adds under `governance/units/` is the one that policy allows.
10. **Stated in the pull request.** The pull request says that it is made under this section, quotes the fragment's profile table unchanged, and links the review comment.

A fragment added under condition 5 is not a change of assurance level: it changes no existing claim, assumption, capability declaration or condition status, and its own evidence meets the baselines the backend record already has. Anything else that would raise or lower a status, add or remove an assumption, or change the assurance a capability declares is a change of assurance level and needs the maintainer.

This delegation does not depend on the placement policy's [Before 0.1](placement-policy.md#before-01) and does not end at the first release 0.1; it lasts until the maintainer narrows or withdraws a backend's delegation scope. The maintainer may revert such an admission at any time, by reverting its pull request; the fragment's record is kept as history and the fragment returns to `candidate`. The maintainer may narrow or withdraw a backend's delegation scope at any time by a change to its backend record. These are never delegated: the first admission of a backend; promotion to `supported`; `productionReady`; any change of assurance level; end of support; a new dependency, toolchain or target environment; a fragment outside the stated scope; resolving an open problem without an independent reviewer; and any change to this policy.

## Records

A record is evidence bound to a revision, in the form of [docs/backends/README.md](backends/README.md): one directory per backend, whose `README.md` is the backend record and holds what all its fragments share, and one file per fragment, which states only what differs from it and holds the fragment's stage. Adding a fragment adds a file and changes no other record. A record is replaced at a new revision, not edited to track progress; progress and open questions belong in issues.

## Applying this policy to existing backends

Adopting this policy changes no check, claim, manifest, capability table, workflow or support commitment, and it stops no existing support. The backends that exist when it is adopted are migrated as follows.

1. **Transitional status.** Each existing backend, with the fragments its lowerings accept at the adoption revision, is recorded as *transitional*. A transitional fragment keeps every guarantee, check and commitment it had; it is neither reported as `admittedFragment` or `supported` under this policy nor demoted, suspended or retired by it.
2. **Initial records.** Each existing backend gets a backend record and fragment records at a pinned revision, filled from evidence that exists at that revision. A condition without such evidence stays `unknown`; nothing is inferred to be `met`. Known failures and evidence recorded in an older environment are kept as history and listed, not dropped.
3. **Maintainer's judgments.** The maintainer records, or declines, the backend-level attestations (consumer benefit; dependencies, licensing, security and maintenance) in a pull request that changes only the backend record. An agent may write its reading next to them, marked as a reading.
4. **Decisions per fragment.** For each transitional fragment the maintainer decides, when its record is eligible at the matching level: admit it, promote it, or keep it transitional. A fragment that is not eligible stays transitional with its gaps listed; the gaps are worked on in the issues that own them.
5. **Changes during the transition.** Work within a transitional fragment (fixes, refactoring, more proofs or evidence) continues under the existing rules. Code for a new fragment of a transitional backend (a new IR family or a new claimed property) may still be placed under the placement policy, but placement does not admit it: until the maintainer decides, that fragment is a `candidate` under this policy, not `transitional`, and it is not reported as admitted or supported. Its admission is the maintainer's decision, since the delegation needs an admitted backend.
6. **End of support stays a decision.** A transitional fragment loses support only by the maintainer's decision under [Authority](#authority), never because of this policy, a gap in its record or a stale piece of evidence.
7. **Completion.** The migration of a backend ends when the maintainer has decided each of its transitional fragments. The policy sets no deadline.

## What the model shows and what it does not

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

## Relation to other decisions

- A deferred candidate keeps its blockers and next review trigger in its tracking issue; a trigger opens a re-evaluation, not an admission. The Go candidate of the third-target probe is deferred, with its record on [Track explicit conditions for reconsidering a bounded Go backend](https://github.com/kamiazya/takakazu/issues/677).
- Evidence binding to toolchain and environment identity, and the re-recording of evidence whose environment changed, belong to #674.
