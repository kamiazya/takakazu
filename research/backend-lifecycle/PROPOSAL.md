# Proposal: scoped backend admission, support, revalidation and retirement

A draft for independent review and a maintainer's decision
([#676](https://github.com/kamiazya/takakazu/issues/676)). It changes no policy, gate, workflow,
toolchain or backend. `Lifecycle.lean` models it and proves the properties listed in
`RESULTS.md`.

## Principles

1. **The unit is a fragment, not a language.** A backend is admitted, supported or retired for a
   stated fragment (an IR family, its claimed properties, and stated target environments). No
   feature parity with Rust or WGSL is required.
2. **Conditions met trigger a review, not adoption.** The profile's outcome is only
   *eligible for review* or a list of gaps. Every stage change needs a recorded review.
3. **Applicability follows claims, not the backend.** A condition applies because of a claimed
   property (for example `f32`) or the decision level, never because of which backend asks.
   An unsupported feature is refused explicitly; it is not admitted with weaker evidence.
4. **Unknown is not met; stale is not met.** Evidence counts only when its kind is accepted for
   the condition and its identity matches the current one on what the condition depends on.
5. **Three separate decisions.** Admission to main, public support and production readiness
   are decided separately, at increasing levels of the same profile.
6. **Reuse, do not redefine.** Semantic and transform contracts are those of `Evidentc.Transform`
   (`Checked`, `CheckedE`, `Refusal.Kind`) and `Evidentc.Backend`; conformance evidence is that of
   #377/#627; evidence identity and invalidation are those of #674/#519; composition of
   independently developed providers and capabilities is that of #517; code placement is
   `docs/placement-policy.md`.

## Lifecycle

Stages: `candidate`, `researchProbe`, `deferred`, `admittedFragment`, `supported`, `deprecated`,
`retired`. `productionReady` is a separate flag, only on `supported`.

| From | To | Reviewer | Evidence | Rationale recorded | Typical trigger |
| --- | --- | --- | --- | --- | --- |
| candidate | researchProbe | independent reviewer or maintainer | pre-registration (hypotheses, acceptance, controls) | why the probe is worth running | a stated consumer question |
| candidate, researchProbe | deferred | independent reviewer or maintainer | probe results, gap list | blockers and the next review trigger | probe finished with gaps |
| deferred | researchProbe | independent reviewer or maintainer | the trigger that fired | which blocker changed | a shared change named in the trigger |
| researchProbe, deferred | admittedFragment | maintainer | profile at **admission** level eligible, at the current identity | fragment, refused features, consumer, cost | eligibility reached |
| admittedFragment | supported | maintainer | profile at **support** level eligible | public commitment, compatibility statement, owner | consumer reliance |
| supported | productionReady (flag) | maintainer | profile at **production** level eligible (execution on each stated environment) | environments covered, incident response | consumer deployment |
| supported | admittedFragment | maintainer | revalidation gaps | narrowing or suspension of public support | revalidation failed, partly |
| admittedFragment, supported | deprecated | maintainer | revalidation result or cost record | migration path and date | unmet conditions, cost, replacement |
| admittedFragment | deferred | maintainer | revalidation gaps | suspension while a blocker is fixed | shared change broke a condition |
| deprecated | supported | maintainer | profile at support level eligible again | why reinstated | gap fixed |
| candidate, researchProbe, deferred, admittedFragment, deprecated | retired | maintainer (retirement is a decision, even of a candidate never admitted) | last profile, consumer impact | why, and what remains reproducible | rejection, no consumer, unfixable gap, security |
| retired | candidate | maintainer | new proposal | what changed | new consumer need |

In `Lifecycle.lean` the role rule is simpler: entering `candidate`, `researchProbe` or `deferred`
needs any reviewer but the author; every other entry needs a maintainer. The author never counts
as reviewer. A review is valid only when it approves, has a non-empty rationale, is bound to the
current evidence identity and cites evidence that the candidate has.

**Relation to the placement policy.** Landing a backend's code in `Evidentc` is a placement and
follows `docs/placement-policy.md` (assessment, approval, admission; before 0.1 its delegation
with an independent reviewer). The stage `admittedFragment` is the separate decision that the
fragment is a backend of the project; this proposal keeps it a maintainer's decision. Whether the
Before 0.1 delegation should also cover `admittedFragment` is an open decision (below).

## Per-fragment admission profile

Each row is one condition. Status: met, unmet, not applicable, unknown. Level: the first decision
at which it applies. Fresh failed evidence makes a condition unmet even when the claims make it
not applicable: a failed control is never ignored. Beyond the profile, every failed piece of
evidence (fresh or stale, of any kind, for an applicable condition or not) is an **open problem**
that keeps the fragment ineligible until a resolution record exists: an independent review (not
the author) with a rationale, and fresh evidence of an accepted kind that shows the fix.
Staleness or an unaccepted kind never resolves a failure.

| Condition | Applies | Accepted evidence | Reuses | Stale when |
| --- | --- | --- | --- | --- |
| capability: every claimed property is a declared capability of the target | always | the capability declaration (computed) | `Backend.Capability` (#374); for a library-backed or composed capability, the provider/requirement model of #517 | — |
| shared contract: the lowering is an instance of `Checked`/`CheckedE` | always | proof | `Evidentc.Transform` (#373) | shared IR |
| refusal: unsupported requests refused with a `Refusal.Kind` | always | proof or control run | `Transform/Refusal`, `Backend/ToChecked` | shared IR, adapter |
| lowering proof, scoped to the fragment, axioms reported | always | proof (not a sample run) | `toRust_eval` style theorems | shared IR, adapter |
| non-vacuity: some program of the fragment is accepted | always | witness (`AcceptsSome`) | `Transform/NonVacuous` | shared IR, adapter |
| toolchain validation of the printed text, beyond samples | always | tool check (fuzz or every accepted program) | `tests/ir-fuzz`, `check-generated.sh` | + toolchain |
| executed agreement with an independent oracle | always | oracle run | #377 harness, `check_vectors.py` | + runtime |
| negative controls (wrong lowering, invalid source, unsupported request, stale evidence) | always | control run | #374, #377, #627 mutants | + toolchain |
| consumer benefit over alternatives | always | maintainer attestation (an agent's reading leaves it unknown) | placement policy, judged criteria | consumer |
| dependencies, licensing, security, maintenance | always | maintainer attestation | `AGENTS.md`, `OUTPUT-EXCEPTION.md`, `tests/library/boundary.py` | consumer, toolchain |
| float semantics | only if `f32` is claimed | proof | `Binary32Ops`, #674 | shared IR, adapter |
| contraction/rounding policy | only if `f32` is claimed | proof or target execution (assembly is not execution) | #674, #378 H3 | + runtime |
| refinement boundary (e.g. nonzero) | only if refined inputs are claimed | proof or control run (zero-value bypass) | #302 | shared IR, adapter |
| declared failure | only if declared failures are claimed | proof | #360 | shared IR, adapter |
| feature coverage and regression record | support and up | record | #627 | + toolchain |
| compatibility and migration statement | support and up | maintainer attestation | #519 | consumer |
| execution on each stated environment | production | target execution | #674 | + runtime |

The record also states the fragment's representation and failure obligations (what a trap or
an out-of-range value is in the target; #360, #302), the refused features with their refusal
kind, the pinned inputs and the identities of every piece of evidence. It does not ask for
evidence of features the fragment does not claim.

**Composition (#517).** The profile evaluates one fragment of one backend. When a fragment's
capability is provided by something else (a library-backed operation, a pass from another
provider, a rewrite before the lowering), the capability and shared-contract rows are discharged
through #517's typed provider/requirement composition, including its rejection of stale
evidence, missing authority and incompatible requirements; this proposal does not define a
second composition rule. The model does not use it because no candidate here composes providers.

## Revalidation, invalidation, suspension, retirement

| Trigger | Component | Conditions invalidated (become unknown until re-run) |
| --- | --- | --- |
| shared IR or contract change | shared IR | every condition but capability and the judged ones |
| the backend's lowering, printer or adapter change | adapter | refusal, proof, non-vacuity, float, refinement, failure, toolchain, oracle, controls, coverage, execution |
| target compiler, validator or linker change | toolchain | toolchain validation, controls, coverage, oracle, contraction, execution, maintenance |
| runtime, driver or ISA change | runtime | oracle, contraction, execution |
| consumer, maintainer or dependency change; security incident | consumer | consumer benefit, maintenance, compatibility |
| a regression (a failing control or oracle run) | — | the condition becomes unmet (opposing fresh evidence) |

Invalidation is scoped: a change to a component a condition does not depend on leaves its status
unchanged (`status_scoped`). An admitted or supported fragment whose profile is no longer
eligible *needs revalidation*; it is not demoted automatically. The maintainer then keeps it
(after re-running the evidence), narrows it (`supported` to `admittedFragment`, or a smaller
fragment), suspends it (`deferred`), deprecates or retires it, each with a recorded review. A
security incident in a dependency or the emitted code is a consumer-component trigger and may
justify immediate suspension. Production readiness is cleared by any move out of `supported`.

## Compatibility and migration

- Before 0.1 there is no compatibility promise for any fragment; the statement required at the
  support level says what a consumer may rely on after that (pinned regeneration under #604;
  identity of emitted text per revision; refusal instead of silent change).
- Deprecation states the replacement or the last revision that supports the fragment, and keeps
  the evidence reproducible at that revision (#589: durable evidence before deleting a branch).
- Narrowing a fragment refuses the removed requests explicitly; it never falls back to another
  target or a weaker relation.

## Admission record (checklist)

1. Fragment: IR family, claimed properties, refused features and their refusal kinds, stated
   target environments.
2. Level requested: admission to main, public support, or production readiness.
3. The profile table: every condition with status, evidence links, evidence kind and identity
   (shared IR revision, adapter revision, toolchain and runtime versions, artifact digests).
4. Axiom report of every cited theorem; no `sorryAx`; `Lean.ofReduceBool` only where named.
5. Negative controls run, with counts; non-vacuity witness.
6. Consumer, alternatives (including existing targets), cost (adapter size, CI time, toolchain),
   dependencies and licences, security contact.
7. Gaps listed as gaps, with blocker or related work; nothing relaxed. Every failed piece of
   evidence with its resolution record (reviewer, rationale, resolving evidence), or listed as
   an open problem.
8. Reviewer, role, decision, rationale, the evidence snapshot reviewed, date.
9. Next review trigger for a deferred or deprecated fragment.

## Decision process

1. Anyone may evaluate a fragment against the profile and publish the record (an agent's reading
   of a judged condition is listed, and leaves it unknown).
2. An eligible outcome opens a review; it adopts nothing.
3. An independent reviewer checks the record against its sources; the maintainer decides and
   records the rationale. Code placement follows the placement policy in its own pull request.
4. A deferred fragment keeps its next review trigger and blockers in its tracking issue; the
   trigger firing opens a re-evaluation, not an admission.

## Machine-readable profiles

The Lean model shows that the criteria can be evaluated mechanically. A machine-readable
profile per fragment is useful only once a second backend exists to apply it to; until then the
checklist above is enough. No automatic enforcement is proposed.

## Open decisions for the maintainer

- Whether the Before 0.1 delegation of the placement policy covers `admittedFragment` too.
- Whether a by-hand GPU record may count for the admission level, and how long it stays current.
- Whether existing Rust and WGSL support is recorded retroactively with this checklist, closing
  the gaps in `APPLICATION.md`.
