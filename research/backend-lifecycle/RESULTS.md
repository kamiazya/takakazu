# Results of the criteria-design study

Pre-registration: [#676](https://github.com/kamiazya/takakazu/issues/676), the comment
"Pre-registration: criteria-design study". Pinned revision `72b0559`. Hypotheses, acceptance and
controls were not changed; where the outcome differs from what the pre-registration expected,
this file says so.

Labels: **proven** (a Lean theorem of `Lifecycle.lean`, about the model), **tested**, **assumed**,
**unknown**, **refuted**. The model proves properties of the criteria, not of any backend: the
Rust, WGSL and Go rows are transcribed into it from `APPLICATION.md` (assumed).

## Summary

| | Verdict | Reason |
| --- | --- | --- |
| H1 | **supported** (proven, in the model; one assumption below) | the five negative examples, and the variant 5u, are rejected, each with its own gap; the integer-only positive example is eligible with no float evidence |
| H2 | **gaps recorded** (the acceptance's second branch) | Rust `u32`: technical admission conditions met, but consumer benefit and maintenance unknown (no per-fragment attestation), two more gaps at support; WGSL `u32`: three gaps at admission, five at support; nothing relaxed, no backend-specific rule |
| H3 | **supported** (proven) | no event without a valid review; entering `admittedFragment`/`supported` and setting `productionReady` need a maintainer's valid review and eligibility; axioms within `propext`, `Classical.choice`, `Quot.sound` |
| M2, M3 prediction | **refuted** | neither lets any negative example through; M2 is caught by `m2_forces_parity`, M3 by `m3_admits_without_review` with `base_needs_review`. "M2 only adds gaps" is a reading of `status`, not a theorem |
| Refutation clause | not triggered | `Candidate` has no name; `status` reads only claims, provides, identity and evidence; the Rust, WGSL and Go candidates go through the same evaluator |

## H1

| Example | Encoded as | Gaps under the proposal (`base`) | Theorem |
| --- | --- | --- | --- |
| positive: integer-only, refuses everything else | `pos` | none: `eligibleForReview`; float conditions not applicable, no float evidence | `pos_eligible`, `pos_evaluate`, `pos_float_notApplicable` |
| 1. passing sample without proof | `neg1` (lowering evidence is a sample run) | lowering proof: unknown | `neg1_gaps` |
| 2. float feature requested of an integer-only backend | `neg2` (claims `f32`, provides `u32`) | capability: unmet; float semantics, contraction: unknown | `neg2_gaps` |
| 3. stale toolchain evidence | `neg3` (current toolchain bumped) | toolchain validation, oracle, negative controls, maintenance: unknown | `neg3_gaps` |
| 4. backend that always refuses | `neg4` (soundness holds vacuously; no accepted program) | non-vacuity: unmet | `neg4_gaps` |
| 5. adapter that cannot preserve a refinement | `neg5` (claims a refined input; zero-value control fails) | refinement boundary: unmet | `neg5_gaps` |
| 5u. the same adapter, not declaring the refined input | `neg5u` | refinement boundary: unmet (a fresh failed control is never ignored, even when not applicable by claims) | `neg5u_gaps`, `failed_evidence_blocks` |

| 6. stale failed control on an undeclared property, after an adapter version change | `neg6` | no gap; one open problem | `neg6_neg7_rejected` |
| 7. failed sample run | `neg7` | no gap; one open problem | `neg6_neg7_rejected` |
| positive: 6 with a recorded independent resolution and a fresh rerun | `posResolved` | none: eligible | `resolution_clears`, `resolution_requirements` |

Examples 1 to 5u also stay rejected with a maintainer's approval in hand (`negatives_not_admitted`).

**Assumed:** claims are declared honestly beyond what failed evidence reveals. A candidate that
omits a property and has no evidence about it at all is evaluated on the properties it claims;
the profile catches an undeclared property only through fresh failed evidence (`neg5u`). The
first version of the model checked applicability before failed evidence and let `neg5u` through;
an independent review found it, and `status` now checks fresh failed evidence first.
Both attacks of the second review are now closed in the model, by a maintainer's decision:
every failed piece of evidence, fresh or stale, of an accepted kind or not, for an applicable
condition or not, is an **open problem** (`openProblems`), a category distinct from unmet and
unknown, that keeps the candidate ineligible under every rule set until a `Resolution` records
an independent review (not the author) with a rationale and the candidate's own fresh,
accepted, holding evidence of the fix (`failed_blocks_until_resolved`, proven for all
candidates). Controls: `neg6` (a failed control on an undeclared property, stale after the
adapter's version changed) and `neg7` (a failed sample run) pass every condition of the profile
and are still rejected (`neg6_neg7_rejected`, `mutations_keep_open_problems`); `posResolved`
is cleared by a recorded independent resolution (`resolution_clears`), and an author's
resolution, a missing one, resolving evidence the candidate lacks, a passing sample as the fix,
or a stale fix do not clear it (`resolution_requirements`). This is a property of the model:
whether a real resolution record is honest and its evidence sound is for the reviewer.

## H3

`step_requires_review` (every event needs a review), `entry_requires_review`,
`productionReady_requires_review`, `run_all_reviewed` (every event of every successful trace had a
valid review), `evaluate_eligible` (meeting every applicable condition, with no open problem,
yields only `eligibleForReview`), `base_needs_review` (author, independent reviewer, empty rationale, or a
review bound to another snapshot: refused; maintainer: accepted). Also `unknown_blocks`,
`stale_not_met`, `status_scoped` (scoped invalidation), `toolchain_change_scoped`,
`consumer_change_scoped`, `deprecate_needs_review_only`.

## Negative controls and mutated rules

| Control | Caught? | How |
| --- | --- | --- |
| 1-5 and 5u (above) | yes, each | `neg1_gaps` to `neg5_gaps`, `neg5u_gaps`, `negatives_rejected` |
| 6, 7 (open problems) | yes, each, under every rule set | `neg6_neg7_rejected`, `mutations_keep_open_problems` |
| M1 `unknown` counted as `met` | yes | lets example 1 through (`m1_lets_neg1`) |
| M2 applicability ignored (parity) | yes, **but not by a negative example** | rejects the integer-only positive for seven unrelated conditions (`m2_forces_parity`); still rejects all six negatives (`m2_rejects_negatives`) |
| M3 review step removed | yes, **but not by a negative example** | admits the eligible positive with no review, automatic adoption (`m3_admits_without_review`); still admits none of the six (`m3_rejects_negatives`) |
| M4 staleness not checked | yes | lets example 3 through (`m4_lets_neg3`) |

**Finding (deviation from the expectation).** The pre-registration expected each mutated rule to
let at least one of the five negative examples through. That holds for M1 and M4 and is
**refuted** for M2 and M3. M2 can only add gaps (it evaluates conditions that were not
applicable and changes nothing else; by inspection of `status`, not a theorem), and M3 removes
only the review, which none of the negatives reaches because each is ineligible. They are caught by the positive control (H1, no
parity) and by the H3 control (no adoption without review), which the model states as theorems.
The model was not changed to make M2 or M3 pass a negative example.

## Application (H2)

See `APPLICATION.md`. Computed by `rust_gaps`, `wgsl_gaps`, `go_gaps`:

- Rust `u32`: admission `[consumerBenefit unknown, maintenance unknown]` (assumed met from
  `README.md` and the #604 decision, which are project-level statements, not per-fragment
  attestations; treated as Go's agent reading is); support adds `coverageRecord unknown,
  compatibility unknown`.
- WGSL `u32`: admission `[oracleAgreement unknown, consumerBenefit unknown, maintenance unknown]`
  (the run against an independent oracle is a by-hand record on Mesa 25.2.8; the CI image has
  Mesa 26.2.4); production adds coverage, compatibility and execution on a physical GPU.
- Go `u32`: admission `[capability unmet, toolchainValidation unknown, oracleAgreement unknown,
  negativeControls unknown, consumerBenefit unknown, maintenance unknown]`: continue deferral, as
  #677 records. The probe's runs are taken as unbound (the stricter reading of #677 rows 5 and 7;
  `APPLICATION.md`, "Difference from #677").

## Changes to earlier theorems

The open-problem rule changed three statements, not their content for the earlier examples:
`eligible` also requires `openProblems c = []`, so `eligible_iff` gained that conjunct (its first
half is now `gaps_nil_iff`); `evaluate_eligible` takes the hypothesis that there is no open
problem; `Outcome.notEligible` also lists the open problems. Every other theorem, and every gap
list, is unchanged.

## Not done

- No `lake build` of the repository and no re-run of any check: the Rust/WGSL evidence is read
  from committed files, manifests, records and axiom reports at `72b0559` (disk limits).
- The claim that the CI image's Mesa is 26.2.4 is read from `records/lavapipe.json`, not observed.
- No Go code was run; the Go rows come from the probe at `ca47f44` and #677.
- No independent review yet; no maintainer decision. No policy, gate or workflow was changed.
- The model fixes the candidate's evidence along a trace (evidence does not change between
  steps); revalidation is modelled by re-evaluating with a bumped identity, not as an event.
- Roles are three constants; the placement policy's Before 0.1 delegation is not modelled.

## Check

```console
$ export PATH=$HOME/.elan/bin:$PATH
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ lean research/backend-lifecycle/Lifecycle.lean; echo "exit=$?"
'BackendLifecycle.gaps_nil_iff' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.eligible_iff' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.evaluate_eligible' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.unknown_blocks' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.unmet_blocks' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.failed_evidence_blocks' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.failed_blocks_until_resolved' depends on axioms: [propext, Quot.sound]
'BackendLifecycle.stale_not_met' depends on axioms: [propext, Classical.choice, Quot.sound]
'BackendLifecycle.status_scoped' depends on axioms: [propext, Classical.choice, Quot.sound]
'BackendLifecycle.step_requires_review' depends on axioms: [propext]
'BackendLifecycle.entry_requires_review' depends on axioms: [propext]
'BackendLifecycle.productionReady_requires_review' depends on axioms: [propext]
'BackendLifecycle.run_all_reviewed' depends on axioms: [propext]
'BackendLifecycle.pos_eligible' depends on axioms: [propext]
'BackendLifecycle.pos_evaluate' depends on axioms: [propext]
'BackendLifecycle.pos_float_notApplicable' depends on axioms: [propext]
'BackendLifecycle.neg1_gaps' depends on axioms: [propext]
'BackendLifecycle.neg2_gaps' depends on axioms: [propext]
'BackendLifecycle.neg3_gaps' depends on axioms: [propext]
'BackendLifecycle.neg4_gaps' depends on axioms: [propext]
'BackendLifecycle.neg5_gaps' depends on axioms: [propext]
'BackendLifecycle.neg5u_gaps' depends on axioms: [propext]
'BackendLifecycle.negatives_rejected' depends on axioms: [propext]
'BackendLifecycle.neg6_neg7_rejected' depends on axioms: [propext]
'BackendLifecycle.resolution_clears' depends on axioms: [propext]
'BackendLifecycle.resolution_requirements' depends on axioms: [propext]
'BackendLifecycle.mutations_keep_open_problems' depends on axioms: [propext]
'BackendLifecycle.m1_lets_neg1' depends on axioms: [propext]
'BackendLifecycle.m4_lets_neg3' depends on axioms: [propext]
'BackendLifecycle.m2_forces_parity' depends on axioms: [propext]
'BackendLifecycle.m2_rejects_negatives' depends on axioms: [propext]
'BackendLifecycle.m3_admits_without_review' depends on axioms: [propext]
'BackendLifecycle.base_needs_review' depends on axioms: [propext]
'BackendLifecycle.m3_rejects_negatives' depends on axioms: [propext]
'BackendLifecycle.negatives_not_admitted' depends on axioms: [propext]
'BackendLifecycle.posSupported_eligible' depends on axioms: [propext]
'BackendLifecycle.toolchain_change_scoped' depends on axioms: [propext]
'BackendLifecycle.consumer_change_scoped' depends on axioms: [propext]
'BackendLifecycle.deprecate_needs_review_only' depends on axioms: [propext]
'BackendLifecycle.rust_gaps' depends on axioms: [propext]
'BackendLifecycle.wgsl_gaps' depends on axioms: [propext]
'BackendLifecycle.go_gaps' depends on axioms: [propext]
exit=0
```

42 reports, 42 theorems; no `sorryAx`, no `Lean.ofReduceBool`, no warning. The file uses Lean core
only and contains no `sorry` or `native_decide`. SHA-256 of `Lifecycle.lean`:
`f4a72012160106d688e344c19a3d06fa5bab1bacb60b4c88865d89d355a8f502`. About 5 s on this machine.
