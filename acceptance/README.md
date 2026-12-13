# acceptance

The evaluator of the [experiment acceptance policy](../docs/experiment-acceptance-policy.md) (version 0.3.0), its proofs, a collector of the facts it decides on, and the controls of both. It is **report-only**: no workflow computes a decision for a pull request, no `check.sh`, ruleset or permission reads anything here, and nothing merges by it. The workflow `.github/workflows/acceptance.yml` only builds and checks this package (section "What is tested"); it runs the code of the change it tests, so it is not the trusted side of section 4 of the policy, and it is not a required check. The hypotheses it answers (H3, H4, H4b) and the threats T1 to T13 are in the [plan](../docs/experiment-acceptance-plan.md); the baseline is in [docs/experiment-acceptance-baseline.md](../docs/experiment-acceptance-baseline.md).

## Where it lives, and why

A Lake package of its own at the repository root, beside `governance/`, depending on Lean core only:

- **Not under `experiments/`.** A directory there with a `check.sh` is discovered and run from the pull request's checkout, so the pull request under evaluation would control it (plan, section 2.2). Nothing here is a `check.sh`, and `experiments/` holds no file of this package. Every path of the package is class X by the classifier's rule `X-path-other`, so a change to the evaluator never takes the route it decides.
- **Not inside `governance/`.** That package is the placement evaluator; a change to it is a change of the placement policy's evaluator. This package does not import `governance/` and `governance/` does not import it, so the placement evaluator's proofs do not depend on it and are unchanged.
- **No reuse of the placement model.** Its judgement is indexed by a fixed type of seven destinations (`Governance.Destination`), a request names one result and one destination, and a policy version is a number. Hosting the acceptance decision there would need a new destination or a new request type, which changes types that the placement evaluator's theorems are stated over (H3's refutation condition). Its generic parts (`Governance.Canon`, `Governance.Closure`) are not needed by a decision over facts that the collector computes. The few definitions this needs are written here, and that cost is recorded. **H3 is refuted by this argument, without a prototype**: no table was stated beside `Governance.V0.policy` and no reuse was attempted, so the refutation rests on reading the types above, not on a failed build.

Section 4 of the policy asks that the deciding code be read from the base. This package is the code; how a trusted side would run it from the base is stage 4 and is not built here.

## What is proven

`Acceptance/Spec.lean` states the decision as propositions (applicability as the union of the rows of section 6, the class by the strings the classifier prints); `Acceptance/Evaluate.lean` computes it with a match per requirement; `Acceptance/Properties.lean` relates them. Every theorem depends on `propext`, `Classical.choice` and `Quot.sound` at most (`Axioms.lean`). The main ones:

- `evaluate_eligible_iff`: the decision is eligible exactly when the input is well formed, the class is N or R, every applicable requirement is met, and the revision binding holds (`Spec.Eligible`).
- Fail-closed: `not_eligible_of_not_met`, `not_eligible_of_status` (no supplied fact with status `met`, whatever else it says, or none), `not_eligible_of_count` (missing or repeated fact), `not_eligible_of_class_unreadable`, `not_eligible_of_unknown_requirement`, `not_eligible_of_unknown_signal_name`; `applies_of_not_absent`: a kind that is not supplied once as `absent` applies.
- Non-vacuity: `evaluate_witness_eligible`: a concrete document (`Acceptance.witness`, class N, every supplied fact met, every kind absent) is eligible, so `Spec.Eligible` is satisfiable; `checked_of_eligible`: an eligible decision is not of class X or S and reports A-class, A-revision and A-checks as met.
- Non-compensation: `not_eligible_setFact`: replacing the fact of any applicable requirement by any status other than `met` makes the decision not eligible, whatever the others say; `not_eligible_of_class`.
- Revision binding: `evaluate_names` (the decision names the base, head, policy version and digest of its input); `currentFor_iff`, `not_currentFor_of_head_ne`, `not_currentFor_of_base_ne`, `not_currentFor_of_digest_ne` (a decision is current only for the base, head and digest it was computed for); `bound_of_eligible` (an eligible decision is for full commit names and the digest compiled in).
- Applicability: `applies_congr` (a function of the class and the signals only), `applies_setFact`.
- `results_requirements` (every requirement is reported, in order, no early exit) and `reported_of_not_met`.

What these do not say: that a fact is true of the repository; that the merge uses the evaluated head and base (the platform, H5); that the signals were read from files and not written by the author (the input has no field for a label, and `knownSignal` refuses an unknown one, but what the collector puts in a signal is the collector's). `Spec` is the authors' reading of the policy in Lean; that it says what the policy's prose says is not proven. The JSON reading in `Main.lean` is not proven; it is written to fail closed (exit 2, not eligible) on a document that is not of the expected shape, including an object that repeats a key at any depth, and the fact controls test finitely many such documents.

## What is tested

`python3 -I acceptance/selftest.py` (after `lake build` in this directory). The workflow `.github/workflows/acceptance.yml` runs, on a pull request or a push to `main` that changes this directory, the policy, the classifier or its fixtures: `lake build`, the axiom check of `Axioms.lean` with the shared checker (42 reports), this self-test, `scripts/classify-change.py --self-test`, and a comparison of the digest pinned in `Acceptance/Model.lean` with the SHA-256 of the policy. The self-test checks:

- the policy digest compiled into the evaluator equals the SHA-256 of `docs/experiment-acceptance-policy.md`;
- the fact controls of `controls/facts.json`: positive documents (an ordinary new experiment, an honest counterexample, a documented inconclusive result, a code-generating experiment, a hardware record, a registration of class R) and one negative control per threat and per malformation, each with the exact decision, the exact map of not-met requirements and the exit status expected;
- repository controls: a scratch git repository with a branch per threat and per malformed value of the head (among them a new experiment registered with a module unit, positive, and with a module unit of another experiment, negative; a `ci.json` tool or Lake dependency that is an object, a lakefile `require` that is a number; `exhaustive-args`, `exhaustive-schedule` and `cache-lake-packages` present with an empty or false value), collected by `collect.py` and decided by `accept`, each with the exact class, classifier reason, sets of unmet and unknown requirements, and digests of the classifier and evaluator expected; for the positive ones, the facts that would have to be met for the change to be eligible.

## What is assumed

- Lean 4.19.0 and its kernel; git, and that the objects and history of the clone are the real ones; Python 3.11 or later.
- `collect.py` is trusted code: what it marks met or unmet is as good as its reading. It reads both revisions as data and runs the base's classifier and lint (read with `git show`) on them; it runs nothing of the head. Its tests are the repository controls, finitely many.
- The decision records the digests of the classifier and of the evaluator (the tracked files of `acceptance/`) at the trusted revision; that the `accept` which decides was built from those files is assumed.
- A-record is met by the presence of headings for the question, the result, the scope and the limitations; whether the record is honest is not decided (policy, section 8). A-resources is decided from `ci.json` and the sizes of the files.

## What is not established

- H1 and H5 (that the platform can make a check the pull request cannot change required, and enforce the decision on the revision that merges): not tested; they need a scratch repository on the platform.
- Most facts: every requirement marked T(U) or T+P in section 5 is unknown without a trusted run of the head or the platform's record, and so are the kinds that need the claims of the run. `collect.py` alone, which runs nothing of the head, therefore never makes a change eligible; the self-test names, for each positive control, the facts that a trusted run would have to establish, and the baseline records them for past changes and existing experiments.

## Commands

```sh
cd acceptance && lake build && lake env lean Axioms.lean | python3 -I ../scripts/check-axioms.py check --count 42
python3 -I acceptance/selftest.py
python3 -I acceptance/collect.py BASE HEAD > facts.json && acceptance/.lake/build/bin/accept facts.json
python3 -I acceptance/collect.py --as-new NAME REV       # an existing experiment as if newly added
python3 -I acceptance/baseline.py REV                    # the baseline of H4
```

`accept` exits 0 when eligible, 1 when not, 2 when the input was not read (not eligible).
