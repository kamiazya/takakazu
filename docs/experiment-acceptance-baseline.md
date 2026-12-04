# Experiment acceptance: baseline of the evaluator

Run on 2026-12-04 at commit `8532280` (policy version 0.1.0, digest `sha256:947fcabc8dab980fa13e969e3d1fd4213e1e0f3b53044d976e651267ce3a6ed9`), for hypotheses H4 and H4b of the [plan](experiment-acceptance-plan.md), with the evaluator and collector of [`acceptance/`](../acceptance/README.md). It is a dated record and is not updated as the repository changes.

## Method

- **Collector.** `acceptance/collect.py` reads the base and the head as git objects, runs the classifier and the lint of the trusted revision (read with `git show`) on them as data, and runs nothing of the head. It marks a fact met only where the policy marks it T and the data decide it (A-class, A-resources, A-record by presence), unmet where the data show a violation, and unknown otherwise, with the reason.
- **Evaluator.** `lake exe accept` of `acceptance/`, whose decision is proven equivalent to `Acceptance.Spec` (`Acceptance.evaluate_eligible_iff`), the authors' reading of the policy in Lean; that `Spec` says what the policy's prose says is not proven.
- **Merged pull requests.** The 122 merged changes of `scripts/classify-change-replay-labels.json` (the set of the [replay](experiment-acceptance-replay.md)), each from its recorded base to its recorded head. Their bases have no policy and no classifier, so the tools and the policy were read from `8532280` (`--tooling`): this is a replay, not a decision, and A-revision is unknown for that reason. The lint of today is applied to heads written before some of its rules existed (for example `E-axioms-own` on changes made before the shared axiom check).
- **Existing experiments.** Each directory of `experiments/` at `8532280` (53), as if newly added: a base that is `8532280` without the directory and its units, and a head that is `8532280` (`collect.py --as-new`), collected with the tools of that base.
- **Command.** `python3 -I acceptance/baseline.py 8532280`; its output is reproduced below unedited. It was run again with the collector as corrected after review (A-resources judged by the presence of `exhaustive-args` and `cache-lake-packages`, values of the wrong type read as findings); every count was unchanged, and the reasons of three experiments changed wording.
- **Rule.** The policy is not weakened to admit anything. A gap is recorded.

Two defects of the collector were found and fixed while running it, before this record: a change that removes the only `check.sh` gave A-run unknown instead of unmet (found by a repository control of the self-test, whose expectation was not changed), and a `rev` of a Lake `require` was compared with the commits that manifests pin instead of the revisions they were asked for, so every experiment requiring mathlib had A-closure unmet (found in a first run of this baseline). The second fix still requires the head's manifest to pin a commit that a manifest of the base pins.

## Summary

- **Eligible: none.** Of 122 merged changes and 53 experiments, nothing is eligible. This is the expected state of the collector alone: A-revision is never met without the platform's record (H5), and every T(U) requirement is unknown without a trusted run.
- **Class.** The merged changes give 15 N and 107 X, as in the replay. Of the existing experiments added alone, 28 are N and 25 X: 23 `X-protected` (required by another experiment, or in the list of section 3.2) and 2 `X-units-many` (contract-shrinking, metamorphic-relations: a package unit and a module unit).
- **Facts that no collector without a trusted run establishes:** A-revision, A-checks, A-binding, A-observed, A-reproducible, A-oracle, A-environment are unknown everywhere; A-run, A-axioms, A-closure, A-license, A-generated, A-existing are unknown wherever the data show no violation. None of these 13 requirements is met in any row.
- **Kinds.** Every signal that needs the claims of the run (performance always; code generation, assurance, hardware observation and tested claims when no file shows them) is unknown and applies. In practice every requirement applies to every new experiment.

## Gaps

These are gaps between the policy and the repository, or between the policy and what can be established today. None was closed by weakening the policy.

1. **A-record: 53 of 53 experiments unmet.** The collector reads presence as a heading for each of the question, the result, the scope and the limitations. No experiment has all four; most have none, because the READMEs describe the design (as `AGENTS.md` asks) and are not structured as a research record. The policy says what must be recorded but not where; reading it as words instead of headings would make the template of `scripts/new-experiment.py`, which mentions "question" and "refuted", pass, which the collector does not do. The form of the record needs a decision of the maintainer.
2. **A-resources: 4 unmet**: derive-rayleigh (timeout 90, `cache-lake-packages`), integer-prng and reference-realization (`exhaustive-args`), gpu-conformance (no `check.sh`). The bounds of 0.1.0 are not raised for them.
3. **A-run: 2 unmet**: binary32-real (a missing shared block, `W-block`), gpu-conformance (no `check.sh`). Among the merged class N changes, 5 are unmet by today's lint (`E-axioms-own`), a rule that did not exist when they merged.
4. **Class.** 25 of 53 experiments could not be added by this route at all, mostly because something else depends on them. Every change to an existing experiment is X (class S undefined, policy section 3.4).
5. **Facts without an establishing mechanism.** Thirteen requirements, every one except A-class, A-resources and A-record, are never met by the collector (the set `STAGE_UNKNOWN` of `acceptance/selftest.py`): they have no way to be met before a trusted run of the head (base-defined steps whose outputs the trusted side checks) and a reading of the platform's record exist (stage 4 and H1, H5). Until then the route cannot accept any change, which is the intended fail-closed behaviour and not a defect of an experiment.
6. **Applicability.** Without the run's manifests, the kinds cannot be shown absent, so the narrowing of section 6 never applies.

## H4

The null hypothesis of H4 ("every existing experiment already meets every draft requirement") is refuted: gaps are found in every experiment (A-record), in specific ones (A-resources, A-run, class), and in what can be established at all. H4's refutation condition (no gap found) did not occur. The requirements were not re-examined for vacuity for that reason; their controls are in `acceptance/controls/facts.json` and `acceptance/selftest.py`.

## H4b

The plan's criterion: refuted if one negative control is accepted, one positive control is rejected, or a control is rejected for another reason than the one it seeds. Tested by `python3 -I acceptance/selftest.py` (x86_64 Linux, Lean 4.19.0, Python 3.13), over finitely many controls:

- **The evaluator on fact documents: supported.** The 50 fact controls of `acceptance/controls/facts.json` (7 expected eligible, 43 not) were each decided with exactly the expected eligibility, map of not-met requirements, structural problems and exit status.
- **End to end, through the collector: not established.** Of the 28 repository controls, the 25 negative ones are rejected with exactly the class, classifier reason and sets of unmet and unknown requirements expected. The 3 positive ones (an ordinary new experiment, the same with every platform record good, a registration of class R) are not eligible through the collector: every fact that needs a trusted run or the platform's record is unknown. They become eligible only when the self-test sets those unknown facts met (13 for a new experiment, 4 for the registration) and the unknown kinds absent. By the letter of the criterion a rejected positive control refutes; the rejection is for facts that nothing establishes yet, not for a wrong decision, so H4b end to end is neither supported nor refuted here, and stage 4 is not unblocked by this record.

## H3

Refuted by argument, without a prototype: hosting the decision in the placement model would change types that its theorems are stated over (`acceptance/README.md`, "No reuse of the placement model"). No table was stated beside `Governance.V0.policy` and no reuse was attempted; the evaluator is a separate package.

## Output

### Merged pull requests, replayed

122 decided; eligible: 0; classes: {'N': 15, 'X': 107}

| Requirement | met | unmet | unknown | not-applicable |
|---|---|---|---|---|
| A-class | 15 | 107 | 0 | 0 |
| A-revision | 0 | 0 | 122 | 0 |
| A-checks | 0 | 0 | 122 | 0 |
| A-run | 0 | 35 | 87 | 0 |
| A-axioms | 0 | 14 | 108 | 0 |
| A-binding | 0 | 0 | 122 | 0 |
| A-observed | 0 | 0 | 122 | 0 |
| A-reproducible | 0 | 0 | 122 | 0 |
| A-oracle | 0 | 0 | 122 | 0 |
| A-generated | 0 | 28 | 94 | 0 |
| A-closure | 0 | 2 | 120 | 0 |
| A-license | 0 | 2 | 120 | 0 |
| A-existing | 0 | 98 | 24 | 0 |
| A-resources | 47 | 6 | 69 | 0 |
| A-record | 0 | 53 | 69 | 0 |
| A-environment | 0 | 0 | 122 | 0 |

### Existing experiments, each as if newly added

53 decided; eligible: 0; classes: {'N': 28, 'X': 25}

| Requirement | met | unmet | unknown | not-applicable |
|---|---|---|---|---|
| A-class | 28 | 25 | 0 | 0 |
| A-revision | 0 | 0 | 53 | 0 |
| A-checks | 0 | 0 | 53 | 0 |
| A-run | 0 | 2 | 51 | 0 |
| A-axioms | 0 | 0 | 53 | 0 |
| A-binding | 0 | 0 | 53 | 0 |
| A-observed | 0 | 0 | 53 | 0 |
| A-reproducible | 0 | 0 | 53 | 0 |
| A-oracle | 0 | 0 | 53 | 0 |
| A-generated | 0 | 0 | 53 | 0 |
| A-closure | 0 | 0 | 53 | 0 |
| A-license | 0 | 0 | 53 | 0 |
| A-existing | 0 | 0 | 53 | 0 |
| A-resources | 49 | 4 | 0 | 0 |
| A-record | 0 | 53 | 0 | 0 |
| A-environment | 0 | 0 | 53 | 0 |

### Existing experiments of class N as if newly added

28 decided; eligible: 0; classes: {'N': 28}

| Requirement | met | unmet | unknown | not-applicable |
|---|---|---|---|---|
| A-class | 28 | 0 | 0 | 0 |
| A-revision | 0 | 0 | 28 | 0 |
| A-checks | 0 | 0 | 28 | 0 |
| A-run | 0 | 0 | 28 | 0 |
| A-axioms | 0 | 0 | 28 | 0 |
| A-binding | 0 | 0 | 28 | 0 |
| A-observed | 0 | 0 | 28 | 0 |
| A-reproducible | 0 | 0 | 28 | 0 |
| A-oracle | 0 | 0 | 28 | 0 |
| A-generated | 0 | 0 | 28 | 0 |
| A-closure | 0 | 0 | 28 | 0 |
| A-license | 0 | 0 | 28 | 0 |
| A-existing | 0 | 0 | 28 | 0 |
| A-resources | 27 | 1 | 0 | 0 |
| A-record | 0 | 28 | 0 | 0 |
| A-environment | 0 | 0 | 28 | 0 |

#### Merged pull requests of class N: every unmet requirement, with its reason

- #321, N: A-record: README.md has no heading for the result, the scope, the limitations
- #309, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #308, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #305, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #299, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #297, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #296, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #294, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #292, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #291, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- #289, N: A-run: E-axioms-own: the axioms step checks the reports with its own grep or sed, not with the shared check (`python3 -I ../../scripts/check-axioms.py check --count <n; A-record: README.md has no heading for the question, the result, the scope, the limitations
- #287, N: A-run: E-axioms-own: the axioms step checks the reports with its own grep or sed, not with the shared check (`python3 -I ../../scripts/check-axioms.py check --count <n; A-record: README.md has no heading for the question, the result, the scope, the limitations
- #286, N: A-run: E-axioms-own: the axioms step checks the reports with its own grep or sed, not with the shared check (`python3 -I ../../scripts/check-axioms.py check --count <n; A-record: README.md has no heading for the question, the result, the scope, the limitations
- #282, N: A-run: E-axioms-own: the axioms step checks the reports with its own grep or sed, not with the shared check (`python3 -I ../../scripts/check-axioms.py check --count <n; A-record: README.md has no heading for the question, the result, the scope, the limitations
- #278, N: A-run: E-axioms-own: the axioms step checks the reports with its own grep or sed, not with the shared check (`python3 -I ../../scripts/check-axioms.py check --count <n; A-record: README.md has no heading for the question, the result, the scope, the limitations

#### Existing experiments: every unmet requirement, with its reason

- adaptive-predicates, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- affine-forms, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- binary-format, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- binary32-real, X (X-protected): A-run: W-block: check.sh has no line `for tool in lake python3; do`, which the others have (findings that decide nothing: W-ci-tools, W-lake-name, W-mem, W-nodecide); A-record: README.md has no heading for the question, the result, the limitations
- block-scan, X (X-protected): A-record: README.md has no heading for the question, the result, the limitations
- bounded-u32, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- chip-word, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- complex-pairs, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- contract-shrinking, X (X-units-many): A-record: README.md has no heading for the question, the result, the limitations
- contract-vacuity, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- conversions, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- crc16, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- dct-lifting, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- decimal, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- derive-rayleigh, N: A-resources: timeout-minutes is 90, not an integer from 1 to 60; cache-lake-packages is present (True); A-record: README.md has no heading for the question, the result, the scope, the limitations
- dimensioned-quantities, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- evident-kernels, X (X-protected): A-record: README.md has no heading for the question, the scope, the limitations
- exact-rational, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- exact-sum, N: A-record: README.md has no heading for the question, the result
- exp-f32, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- fixed-point, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- float-float, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- forward-dual, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- gpu-conformance, X (X-protected): A-run: no check.sh; A-resources: no check.sh, so no job; A-record: README.md has no heading for the question, the result, the scope, the limitations
- heat-grid, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- integer-prng, X (X-protected): A-resources: exhaustive-args is present (['--exhaustive']); A-record: README.md has no heading for the question, the result, the scope, the limitations
- integer-sqrt, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- ir-fuzz, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- iterative-refinement, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- limb-float, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- log-domain, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- metamorphic-relations, X (X-units-many): A-record: README.md has no heading for the question, the result, the scope, the limitations
- modular-arithmetic, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- monoid-scan, N: A-record: README.md has no heading for the result, the scope, the limitations
- ntt-convolution, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- overflow-policy, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- placement-policy, X (X-protected): A-record: no README.md
- prefix-xor, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- realization-relations, N: A-record: README.md has no heading for the result, the scope, the limitations
- reference-realization, X (X-protected): A-resources: exhaustive-args is present (['--exhaustive']); A-record: README.md has no heading for the question, the result, the scope, the limitations
- refined-values, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- refinement-api, N: A-record: README.md has no heading for the result, the scope, the limitations
- runtime-interval, N: A-record: README.md has no heading for the question, the result
- runtime-monitor, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- shape-indexed-matmul, N: A-record: README.md has no heading for the result, the scope, the limitations
- splitmix64, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- swar-byte-eq, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- tile-pattern, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- two-sum, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- vector-length, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- wave-grid, N: A-record: README.md has no heading for the question, the result, the scope, the limitations
- xoshiro128-output, X (X-protected): A-record: README.md has no heading for the question, the result, the scope, the limitations
- xoshiro128-state, X (X-protected): A-record: README.md has no heading for the question, the scope, the limitations

Not decided (collector error or structural problem): none
