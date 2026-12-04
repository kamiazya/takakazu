# Experiment acceptance: replay of the change classifier

Run on 2026-12-04 with `scripts/classify-change.py` of policy version 0.1.0 ([policy](experiment-acceptance-policy.md), section 3), for hypothesis H2 of the [plan](experiment-acceptance-plan.md). It is a dated record and is not updated as the repository changes. The sections above "Rerun under version 0.2.0" are the record of version 0.1.0; that section records the same replay with the classifier of version 0.2.0.

## Method

- **Set.** Every merged pull request that the API listed at the time of the run: 122, numbers 2 to 321, merged between 2026-11-29 and 2026-12-04, each by the merge commit that the API records for it. 119 of these commits are on `main`, whose first-parent history at the time ran from its root `0cd14d7` to `8b5cfb5` (126 commits). The recorded merge commits of numbers 2, 4 and 6 (`21a068d`, `358d8ff`, `36d668f`) are not on `main`, which holds commits of the same titles instead (`157d8f4`, `7187e20`, `51476a4`); the recorded ones were classified, and the ones on `main` get the same class and reason. The root and three early commits of `main` belong to no pull request and are not in the set. The 5 pull requests open at that time are reported apart.
- **Hand label first.** Each pull request was labelled N, S, R or X by hand from its title and its list of changed files with statuses, with the class definitions of the policy and the list of protected experiments in hand, and without the content of `governance/units.json`. The labels, with the commits and the classifier's results, are in `scripts/classify-change-replay-labels.json`. That the labels were written before the classifier was run on any of them is the author's statement; nothing in the repository can verify the order.
- **Then the classifier.** For a merged pull request, `python3 -I scripts/classify-change.py <merge commit>^ <merge commit>`; for an open one, the tip of `main` (`09776bb`) and the head.
- **Rerun.** After a review the classifier became stricter (several merge bases, replace references, the format and mode of the registry, characters and numbers in a unit, required experiments computed from the base), and the whole replay was run again. No class changed. One reason changed: number 268 is now `X-protected` instead of `X-existing`, because one of the two experiments it edits is required by another. The numbers below are those of the rerun.
- **Rule.** A change that the hand label puts in X and the classifier in N, S or R refutes H2 for this version. The classifier is not tuned to remove a mismatch.

Limits of the method. The labeller is the author of the classifier, so the two are not independent. The file lists were seen while the rules were being designed. The set holds no adversarial change: every pull request in it was made in good faith, so the replay says what the classifier does to ordinary work, and nothing about a change built to be misclassified; that is the subject of the controls (`--self-test`) and of the next stage.

## Result

Merged pull requests (122):

| Hand label | Classifier N | Classifier S | Classifier R | Classifier X |
|---|---|---|---|---|
| N (19) | 15 | 0 | 0 | 4 |
| S (0) | 0 | 0 | 0 | 0 |
| R (0) | 0 | 0 | 0 | 0 |
| X (103) | 0 | 0 | 0 | 103 |

Open pull requests (5): hand N 1, classifier N 1 (number 322); hand X 4, classifier X 4 (numbers 301, 307, 310, 326).

**No change labelled X by hand was classified N, S or R.** The first refutation condition of H2 did not occur in this set.

**Proportion sent to X.**

| Set | X | of | Proportion |
|---|---|---|---|
| All merged pull requests | 107 | 122 | 88% |
| The last 40 merged | 25 | 40 | 63% |
| Merged since the registry `governance/units.json` exists (after number 269) | 20 | 35 | 57% |
| Of those, the ones that add one experiment and its registration | 4 | 19 | 21% |

The reason of each X among the merged ones (the first rule that fired, in the order of the policy; most changes fire several):

| Reason | Count | Pull requests |
|---|---|---|
| `X-path-workflow` | 20 | 7, 8, 14, 18, 23, 28, 29, 36, 38, 48, 50, 62, 260, 269, 273, 275, 277, 290, 293, 295 |
| `X-path-scripts` | 17 | 33, 53, 106, 115, 116, 118, 120, 122, 123, 124, 125, 128, 187, 251, 279, 281, 298 |
| `X-path-core` | 17 | 42, 45, 63, 99, 103, 108, 111, 113, 121, 126, 130, 134, 135, 137, 246, 248, 249 |
| `X-protected` | 18 | 2, 4, 6, 11, 12, 65, 102, 139, 140, 252, 261, 262, 267, 268, 270, 272, 280, 284 |
| `X-path-crates` | 13 | 35, 64, 66, 68, 69, 89, 90, 100, 105, 109, 138, 250, 288 |
| `X-path-other` | 9 | 9, 21, 55, 87, 96, 254, 276, 300, 306 |
| `X-renamed` | 4 | 20, 26, 40, 98 |
| `X-units-many` | 3 | 285, 303, 304 |
| `X-new-unregistered` | 3 | 263, 264, 265 |
| `X-removed` | 2 | 51, 88 |
| `X-path-governance` | 1 | 283 |

Class N (15): 278, 282, 286, 287, 289, 291, 292, 294, 296, 297, 299, 305, 308, 309, 321.

## Mismatches

Four, all from N by hand to X by the classifier. None was resolved by changing the classifier.

- **285, 303, 304** (the binary-format, metamorphic-relations and contract-shrinking experiments): `X-units-many`. Each inserts two units, the package unit and a unit of a set of modules of the same new experiment. The hand label could not see this, because it did not read the registry. The policy allows exactly one inserted unit, so the classifier is right by the policy and the hand label was wrong. Under this version such a change would register the package with the experiment and the module unit by a later change of class R. Whether class N should allow the module units of the new experiment in the same change is a question for the maintainer, not a correction of the classifier.
- **284** (the reference-realization experiment): `X-protected`. It added that experiment, which today's policy lists as protected because its check reads `crates/` and another experiment. At the time of the change the directory did not exist, and a policy of that date would not have listed it. The mismatch comes from replaying today's list over history. It also shows a limit that is real: nothing in the classifier's input says that a new experiment reads outside its directory. That is requirement A-closure, not the class.

Other observations:

- 263, 264 and 265 add one experiment and nothing else, before the registry existed. They are X by `X-new-unregistered`, as labelled.
- No past change has class R; that class is exercised by the controls only.
- No past change was labelled S. The two nearest to what S was meant for are X: 268 edits two existing experiments, one of them required by another, and the open 307 edits a protected one.
- No past change has `X-existing` as its reason: every edit of an existing experiment in the set also touched a protected experiment or a path outside `experiments/`.

## H2 after this replay

- "The classifier puts into N, S or R a change that the hand label puts into X": not observed in 127 changes.
- "S cannot be defined without deciding T3": this holds for version 0.1.0 on the classifier's input (policy, section 3.4). For class S, H2 is refuted in this version, and S is not defined. For N, R and X it is not refuted by this replay.

This is a replay over finitely many past changes. It is not evidence that no change can be misclassified.

## Scope of this record

On the date of the run the policy is report-only, the requirements of its section 5 have no evaluator, and the classifier is run by hand and referenced by no workflow or `check.sh`. The replay therefore concerns the class alone: a class N here is not a decision that the change was eligible.

## Repeating it

```bash
python3 -I scripts/classify-change.py --self-test
git log --first-parent --format=%H 0cd14d7..8b5cfb5 | while read -r commit; do
  python3 -I scripts/classify-change.py "$commit^" "$commit" |
    python3 -I -c 'import json, sys; r = json.load(sys.stdin); print(r["head"][:7], r["class"], r["reason"]["rule"])'
done
```

The loop classifies the 125 commits of `main` after its root: the 119 merge commits of the set, the three commits that stand for numbers 2, 4 and 6, and three commits of no pull request (`272924c`, `c9fbfbb`, `a3cfff5`, all X). It prints 15 N and 110 X.

## Rerun under version 0.2.0

Run on 2026-12-04 with `scripts/classify-change.py` of policy version 0.2.0, over the same 127 changes, with the same bases and heads and the same hand labels (not changed). Version 0.2.0 differs from 0.1.0 in one rule: class N may insert module units of the new experiment beside its package unit (policy, section 3.3, and section 9, "Versions"). The results are the fields `classifier_0_2_0` and `reason_0_2_0` of `scripts/classify-change-replay-labels.json`.

Merged pull requests (122):

| Hand label | Classifier N | Classifier S | Classifier R | Classifier X |
|---|---|---|---|---|
| N (19) | 18 | 0 | 0 | 1 |
| S (0) | 0 | 0 | 0 | 0 |
| R (0) | 0 | 0 | 0 | 0 |
| X (103) | 0 | 0 | 0 | 103 |

Open pull requests (5): unchanged (hand N 1, classifier N 1; hand X 4, classifier X 4).

- **Changed: three, 285, 303 and 304**, from `X-units-many` to N (`N-new-experiment`). Each inserts the package unit and one module unit of its new experiment (`binary-format/model`, `metamorphic-relations/relation`, `contract-shrinking/core`), which version 0.2.0 allows; no other rule fires on them.
- **Unchanged: every other change**, with the same class and the same reason. No change labelled X by hand is classified N, S or R.
- **Mismatches: one**, 284 (`X-protected`), for the reason given above.
- **Proportion sent to X.** Each count of X in the table "Proportion sent to X" of version 0.1.0 falls by three, because the three changes are in every set it counts: 104 of 122 merged pull requests (85%), 22 of the last 40 (55%), 17 of the 35 merged since the registry exists (49%), and 1 of the 19 of those that add one experiment and its registration (5%).
- **The loop of "Repeating it"** prints 18 N and 107 X with this classifier.

This rerun says what version 0.2.0 does to the same past changes. The three that change were known before the rule was changed, so they do not test it independently; the rule's controls are the fixtures of `--self-test` (module units of the new experiment, positive; a module unit of another experiment, a second package unit, a module unit without its package unit, a malformed or duplicated module unit, two units in class R, negative).
