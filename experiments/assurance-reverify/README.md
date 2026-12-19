# assurance-reverify: the assured-selection path re-verified on the assurance model of `main`

The question, the predictions P0.1 to P0.12, their falsification conditions and the negative
controls NC1 to NC4 were written before any code, in [PREREGISTRATION.md](PREREGISTRATION.md).
No prediction was changed after a result; there is no amendment.

## Question

The research path from a request to code of the assured selection (research branch at
`d2e097d`) was built on a snapshot (`1cf179a`) of the assurance model. When the same path is
connected, through a research adapter only, to the assurance model as it is on `main` at
`e4d2205`, which outcomes stay, which change, and is each change intended by a merged change of
the model?

Result: **supported**. Of 34 scenarios, 1 changes its outcome (F), as predicted, by the
same-range reading that #799 merged. Of the 159 theorems of the path, all but two are proved
again with the same name and text; the two that are not (`Satisfied.supporting` and
`run_supporting`) are shown false on `main` by a kernel-checked counterexample and replaced. No unexpected regression was observed on
the inputs evaluated.

## What is here

- `AssuranceReverify/Path/*.lean`, `AssuranceReverify/Computation/*.lean`: the path of
  `d2e097d` (`Evidentc/Realization/*.lean`, `std/Evident/Computation/{Realization,Quality}.lean`
  there), copied with the namespaces renamed (`Evidentc.Realization` to
  `AssuranceReverify.Path`, `Evident.Computation` to `AssuranceReverify.Computation`). After the
  inverse renaming, eight of the eleven files are byte-identical to their origin. The three that
  differ:
  - `AssuranceAdapter.lean`: `Satisfied.witness` re-proved through `Requirement.Serves`;
    `Satisfied.supporting` removed (false on `main`); `Satisfied.serving` and
    `Satisfied.wellRanged` added. The adapter still states no rule of the model;
  - `Assured.lean`: `run_supporting` replaced by `run_serving`; `run_wellRanged` added; a text
    for the reason `illFormedRange`, which the snapshot's model did not have;
  - `AssuredScenarios.lean`: the pin of F, re-pinned with the text of `main`. Every other pin is
    the one of `d2e097d`.
- `AssuranceReverify/Cases.lean`: the cases added here (P0.5 to P0.8, NC2, NC3), the reference
  `formA` (a copy of the snapshot's `holdsAllowing`, for the old column only), and the theorem
  `formA_differs`.
- `Emit.lean`, `main.rs`, `oracle.py`: copies from `experiments/assured-selection` at `d2e097d`.
  The oracle computes `7 * x // 10` itself and reads nothing of the Lean development.
- `check.sh`: the build, the axioms, the scenarios' code and records, the oracle runs and the
  negative controls.

The assurance model (`std/Evident/Verification/Assurance.lean`, `Evidentc/Claim.lean`) is not
changed. The old research branches and records are not changed.

## Reproduce

```sh
bash tests/library/check.sh
bash experiments/assurance-reverify/check.sh
```

Recorded run: Lean 4.36.0, rustc 1.97.0 (2d8144b78 2026-07-07), Python 3, Linux x86-64, with
`LEAN_NUM_THREADS=1`. Exit code 0.

## The scenarios of `d2e097d`, old outcome and outcome on `main`

"Same" means the pinned code and record text of `d2e097d` are reproduced character for character
(87 `#guard_msgs` pins and 49 `#guard` of the copied modules; 86 and 49 hold unchanged).

| Scenario | Snapshot `1cf179a` | `main` `e4d2205` | Classification |
|---|---|---|---|
| S1-A | `split` | same | unchanged |
| S1-B | `fixed`, by divisions | same | unchanged |
| S1-E, C3b | refusal | same | unchanged |
| R | `direct`, by divisions | same | unchanged |
| S2 | `split`; `direct`: no claim about this subject | same | unchanged |
| S3a, S3b | `split`; `direct`: no cover | same | unchanged |
| S4a / S4b | `split` / `direct` | same | unchanged |
| S5 | `split`; `direct`: tested | same | unchanged (the only record of `direct` is tested) |
| S6a / S6b | `split` / `direct` | same | unchanged |
| S7a / S7b / S7c | refusal / `direct` / `split` | same | unchanged |
| S8 | refusal | same | unchanged |
| C1 i / ii / iii | `split` / refusal / `impostor` | same | unchanged (iii is the residual of trust in the claim id) |
| C3c | `direct` | same | unchanged |
| C4c1 ... C4c7 | `fixed`; undetermined x3; `direct`; undetermined; refusal | same | unchanged |
| C5 (reversed lists) | same text and code | same | unchanged |
| C6 (tie, no rule) | refusal | same | unchanged |
| **F** | **`split`; `direct` excluded: "a claim that applies is tested"** | **`direct`, decided by divisions; code of `direct`** | **intended: #799, the same-range reading (rule C)** |
| L3a / L3b | refusal / `direct` | same | unchanged |
| E1, H2, L4, C4c6, C4c7 | refusal | same | unchanged |
| H1, L1, L2, L4 (refuted asked) | type errors | same errors | unchanged |
| path of `7de6e60` as carried into `d2e097d` (scenarios A to E, the negative pins; three pins of `7de6e60` itself print `subject := none, domain := none` differently) | as pinned in `d2e097d` | same | unchanged |

The new record of F lists both claims of `direct` on its evidence line ("proven over x in
[0, 65535], tested over x in [0, 613566756]"); the record does not say which of them decided (see
proposals).

Old pin of F (from `d2e097d`), the lines that differ:

```
-     (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
+     x.wrapping_mul(7u32) / 10u32
-     excluded: the claim scale.direct.realizes is required proven: a claim that applies is tested
+     admissible
- comparison: maxError: best 0, kept split
- selection: split, decided by maxError
- chosen: split
+ comparison: maxError: best 0, kept direct, split
+ comparison: divisions: best 1, kept direct
+ selection: direct, decided by divisions
+ chosen: direct
- evidence: claim scale.split.realizes about this code, asked over x in [0, 65535]: proven over x in [0, 4294967295]
+ evidence: claim scale.direct.realizes about this code, asked over x in [0, 65535]: proven over x in [0, 65535], tested over x in [0, 613566756]
```

## The six repaired counterexamples

| Input of `d2e097d` | What excludes it | On `main` |
|---|---|---|
| H1: the request supplies a generator whose printer prints the identity | type: a request names a `Generator` | pinned error raised |
| H2: a function name that splices a second function | refusal at run time (`Target.validName`) | refusal, no code |
| L1, L2: the level `refuted` or `unknown` asked | type: `Asked` | pinned errors raised |
| L4: a further requirement at `refuted` (and at `proven` with a refuted claim) | type: `Further.required : Asked`; refusal | pinned error raised; refusal |
| E1: a one-point range from a constant encoding | no encoding in a request; the bound is unprovable; with honest bounds no cover | refusal |
| C4c6: colliding measurement conditions | structural key `RunCost.key?` | undetermined, no code |

They are kept as regression tests in the copied `AssuredScenarios.lean`. None of the six
repairs depends on what changed in the model: five are types or checks of the path, and E1 rests
on `Domain.sub`, whose definition is the snapshot's.

## The added cases (P0.5 to P0.8)

One requirement: the claim of `direct`, proven, about its printed code, over `x` in
`[0, 65535]`, allowing `no-overflow`. "Snapshot" is the reference copy `formA`; NC3 checks it
against the old pins: on every scenario of `d2e097d` but F it agrees with `main` for each of the
three candidates' requirements, and on F it differs on `direct` only.

| Case | Snapshot | `main` | Classification |
|---|---|---|---|
| 24 combinations of subject (2) x range (4) x assumption (3) | satisfied: own subject, covering range, no or allowed assumption (2), and own subject, range not well-formed, no or allowed assumption (2) | satisfied: the first 2 only; the other 2 refused `illFormedRange` | intended: #799, well-formed ranges |
| W1: proven and tested over the asked range | refused | refused (`level tested`) | unchanged; NC2 |
| W2 (F's pair): proven over asked, tested over wider | refused | satisfied | intended: #799, rule C |
| W3: proven over wider, tested over asked | refused | satisfied | intended: #799, rule C |
| W4: proven over asked, proven under a not-allowed assumption over wider | refused | satisfied | intended: #799, rule C |
| W5: refuted over an overlapping range | refused | refused | unchanged |
| W6: refuted over a disjoint range | satisfied | satisfied | unchanged |
| W7: a second proven record over the asked range written with a duplicate constraint | satisfied | refused (`illFormedRange` only) | intended: #799, well-formed ranges |
| W8, W2r: W1 and W2 reversed | as W1, W2 | as W1, W2, same reasons | order does not matter |
| W9: proven over wider, refuted over overlapping | refused | refused | unchanged |
| I1: W1 with an inventory of 2 | — | refused | |
| I2: the tested record of W1 deleted, inventory still 2 | — | refused: "2 stated, 1 at hand" | |
| I3: the same deletion, no inventory | — | satisfied | the omission is not seen without an inventory |

Every verdict is the one predicted. The full text of the 34 rows is pinned at the end of
`Cases.lean`.

## Results by prediction

| | Result | Evidence |
|---|---|---|
| P0.1 existing scenarios | supported | 86 of 87 pins and 49 of 49 guards of `d2e097d` hold unchanged (evaluated) |
| P0.2 F | supported | pin of F; `check.sh` step "F prints the code of direct" (evaluated) |
| P0.3 six counterexamples | supported | pinned errors and guards (evaluated) |
| P0.4 theorems | supported | 159 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only (proved). Every theorem name of the path's inventory at `d2e097d` is present but `Satisfied.supporting` and `run_supporting`; `formA_differs` proves that their statement fails on `main` |
| P0.5 combinations | supported | `Cases.lean` (evaluated, 24 inputs) |
| P0.6 pairs, P0.8 refutations | supported | `Cases.lean` (evaluated, 10 inputs), S6a, S6b, L4 |
| P0.7 missing entries | supported | I1 to I3, S7a to S7c (evaluated) |
| P0.9 candidate and code | supported | `run_code`, `run_planned_candidate`, `run_evidence` (proved); pins (evaluated) |
| P0.10 ties and order | supported | `run_perm` (proved); C5, C6, W8, W2r (evaluated) |
| P0.11 reference computation | supported | measured: S1-A exact on 1048584 inputs (every `x < 2^20` and 8 boundary values); C1 i and iii exact on every `x < 65536`; 17 scenarios within 2 on every `x < 65536`, largest difference 1 (two scenarios) and 0 elsewhere; F among them. NC1 rejected (`scale(10) = 8, the model gives 7`) |
| P0.12 open realization and quality work | supported, for the copy | no difference comes from the copy of `Realization`, `Quality`, `Plan`, `Select`, which are byte-identical to `d2e097d` |

A theorem whose text is unchanged is not a theorem whose meaning is unchanged: `run_satisfied`,
`unmet_eq_nil_iff` and `satisfied_of_unmet_nil` state `SatisfiedAllowing`, whose definition on
`main` is the same-range reading. They hold, and they say less than on the snapshot about claims
over other ranges. Only the two statements that quantified over every supporting claim broke.

## Counterexamples found

1. The snapshot's `Satisfied.supporting` and `run_supporting` ("every claim that supports the
   requirement reaches the level and carries only allowed assumptions") are false on `main`.
   Minimal reproduction (`Cases.formA_differs`, kernel-checked): a requirement `c`, proven, about
   `s`, over `x` in `[0, 1]`; claims `c` about `s`, proven over `[0, 1]` and tested over
   `[0, 2]`. The requirement is satisfied with nothing allowed, and the tested claim supports it.
   This is the intended reading of #799, not a defect of the model. Fix in the adapter:
   `Satisfied.serving` / `run_serving`, which state it for the witness and every claim over the
   witness's range.
2. No other counterexample: no input gave code where the snapshot refused except those that the
   merged changes intend (F, W2, W3, W4), and the snapshot accepted two inputs that `main`
   refuses (W7 and the 2 cases of the grid with a range that is not well-formed).

## Proposals for the product (not made here)

- **A witness of the serving range.** Under rule C the verdict depends on which range served,
  and the model returns only a Boolean and the reasons of a refusal. A function returning the
  serving claim (or range), with a soundness theorem, would let a record name the claim that
  decided and the records set aside (F now lists a tested claim on its evidence line). The
  adapter could compute it from `Requirement.serves`, but a choice among several serving claims
  is a rule that belongs to the model.
- **The claim behind `illFormedRange`.** The reason does not say which range is not
  well-formed (the requirement's or which claim's).
- **A stricter reading, if a consumer needs one.** "No weaker supporting record over any
  covering range" (form A) is no longer available from the model. Whether a profile may ask for
  it is a decision for the maintainer; nothing here needs it.
- **Meaning changes behind unchanged statements.** A change of a definition of the model
  changes downstream theorems without changing their text. A consumer can pin the reading it
  relies on with a characterizing statement (as `formA_differs` does here); the model could
  offer such statements for each reading it changes.

## The open realization and quality pull requests

The realization plans and the quality selection used here are the copies of `d2e097d` (from the
heads `1530ab4` and `dae1500` of that time). Their open pull requests have moved on (heads
`95aabb4` and `2a94053`, with large changes to `Plan.lean`, `Select.lean`, `Quality.lean` and
`Realization.lean`). Where they would change a verdict, if merged as they are now, was not
evaluated: the lines of a record that come from them (the comparison, the selection, the
reasons of fit) and the scenarios that test the selection (C4c1 to C4c7, C5, C6, S1-B) would
need the same re-verification. The assurance verdicts above do not go through them.

## Limits

- Outcomes of scenarios and cases are evaluated on the listed inputs, not checked by the kernel
  (`run` sorts with `List.mergeSort`). The statements for every request are the theorems.
- The old column of the added cases comes from the reference copy `formA`, not from a build of
  the snapshot; NC3 ties it to the old pins on the 34 scenarios only. NC3 is a weak control: it rebuilds the
  requirement by hand (variable `x`, `bounds.headD`, the three candidates' code) instead of
  calling `Candidate.requirement`, and on most scenarios form A and `main` agree trivially, so
  it discriminates mainly on F.
- The runs against the oracle are finite: they test the printed code on the inputs run.
- The pins carried from `d2e097d` name rustc 1.97.1; this run used rustc 1.97.0
  (`out/rustc-version.txt`).
- The trust list of `d2e097d` (what a claim says, the claim id, the printer, the inventory, the
  issuer's reading of a range, the target assumptions, the measurement records) is unchanged.
- No unit is added under `governance/units/`: where this result goes is the maintainer's
  proposal to make, so `governance/check.sh` is expected to fail for this directory until one
  is added.
