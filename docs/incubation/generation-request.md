# Incubation record: generation request

This is the incubation record of one feature, under [Incubation](../placement-policy.md#incubation)
of placement policy version 7. It is added by the pull request that places the feature's one
unit, `generation-request/check`, and kept afterwards. A later change is made by a pull request
with an independent review, as the policy says.

The feature is a generation request that a consumer of the library writes about its own
generator, as plain Lean data, and a check of that request against the Lean environment and a
file tree: which files are generated and which exports each has, where each export comes from
(a Lean definition that the generator lowers, or contract glue for a named contract), its role
(`api` or test-only), which contract-glue items enforce its precondition (`enforcedBy`), and
which files are written by hand, with the hand-written files derivable as the complement of the
generated ones. It was developed at its destination path, `Evidentc/GenerationRequest.lean`, on
the branch `research/generation-request` with the draft pull request #841, and tried there by
code outside the module in `research/generation-request/`. That is route 3.

## Units, in placement order

| # | Unit | Destination | Owner | Modules | Responsibility (one sentence) | Depends on | Placed by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `generation-request/check` | `evidentc-core` | `Evidentc.GenerationRequest` | `Evidentc.GenerationRequest` | Checking a user-written generation request (generated files and their exports, each export's source, role and enforcing contract glue, and the hand-written files) against the Lean environment and a file tree, reporting every violation and rejecting the whole request, and deriving the hand-written files as the complement of the generated ones. | Lean core | the pull request that adds this file |

The feature has one unit: it has one module, in `Evidentc`, and no part in `Evident`.

## Trial 1: `research/generation-request`

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `b86329645b59d18bdee8c31c52e6043b386dc925`, the trial commit: the module, its axiom shard and the trial directory, on the base `f6cc8eb9998a114293828d98643cbb09abeb73a5`. Its only child on the branch, `b54f31d8de53004ecceec41066d7f8e6a3dafb7b`, changes the trial's `README.md` only (it records the trial commit, the draft pull request and the review). `b863296` amends `fb39baa70971837857b317c97b9e54a868ead2a4`, the commit the review read, in documentation only: the module's documentation (two paragraphs and two docstrings, no code, statement or proof) and the trial's README. |
| Kept reachable by | draft pull request #841 (branch `research/generation-request`, base `main`), whose head is `b54f31d`; `b863296` is its parent. There is no tag. `fb39baa` is not an ancestor of that head, and it was never pushed: the review's reading of it is checked by the review of the placing pull request, which compared `fb39baa` with `b863296` locally and found documentation changes only. |
| Path | `research/generation-request/` (`Trial.lean`, `mutants.sh`, `PREDICTION.md`, `PREDICTION-2.md`, `README.md`, and the Lake files of the trial package) |
| Result at that commit | `Evidentc/GenerationRequest.lean`, blob `6cf42bf41ed78e03309f29bbf5464ab22e77e0cc` (the same at `b54f31d`), and `tests/library/axioms/Evidentc.GenerationRequest.txt`, blob `35e4b44c0c05610ee5e03b15a3bb198816b5af46` (the same at `fb39baa`, `b863296` and `b54f31d`). The root module `Evidentc.lean` does not import the module; the library's globs build it. |

### Results

**Question** (preregistered in `PREDICTION.md` and, after an independent review of the first
run, `PREDICTION-2.md`, whose sha256 and recorded times are in the trial's README). Does code
outside the module, writing a request with the shape of a downstream generated crate, get back
from `checkInEnv` exactly `[]` for a correct request and exactly the predicted list of
violations for each negative control; and does the main theorem `check_eq_nil_iff` depend on
the clauses of `check`, so that deleting a clause breaks it?

**Verdict: as predicted for run 2** (the module as placed), with one prediction of run 1
refuted in part (below). The README's results were obtained on the working tree before the
trial commit existed; see [Reproduction](#reproduction) for the runs bound to a commit.

| Prediction (run 2, `PREDICTION-2.md`) | Outcome | Status |
| --- | --- | --- |
| Q1 module: `lake build Evidentc.GenerationRequest` succeeds; every `#guard` holds; the `#eval` of `exportable` accepts `check` and rejects a theorem, a recursor, a public matcher, `casesOn`, `noConfusion`, `noConfusionType`, a constructor, an inductive type and a private definition; every theorem on `propext`, `Classical.choice`, `Quot.sound` at most | as predicted: 18 `#guard`s hold, the `#eval` holds | tested: compiled evaluation on these inputs only; the axioms are Lean's report |
| Q2 trial: the fixture (15 generated and 17 hand-written files in a tree of 32, nine exports, seven of them also in a shader file, contract glue `seed_buffer` enforcing `mix_step`, one test-only item) gives `[]`; N1 to N18 each give exactly the stated list, order included | as predicted | tested: the nineteen requests of `Trial.lean`, each through `checkInEnv` in the trial's environment |
| Q3 mutation: M0 (no mutation) elaborates and the trial passes; M1 (the `unowned` clause deleted) and M2 (`missingEnforcers r` replaced by `[]`) each fail first in `check_eq_nil_iff`, and fail the trial at exactly N5 and N6 (M1) and N7 (M2) | as predicted | tested: two mutants and one control |
| Q4 library suite and lint: `tests/library/check.sh --update` changes only this module's shard, which lists 21 theorems (the nine declared with `theorem` and the twelve field projections of `Valid`) on standard axioms only; `tests/library/check.sh` and `scripts/lint-experiments.py --strict` pass | as predicted (2043 theorems at the trial's base) | proven (Lean kernel, axioms as reported) for the 21 theorems; the rest executed |

The controls: N1 a name exported twice by one file; N2 an unknown declaration; N3 a generated
file missing from the tree; N4 a path of both owners; N5 an unowned file; N6 two files at one
path; N7 the contract-glue export dropped; N8 glue with an unknown contract; N9 a hand-written
file missing from the tree; N10 to N14 an export lowered from a theorem, a matcher, a recursor,
a private definition and an `opaque` constant; N15 a test-only enforcer of an `api` export;
N16 a glue name in two files; N17 glue enforcing itself; N18 a hand-written file listed twice.

**Negative results.**

1. Run 1's prediction P4 was refuted in part: it said the axiom shard lists the six theorems
   of that version; it listed 14, because Lean declares a projection of each field of the
   `Prop`-valued structure `Valid` as a theorem. Every axiom was standard.
2. The independent review of run 1 found counterexamples that the first version accepted: a
   theorem, a matcher (`*.match_1`) and `Nat.rec` as exported declarations (existence was
   tested with `Environment.contains`); a test-only item enforcing an `api` item (`Role` was
   read by no check); a contract-glue name used in two files, while enforcers resolve over the
   whole request; contract glue enforcing itself; a hand-written path listed twice. The module
   was changed to reject each (`exportable`, `testOnlyEnforcer`, `duplicateGlue`,
   `selfEnforcer`, `duplicateHand`), and N10 to N18 were preregistered for them in
   `PREDICTION-2.md`.
3. After `PREDICTION-2.md` was recorded, the first compile of the changed module stopped with
   parse errors at five `#guard` examples; they were rewritten with two helper definitions for
   the same requests and the same expected lists, before the module first built and before the
   trial or `mutants.sh` ran (README, "This trial").
4. Among enforcer cycles only the self-loop is rejected: `g` enforced by `h` and `h` by `g` is
   accepted. No control of the trial builds such a cycle.
5. Paths are compared as strings, without normalisation. A spelling that differs between the
   request and the tree is rejected (a missing and an unowned file), never accepted; the
   module's own example shows it for `./gen.rs`, and no control of the trial does.

**What the trial did not show** (README, "What the trial does not show"): that `exportable` is
the right notion of a declaration a generator may lower; that a generated file contains the
items its request states; that an `enforcedBy` link is right; that a generator consumes a
request (none does at the trial commit). What the documentation says `exportable` does for a
`partial def`, an `@[extern]` `opaque`, a `def` with `@[implemented_by]` or `@[extern]`, a
definition by well-founded recursion, an instance, a structure projection and a contract
written as an inductive `Prop` was observed by the author in a scratch run outside the trial
directory, and is not part of the committed checks. A run against a real downstream tree is not
part of this record.

### Reproduction

From a clean checkout of `b86329645b59d18bdee8c31c52e6043b386dc925` (or of `b54f31d`, which
changes only the README):

```sh
(cd research/generation-request && lake build && bash mutants.sh)
bash tests/library/check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain`, `std/lean-toolchain` and
  `research/generation-request/lean-toolchain`.
- **Lake packages:** `research/generation-request/lake-manifest.json` (the path packages
  `evidentc` at the repository root and `evident`), with `lake-manifest.json` and
  `std/lake-manifest.json`; no mathlib and no git dependency.
- **Other tools:** Python 3, which `mutants.sh` calls with `-I` to make the mutants. No Rust and
  no `Cargo.lock`.

Runs bound to a commit:

- CI of #841 at `b54f31d` (on its merge into the base of that time) passed the job
  [library](https://github.com/kamiazya/takakazu/actions/runs/50618970881/job/156192117364),
  which builds the module with every `#guard` and the `#eval` and compares its axiom shard. CI
  does not run `research/generation-request/`, which is not an experiment.
- The independent reviewer ran the trial's `lake build`, `mutants.sh` and
  `tests/library/check.sh` at `fb39baa` on a clean tree (below); `b863296` differs from it in
  documentation only.
- For the placing pull request, the trial was run again at `b54f31d` (the module and the trial
  directory as at `b863296`) on a clean tree, x86_64 Linux, Lean v4.36.0:
  `(cd research/generation-request && lake build && bash mutants.sh)`, both exit 0. `Trial`
  was built and reported the fixture and N1 to N18, with no case failing; `mutants.sh` reported
  M0 passing, M1 killed by the proof (first error in `check_eq_nil_iff`) and failing the trial at
  exactly N5 and N6, M2 killed by the proof and failing at exactly N7. No log of this run is
  committed, and the library suite was not run again there (the job above covers it).

### Independent review

[Review comment on #841](https://github.com/kamiazya/takakazu/pull/841#issuecomment-7885782201),
by a reviewer that did not write the module or the trial, in two rounds, both at
`fb39baa70971837857b317c97b9e54a868ead2a4`; the comment names the trial commit `b863296` as the
commit at which round 1's findings are resolved. Finding: round 1 acceptable after fixes, no
blockers (the five findings of negative result 2 and the missing README rows); round 2
acceptable, no blockers, every round 1 counterexample rejected. Three items were then fixed by
the author in the amended commit `b863296`, in documentation and the commit message only, and
the comment says that the reviewer has not re-read that commit. The reviewer ran the module's
build, the trial's build (N1 to N18 as predicted), `mutants.sh` (M0, M1, M2 as predicted),
`tests/library/check.sh` (2043 theorems) and the experiments lint, and recomputed the sha256 of
both prediction files. Not verified by the reviewer: that `PREDICTION-2.md` was written before
any compile (only file times were seen), and the hash of the earlier prototype's
pre-registration, whose original is not published.

### Mapping

See [Mapping of unit 1](#mapping-of-unit-1). The module file of the trial commit is the file
placed with two passages of its module documentation changed and two wordings corrected
([The documentation of `GenerationRequest`](#the-documentation-of-generationrequest)).

### Licence and provenance

See [Licence and provenance of unit 1](#licence-and-provenance-of-unit-1). The files of
`research/generation-request/` carry no SPDX line and are under the repository licence. None of
them is placed.

## Trial 2: `research/per-target-exports` (change to unit 1)

This trial is of a change to the placed unit `generation-request/check`: exports are identified
per output target. Under [Updating a placed unit](../placement-policy.md#updating-a-placed-unit)
the change is not an update: it changes the result of `check` for requests with several output
targets that were accepted before, which retires the earlier `check_eq_nil_iff` for those inputs.
The change to the unit's file is therefore a change to the policy, approved by the maintainer on
its own, and is made by the pull request that adds this section, together with the code.

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `0ed9332354f7c2a7ceb755c96171a56529df356a`, the trial commit: the module, its axiom shard and the trial directory, on `main` at `ffff998ced64671ad689bcaca2f32cf1d352cb73`. Its descendants on the branch change the trial directory only: `29427bb04ee27becd94826a3564a1c68f74e48ac` its `README.md`, and `f6dfae3be072d71d39b7e74d6e63772367074da8` its `lakefile.toml` (one library per module, in the form the placement collector reads). |
| Kept reachable by | draft pull request #857 (branch `research/per-target-exports`, base `main`), whose head is `f6dfae3` |
| Path | `research/per-target-exports/` (`PerTarget.lean`, `Earlier.lean`, `Compat.lean`, `mutants.sh`, `PREDICTION.md`, `PREDICTION-2.md`, `PREDICTION-3.md`, `README.md`, and the Lake files of the trial package) |
| Result at that commit | `Evidentc/GenerationRequest.lean`, blob `9d3d2349e4df1409cb05b0652e9643f498621a75`, and `tests/library/axioms/Evidentc.GenerationRequest.txt`, blob `d34b2042ac700acee158ad40d0514210bcd182cd`; both the same at `29427bb` and `f6dfae3` |

### Results

Preregistered in `PREDICTION.md`, `PREDICTION-2.md` and `PREDICTION-3.md` (hashes and times in the
trial's README), each before the change it predicts. On x86_64 Linux, Lean v4.36.0:

- `PerTarget.lean`: a neutral two-target fixture; 5 accepted cases (L2, a recorded limit, among
  them) and negative controls N1 to N12, each giving exactly the predicted list.
- `Earlier.lean`: the 19 requests of trial 1, the same lists, with one mechanical change (N16
  names the target).
- `Compat.lean`: a request whose files all have one target gives `[]` exactly when trial 1's
  `Valid` holds (proven, standard axioms).
- `mutants.sh`: four mutants, each killed by a proof and by the trial at exactly the predicted
  cases, with an unmutated control.
- `tests/library/check.sh`: exit 0, 2279 theorems; only this module's shard changed.

**Negative results.** The first prediction that mutant M2 would survive the proofs was refuted
(`boundGlue_sameTarget` kills it); the first axiom-shard prediction was refuted in part (three
projections of `Valid` changed from no axiom to the standard three). The first independent review
found that an enforcer name could bind glue in two other targets at once and be accepted; the
change rejects it (`ambiguousEnforcer`, N11), and rejects glue of one contract in two other
targets on purpose (N12).

### Reproduction

At `0ed9332`: `lake build && bash tests/library/check.sh`, then
`cd research/per-target-exports && lake build && bash mutants.sh`.

### Independent review

https://github.com/kamiazya/takakazu/pull/857#issuecomment-7899277707 (accept, after one round of
fixes; the last round, documentation and case N12, was not re-reviewed). The reviewer read the
code and the logs of the builds and runs; it did not run the builds itself.

### Mapping

The axiom shard at the trial commit is placed unchanged. The module at the trial commit is placed
with one paragraph of its module documentation rewritten, to state what a request states and what
the check does not show (output target, execution, dependency, data flow and enforcement kept
apart; the identity of a contract kept apart from the identity of the glue that enforces it). No
declaration, statement, proof or example changed.

### Licence and provenance

As for trial 1: written in this repository by the author `Claude`, an AI coding agent, under the
repository licence; no third-party code. None of the trial directory is proposed for placement.

## The documentation of `GenerationRequest`

The file placed is the trial blob `6cf42bf41ed7` with two passages of its module documentation
changed, to state two design decisions of the author, and, after the placing pull request's
review, two wordings corrected: the docstring of `exportable` says "a declaration the request may
export" instead of "a declaration a generator may lower", and the module documentation says that
a `partial def`'s Lean body is not its value in the environment instead of "its value is the
compiled implementation only". The file placed is blob `b0cf3847b471ea72173763fd7bf7a50acc10b922`.
No declaration, statement or proof changed, and the axiom shard is the trial's blob
`35e4b44c0c05`.

- **A `def` with `@[implemented_by]` or `@[extern]`.** The trial's text said that such a `def`
  "is accepted: a generator lowers that value, not the compiled implementation". It now says
  that such a `def` keeps its Lean body, that at this stage the declaration check accepts it
  because it has that body, and that how a generator realizes such a definition (from its Lean
  body, or otherwise) is a separate responsibility, the generator's, which the module does not
  decide or check. What `exportable` accepts is unchanged.
- **Cycles among enforcers.** After the trial's sentence that a longer cycle among contract-glue
  items is accepted, the text now says that only self-reference is rejected for now, and that
  whether longer cycles are rejected, and whether `enforcedBy` is derived from the contracts
  instead of stated, are a separate design question, not decided here. What `check` rejects is
  unchanged.

## Mapping of unit 1

Unit 1 is the module `Evidentc.GenerationRequest`, the file `Evidentc/GenerationRequest.lean`.
Every declaration has the same full name and the same statement as at `b863296`. Its theorems,
as the library suite reports them (`tests/library/axioms/Evidentc.GenerationRequest.txt`, the
same blob as at `b863296`), are 21: the nine declared with `theorem`, which the unit names, and
the twelve field projections of the `Prop`-valued structure `Valid`, which Lean declares as
theorems and which are not declared with `theorem` in the file. "Named by the trial" means named
in `Trial.lean` or `mutants.sh`.

| Theorem placed (in `Evidentc.GenerationRequest`) | Trial declaration (`b863296`) | Statement | Named by the trial |
| --- | --- | --- | --- |
| `check_eq_nil_iff` | the same name | same | by `mutants.sh` only: M1 and M2 must fail first inside its proof, and do; `Trial.lean` does not name it |
| `dups_eq_nil_iff`, `missingEnforcers_eq_nil_iff`, `testOnlyEnforcers_eq_nil_iff`, `selfEnforcers_eq_nil_iff` | the same names | same | no; used inside the proof of `check_eq_nil_iff`, and M2 breaks the use of `missingEnforcers_eq_nil_iff` there |
| `checkEnv_eq_nil_iff` | the same name | same | no |
| `handWrittenOf_partition`, `handWrittenOf_disjoint`, `check_derived` | the same names | same | no (the trial evaluates `handWrittenOf` on its fixture, `#guard handWrittenOf tree good = hand`, but names none of these) |
| `Valid.pathsNodup`, `handNodup`, `namesNodup`, `glueNodup`, `declsExportable`, `generatedPresent`, `disjoint`, `covered`, `handPresent`, `enforced`, `apiEnforcedByApi`, `notSelfEnforced` (field projections) | the same names | same | no |

The definitions that the trial's code names are `GenerationRequest`, `File`, `Export`, `Role`
(`api`, `testOnly`), `Source` (`decl`, `contractGlue`), the constructors of `Error`, `paths`,
`handWrittenOf` and `checkInEnv`, through which `checkEnv`, `check`, `exportable` and the
clause functions run on every request of the trial. The other definitions (`Source.name`,
`Source.isGlue`, `exports`, `decls`, `glueNames`, `apiGlueNames`, `dups`, `Error.isOwnership`,
`missingEnforcers`, `testOnlyEnforcers`, `selfEnforcers`, `Valid`) are the same and are reached
by the trial's code only inside those functions or not at all (`Error.isOwnership`, `Valid`).

**Not incubated by the trial.**

- the theorems other than `check_eq_nil_iff`: no trial code states anything with them;
- what `exportable` does for a `partial def`, an `@[extern]` `opaque`, a `def` with
  `@[implemented_by]` or `@[extern]`, a definition by well-founded recursion, an instance, a
  structure projection and a contract written as an inductive `Prop`: observed by the author in
  a scratch run outside the trial, not by trial code;
- a cycle of two or more contract-glue items, and a path spelt differently in the request and
  the tree: no control of the trial builds one (the module's own examples cover the second);
- a generator that reads a request, and a real downstream tree.

These are placed with the module; the theorems above other than `check_eq_nil_iff` are not
incubated by a trial.

**What the trial tried that is not placed, and why.**

| Tried | Not placed because |
| --- | --- |
| `research/generation-request/Trial.lean` (the fixture, the `Demo` declarations, N1 to N18 and the helper `expect`) | Code that uses the result in a trial; the policy does not place it. |
| `research/generation-request/mutants.sh` (M0, M1, M2) | The trial's mutation check, which reads the module from the trial's path and compiles scratch copies; it is part of the trial, not of the result. The policy does not place it. |
| `research/generation-request/PREDICTION.md`, `PREDICTION-2.md`, `README.md` | The trial's preregistrations and record; this record cites them at the trial commit. |
| `research/generation-request/lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The trial's Lake package, which requires the repository root by path. |
| The earlier prototype's `Request.exportsOf` (exports of one target and role) and the fields `File.target` and `File.handRegion` (README, "Mapping to the earlier prototype") | Removed before the trial: `check` read none of them, and `target` would have needed an import of the backend modules. |

## Licence and provenance of unit 1

| | |
| --- | --- |
| Licence of the placed file | no SPDX line; under the repository licence, `AGPL-3.0-only` with the takakazu Output Exception, as the other files of `Evidentc/` |
| Licence of the trial | the same: the files of the trial commit carry no SPDX line and are under the repository licence |
| Licence of the destination | the same (`Evidentc/`, the repository licence) |
| Copied, adapted or written anew | Adapted (documentation only). `Evidentc/GenerationRequest.lean` is the trial blob `6cf42bf41ed7` with two passages of its module documentation changed and two wordings corrected (the docstring of `exportable`, and the sentence on `partial def`) by the placing pull request (now blob `b0cf3847b471`); no code, statement, proof or example changed. The axiom shard is copied unchanged (blob `35e4b44c0c05`). No code of the trial directory is copied or adapted. The trial's README says that the module was adapted from an unpublished scratch prototype by the same author, written outside this repository; this record cannot check that prototype. |
| Authors | The commits that wrote the files (`fb39baa`, amended into `b863296`, and `b54f31d`) have the author `Claude`, an AI coding agent, and were pushed under the repository owner's account. The change of the module documentation is made by the placing pull request. |
| Third-party code | None. |
| Relicensing | None needed: the files were written under the destination's licence and keep it. |

## Placements

| Unit | Pull request | Record at its placing commit |
| --- | --- | --- |
| 1 `generation-request/check` | #854 | this file, at the commit that merges #854 |
| 1 `generation-request/check`, per-target exports (trial 2) | the pull request that adds trial 2 | this file, at the commit that merges that pull request |
