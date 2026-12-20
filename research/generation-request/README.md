# Trial of `Evidentc.GenerationRequest`

This directory is research. It is the trial, in the sense of the placement policy's section
Incubation, of the module `Evidentc/GenerationRequest.lean` on this branch: code outside the
module's own file that uses it at one pinned commit and checks what it states. Nothing here is
placed, and nothing on `main` builds on it. The route is 3, a branch of this repository with a
draft pull request.

| File | What it is |
| --- | --- |
| `Trial.lean` | the neutral fixture, the accepted request and the negative controls N1 to N18; its build fails unless each case gives exactly the expected list of violations |
| `mutants.sh` | the mutation check: two mutants of `check`, and a control on the unmutated module |
| `PREDICTION.md` | the prediction for the first run, written before it (hash and time below) |
| `PREDICTION-2.md` | the prediction for the second run, after an independent review, written before it |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake package of the trial; it requires evidentc at the repository root by path |

## Pre-registration

### Earlier prototype (redacted copy)

The module was first written as a scratch prototype outside this repository. Its
pre-registration was frozen in two files before their runs:

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| pre-registration | `371b8ed76f0dfbce3bacd97c3d30bae9aa27d4d0a59d41f15622fcf5385a8890` | 2026-12-20T10:43:04Z (recorded time) |
| addendum 2 | `03318cb1e5863ab97f31e15cec2231bd79c46c61a6add2428b674b3f31aca53e` | 2026-12-20T10:46:41Z (file modification time) |

The originals name a downstream project and paths on the author's machine, which this
repository does not publish. Below is their text with each such passage replaced by a bracketed
placeholder and with the hypotheses outside this module left out (a run against a real
downstream tree, and two other candidate designs). The hashes are of the unredacted originals,
which are not published, so they cannot be checked from this text: this copy is
[assumed] to match them, on the word of the author of this record.

> **Q1 prototype of candidate (1): generation request + consistency check.** Toolchain:
> leanprover/lean4:v4.36.0, Lean core only (`import Lean`), no evident/evidentc/mathlib.
>
> - H1 (size/closure): the API with the pure checks and their correctness theorems fits in
>   <= 300 non-blank, non-comment lines, uses only Lean core, compiles without `sorry`, and
>   `#print axioms` of every theorem shows at most propext, Classical.choice, Quot.sound.
>   Refuted if more lines are needed, a `sorry` remains, or another axiom appears.
> - H2 (neutral fixture): a fixture with the shape of [downstream]'s request (4 top modules + 1
>   child, 9 exports: 7 program-backed, 2 template-only; 1 marked test-only; 7 exports on a
>   second target; 15 generated paths; 17 hand-written paths in a simulated tree of 32 files) is
>   accepted, and each of these negative controls is rejected with the matching error kind:
>   N1 duplicate emitted name in one module and target; N2 export whose source declaration is
>   not in the environment; N3 generated file absent from the tree; N4 a path listed both as
>   generated and as hand-written; N5 a tree file that is neither generated nor hand-written;
>   N6 two modules rendering the same path. Refuted if any control is accepted or the correct
>   fixture is rejected.
> - [H3: a run against a real downstream tree; left out]
>
> **Addendum 2** (written after H1–H3 ran, before the change below). Trigger: an independent
> review found that [downstream]'s template-only items are contract glue. Change:
> `Source.template` becomes `Source.contractGlue (contract : Lean.Name)` (the contract
> declaration is checked against the environment like any source declaration); `Export` gains
> `enforcedBy : List String` (names of contract-glue exports that enforce its precondition);
> `check` gains `missingEnforcer file name enforcer` when an `enforcedBy` name is not a
> contract-glue export of the request; `Valid` gains the matching field and `check_eq_nil_iff`
> is re-proven.
>
> - H2b: fixture with `mix_step` (both targets) enforcedBy ["seed_buffer"] is accepted; N1-N6
>   still rejected as before; N7 (drop the `seed_buffer` export, i.e. remove the host file's
>   export) gives `missingEnforcer` (plus nothing else except what the dropped item implies);
>   N8 (a contract-glue export whose contract name is unknown) gives `unknownDecl`.
> - [H3b: a run against a real downstream tree; left out]
> - H1 still holds (<= 300 code lines, standard axioms only). Refuted if any of these differs.
> - Mutation check (pre-registered here): deleting the `unowned` clause from `check` must make
>   `check_eq_nil_iff` fail to compile.

### This trial

`PREDICTION.md` holds the prediction for the first run (P1 module, P2 trial with N1 to N9 and
their exact lists, P3 two mutants, P4 library suite), written before the module or the trial was
first compiled. An independent review of the first run found counterexamples (a theorem, a
matcher, a recursor and a private definition were accepted as exported declarations; a test-only
enforcer of an `api` item, a contract-glue name used in two files and contract glue enforcing
itself were accepted; a hand-written path listed twice was accepted), and the module was changed
to reject each. `PREDICTION-2.md` holds the prediction for the second run, with the controls N10
to N18 for those cases, written before the changed module or trial was compiled.
`PREDICTION.md` was not changed.

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `af5d1b31a16d27040f59b440e16942bc0441f9c704629bb685589c39043c7176` | 2026-12-20T10:53:19Z |
| `PREDICTION-2.md` | `224f8190b8128026ea8229feb5cd2e3c9d8124876f806c95a8adaeaf387ac570` | 2026-12-20T11:13:47Z |

One change to the module was made after `PREDICTION-2.md` was recorded (11:13:47Z; the module's
modification time is 11:14:13Z). The first compile of the changed module, after the prediction,
stopped with parse errors at five `#guard` examples (for `missingEnforcer`, `testOnlyEnforcer` and
`selfEnforcer`): a structure literal continued on a line indented less than its brace. They were
rewritten with two helper definitions (`exStep`, `exSeed`) for the same requests and the same
expected lists. Nothing else changed. This was before the module first built, and before the
trial was built or `mutants.sh` run. Later changes to the module's documentation (what
`exportable` accepts, and that only the self-loop among enforcers is rejected) changed no code.

What the documentation says `exportable` does for `partial def`, `opaque` and `@[extern]`
`opaque` constants (rejected), for a `def` with `@[implemented_by]` or `@[extern]`, a definition
by well-founded recursion, an instance and a structure projection (accepted) and for a contract
written as an inductive `Prop` (rejected) was observed in a scratch run outside this directory
with the module at this state; it is not part of the committed checks.

The control M0 of `mutants.sh` (the harness on the unmutated module) was added after the first
run of the mutants, to show that a failure of the trial comes from the mutation and not from the
harness; it is not part of `PREDICTION.md`, and is part of `PREDICTION-2.md`.

## Incubation pre-record

The rows below follow the items of the policy's section Incubation. The rows that need the
commit or the review are filled in once these exist, by the commit that follows the trial commit.

| Item | Value |
| --- | --- |
| Placement candidate | destination `evidentc-core`; module `Evidentc.GenerationRequest` (file `Evidentc/GenerationRequest.lean`); one unit, for example `generation-request/check` |
| Feature | a generation request as plain Lean data (generated files, each with its exports; an export's source is a Lean definition or contract glue for a named contract, its role is `api` or `testOnly`, and it names the contract-glue exports that enforce its precondition; the hand-written files), with a total `check` that reports every violation against the Lean environment and a file tree, and `handWrittenOf`, which derives the hand-written files |
| Real downstream user | a downstream project with one shared generated crate and several consumer crates, whose generator writes Rust and WESL files from Lean definitions and adds contract glue and a test-only item, and which today keeps its list of hand-written files by hand |
| Location | route 3; repository `kamiazya/takakazu`; branch `research/generation-request`; trial path `research/generation-request/` (the module at `Evidentc/GenerationRequest.lean`); trial commit `b86329645b59d18bdee8c31c52e6043b386dc925`, kept reachable as an ancestor of the head of draft pull request https://github.com/kamiazya/takakazu/pull/841 |
| Expected results | `PREDICTION-2.md` (and `PREDICTION.md` for the first run): the module builds with Lean core only, every guard holds, every theorem uses standard axioms only; the accepted fixture gives `[]`; N1 to N18 each give exactly the stated list; both mutants fail `check_eq_nil_iff` and fail the trial at exactly the stated cases (M1 at N5 and N6, M2 at N7), and the control passes; the library suite passes with one changed shard |
| Refutation conditions | any control accepted or given another list, the accepted fixture rejected, a shape value different, a mutant that elaborates or fails the trial at another set of cases, a failing control, a `sorry` or an axiom outside `propext`, `Classical.choice`, `Quot.sound`, a failing library check or a change to another shard |
| Pinned commit | base `f6cc8eb9998a114293828d98643cbb09abeb73a5`; the trial commit is the commit of this branch that adds this directory, kept reachable as an ancestor of the final head of the draft pull request; the trial commit is `b86329645b59d18bdee8c31c52e6043b386dc925` |
| Reproduction | from a clean checkout of the trial commit: `cd research/generation-request && lake build && bash mutants.sh`, then, from the root, `bash tests/library/check.sh` |
| Toolchain | `lean-toolchain`: `leanprover/lean4:v4.36.0`; `lake-manifest.json` of this directory (path dependencies on evidentc and evident only); no Cargo, no mathlib |
| Independent review | a public review comment on the draft pull request by a reviewer that did not write the trial, naming the trial commit: https://github.com/kamiazya/takakazu/pull/841#issuecomment-7885782201 (round 1 at `fb39baa`, round 2 at `fb39baa`; the documentation-only amendment that produced the trial commit was not re-read by the reviewer) |
| Licence and provenance | the trial and the module are under the licence of this repository, which is the destination's; the module is adapted from an unpublished prototype by the same author; no third-party code; no relicensing is needed |

The results below were obtained on the working tree before the trial commit existed. They are
run again on the committed SHA, and the record names that run.

## Results

Run on x86_64 Linux with Lean v4.36.0, at the base commit with this branch's changes in the
working tree.

### Run 2 (`PREDICTION-2.md`), the module as it is on this branch

| Prediction | Outcome | Status |
| --- | --- | --- |
| Q1 module | `lake build Evidentc.GenerationRequest`: success; 18 `#guard` hold (an accepted request, the derived hand-written list, each of the twelve error kinds, a path spelt differently reported as missing and unowned, a test-only item enforced by test-only glue accepted); the `#eval` of `exportable` accepts `check` and rejects a theorem, a recursor, a public matcher, `casesOn`, `noConfusion`, `noConfusionType`, a constructor, an inductive type and a private definition, each of them present in the environment. Two scratch mutants of the module (not part of the prediction) show that this `#eval` fails the build: `check` expected not exportable, and the matcher test deleted (the matcher is then reported exportable) | as predicted; `exportable` is tested on these names only |
| Q2 trial | `lake build` of this directory: success; the accepted fixture gives `[]`, and N1 to N18 give exactly the lists of `PREDICTION-2.md` | as predicted; tested on these nineteen cases only |
| Q3 mutation | M0: the copy elaborates and the trial passes. M1: first error in `check_eq_nil_iff`; the trial fails at exactly N5 and N6. M2: first error in `check_eq_nil_iff`; the trial fails at exactly N7 | as predicted |
| Q4 library suite and lint | `bash tests/library/check.sh --update`: exit 0, 2043 theorems, only the shard `tests/library/axioms/Evidentc.GenerationRequest.txt` changed (no other file under `tests/library/axioms/` in `git status`); it lists 21 theorems, the nine named in `PREDICTION-2.md` and the twelve field projections of `Valid`, each with `[propext, Classical.choice, Quot.sound]` or no axiom. Then `bash tests/library/check.sh`: exit 0. `python3 -I scripts/lint-experiments.py --strict .`: exit 0 | as predicted |

### Run 1 (`PREDICTION.md`), the earlier version of the module

| Prediction | Outcome | Status |
| --- | --- | --- |
| P1 module | `lake build Evidentc.GenerationRequest`: success, 12 `#guard` hold (an accepted request, the derived hand-written list, and each of the eight error kinds, `unknownDecl` both for a declaration and for a contract, `missingEnforcer` also for an enforcer that is not contract glue); `#print axioms` of the six theorems: `[propext, Classical.choice, Quot.sound]` each | as predicted; the theorems are proven, the `#guard`s are tests over those inputs only |
| P2 trial | `lake build` of this directory: success; shape 15 / 17 / 32, 9 Rust and 7 shader exports, test-only `tile_word`, derived hand-written list equal to the fixture's; the accepted fixture and N1 to N9 give exactly the lists of `PREDICTION.md` (N1 and N6 report a duplicate once per occurrence) | as predicted; tested on these ten cases only |
| P3 mutation | M1: first error in `check_eq_nil_iff`; trial fails at N5 and N6. M2: first error in `check_eq_nil_iff`; trial fails at N7. M0 control: proof elaborates, trial passes | as predicted (N6 also fails under M1, as its list contains an `unowned`) |
| P4 library suite | `bash tests/library/check.sh --update`: exit 0, one new shard `tests/library/axioms/Evidentc.GenerationRequest.txt`, no other shard changed (`git status`), 2036 theorems; then `bash tests/library/check.sh`: exit 0. The shard lists 14 theorems, not 6: the six above with `[propext, Classical.choice, Quot.sound]`, and the eight field projections of the `Prop`-valued structure `Valid` (`Valid.covered` and the others), seven with no axiom and `Valid.enforced` with `[propext]` | **refuted in part**: the prediction said the shard lists the six theorems only; Lean declares a projection of each field of `Valid` as a theorem, which the prediction overlooked. Every axiom is standard |

## Mapping to the earlier prototype

| Module declaration | Prototype declaration | Statement |
| --- | --- | --- |
| `Evidentc.GenerationRequest` (the request type) | `Request` | same fields; renamed so that the main type takes the module path |
| `Role`, `Source`, `Export` | the same names | same |
| `Source.name` | `Source.decl?` | same; renamed (the old name read as an `Option`) |
| `Source.isGlue`, `apiGlueNames`, `Error.isOwnership` | none | new helpers |
| `File` | `File` | changed: the fields `target` and `handRegion` are removed; `check` read neither, and `target` would have needed an import of the IR's backend modules |
| `Error` | `Error` | changed: `unknownDecl` renamed `notExportable`; new `duplicateHand`, `duplicateGlue`, `testOnlyEnforcer`, `selfEnforcer` |
| `paths`, `exports`, `decls`, `glueNames`, `dups`, `handWrittenOf` | `Request.paths`, `Request.exports`, `Request.decls`, `Request.glueNames`, and the same names | same (`glueNames` written with `Source.isGlue`) |
| `missingEnforcers` | `enforcerErrors` | same; renamed, since two more enforcement clauses now exist |
| `testOnlyEnforcers`, `selfEnforcers` | none | new clauses |
| `check` | `check` | changed: four more clauses (hand-written duplicates, glue-name duplicates, test-only enforcers of `api` items, self-enforcing glue) |
| `Valid` | `Valid` | changed: new fields `handNodup`, `glueNodup`, `apiEnforcedByApi`, `notSelfEnforced`; `declsKnown` renamed `declsExportable` |
| `dups_eq_nil_iff`, `handWrittenOf_partition`, `handWrittenOf_disjoint` | the same names | same statements |
| `missingEnforcers_eq_nil_iff` | `enforcerErrors_eq_nil_iff` | same statement for the renamed clause |
| `testOnlyEnforcers_eq_nil_iff`, `selfEnforcers_eq_nil_iff` | none | new |
| `check_eq_nil_iff` | `check_eq_nil_iff` | changed only through `check` and `Valid` above (the same form: `check has tree r = [] ↔ Valid has tree r`) |
| `check_derived` | `check_derived` | changed: was "every error is a duplicate, unknown declaration, missing file or missing enforcer", is "no error is one of ownership"; the content is the same for the old error kinds, and the new kinds fall on the allowed side |
| `exportable`, `checkEnv`, `checkEnv_eq_nil_iff` | none | new: the existence test of the prototype (`Lean.Environment.contains`) is replaced by `exportable` |
| `checkInEnv` | `checkInEnv` | changed: passes `exportable` instead of `Lean.Environment.contains` |
| the `#guard` examples and the `#eval` of `exportable` | none | new |
| none | `Request.exportsOf` (exports of one target and role) | not placed: the trial counts exports by file suffix instead (`Trial.exportsIn`) |
| `Trial.lean` (this directory, not placed) | the prototype's fixture | changed: no target or hand-region fields, a case that fails the build on any other list, and the new controls N9 to N18 |

## What the trial does not show

That `exportable` is the right notion of a declaration a generator may lower (it is tested on
the names above only); that a
generated file contains the items its request states; that an `enforcedBy` link is right; that
a generator consumes a request (none does at this commit, so a request is a second statement
beside the generator's own lists, to be kept in step by `check`). A run against a real
downstream tree is not part of this record.
