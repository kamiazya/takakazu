# Deriving the file placement of a generated library

This directory is research. Nothing here is placed, nothing on `main` builds on it, and **no Layout
DSL or public API is proposed**. It asks whether the file placement of a generated library can be
derived from Lean declaration names plus a small Layout, and records the answer on two neutral
fixtures. It uses `Evidentc/GenerationRequest.lean` as placed on `main` at
`ffff998ced64671ad689bcaca2f32cf1d352cb73` and does not change it.

| File | What it is |
| --- | --- |
| `FilePlacement.lean` | the scratch scheme: `Target`, `UnitRule` (the prefix default), `Override` (per item), `Layout`, `Root` and `Placement` (the Export), `DeriveError`, and `derive`; for the follow-up, relational paths, `audit`, `manifestCheck`, `lockDiff`, and four theorems. Lean core and evidentc only |
| `ShapeA.lean` | shape A: 3 targets, 4 unit rules, 2 extra data files, 1 item override, two contract-glue items of one contract in different files; the control H2 and the negative controls N1 to N6, U1 |
| `ShapeB.lean` | shape B: 27 roots, 7 unit rules, 0 item overrides; the negative controls N7, N8 |
| `Independent.lean` | the follow-up: checks of the placement that do not come from the derivation (`audit`, `manifestCheck`, a lock), relational paths, two crates in one target, and the Export across placement; one `-- case:` marker per case of `PREDICTION-2.md` |
| `mutants.py` | six mutants of `FilePlacement.lean`, each of which must be rejected in the cases it names |
| `PREDICTION.md`, `PREDICTION-2.md` | the predictions of the study and of the follow-up, each written before the files it predicts (hashes and times below) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake package; it requires evidentc at the repository root by path |

Every case is a `#guard`, so `lake build` here fails unless each one gives exactly what
`PREDICTION.md` and `PREDICTION-2.md` state, except one recorded deviation (Q6-d, below). The
reference requests and manifests are written out literally, not built with `derive`.

## The question and where it comes from

An earlier study, run outside this repository on two downstream projects, derived each project's
hand-written `GenerationRequest` from an Export and a Layout and compared the result byte for byte.
It was reviewed independently, with the verdict "accept with fixes". The fixtures here reproduce
the two shapes it met, without any downstream code. The study's own numbers are quoted below as
reported and reviewed; they cannot be re-run from this repository.

## The scheme

- **Export (input).** Roots keyed by emitted name. Each root has a `Source` and per-target
  placements, each with a role, `enforcedBy`, and optionally a per-target `Source`. Keying by
  emitted name is needed: in one downstream project one declaration is lowered to three emitted
  functions (`tri_r`, `tri_g`, `tri_b` in shape B), and a check keyed by declaration would flag
  them as duplicates.
- **Layout (input).** Targets with a path template over `{dir}` and `{stem}`; unit rules (a Lean
  name prefix with `dir`, `stem`, the unit's targets in order, unit-level explicit paths, extra
  data files); item overrides keyed by (emitted name, target).
- **`derive` (derived).** The unit of a root is the rule with the longest prefix of its source
  name; the path of a placement is the item override, else the unit's explicit path, else the
  filled template. Files are listed unit by unit and target by target, then extra data files.
  Errors: `noUnit`, `unknownTarget`, `targetNotInUnit`, `exportOnDataTarget`, `unusedOverride`,
  `duplicateOverride`, `duplicatePrefix`.
- **Boundary.** The module's `handWrittenOf tree r`, checked by the module's `check`.

## Results

Run on x86_64 Linux with Lean v4.36.0. All entries below are tests on the stated fixtures
(executed: the `#guard`s are evaluated during the build), unless labelled otherwise.

| Case | Outcome | Status |
| --- | --- | --- |
| A-H1 | `derive` reports `[]`; `generated` and the `Repr` text equal the literal reference; 15 paths, 16 exports; `handWrittenOf` equals the stated 7; `check` `[]`; layout entries 3 + 4 + 0 + 2 + 1 = 10 | as predicted |
| A-H2 (override forgotten) | `derive` `[]`; 14 paths; `src/random/prng.rs` exports `[prng_step, prng_next, buffer_seed]`; `check` with the stated hand list `[unowned "src/random/prng/host.rs"]`; **`check` with the derived hand list `[]`**, the derived list having 8 entries (the real generated `host.rs` absorbed as hand-written); the record of generated files minus the derived paths is `[src/random/prng/host.rs]` | as predicted |
| A-N1 to A-N6 | wrong stem: 3 `missingFile` + 3 `unowned`; missing rule: 2 `noUnit`; override name typo: `unusedOverride`; override path typo: `missingFile` + `unowned`; wrong template: 4 + 4; rule twice: `duplicatePrefix` | as predicted, each exact list |
| A-U1 (a limit) | the WESL role of `prng_step` changed to `api`: `derive` `[]`, `check` `[]`; only the comparison with the reference differs | as predicted: not caught by any layout or tree check |
| B-H3 | `derive` `[]`; the 29 (path, export names) equal the literal list; 52 exports; `handWrittenOf` equals the stated 3; layout entries 4 + 7 + 3 + 1 + 0 = 15; `check` = `[duplicateGlue "seed_lo", duplicateGlue "seed_lo"]` | as predicted |
| B-H4 | with the WESL `seed_lo` relabelled `.decl`: same files; `check` `[]` | as predicted |
| B-H5 | `src/tri.rs` exports `[tri_r, tri_g, tri_b]`, no derivation error | as predicted |
| B-N7, B-N8 | root unit without its explicit Rust path: `[missingFile "src/core.rs", unowned "src/lib.rs"]`; an extra unit with no roots: 4 `missingFile`, no derivation error | as predicted |
| lint | `python3 -I scripts/lint-experiments.py --strict .`: exit 0 | as predicted |

Two mutants of `derive`, run by hand and reverted (not a script): ignoring item overrides fails 9
guards of `ShapeA.lean` and none of `ShapeB.lean` (which has no override); dropping extra data
files fails guards in both files. A probe file with three guards, two of them false, failed at
exactly those two, so a false `#guard` does fail the build.

B-H3 is a property of the module on `main`, not of the scheme: its contract-glue names are unique
request-wide, so one glue item emitted to two targets is a duplicate. B-H4's relabelling is the
work-around a request needs today, not a recommendation; per-target identity of exports is tried
separately on branch `research/per-target-exports`.

### An independent record is needed, and not always enough

With a derived hand-written list, no ownership error can remain: that is the module's theorem
`check_derived` [proof], and A-H2 shows the consequence [meas]. When an item override is forgotten,
the real generated file it should have produced is absorbed into the derived hand-written list, and
`check` is silent. A record kept independently of the derivation (a stated hand-written list, or
the generator's own list of the files it wrote) catches it only when the forgotten override is the
only one that produces its file. When two overrides send items to one file and one of them is
forgotten, that file still exists, the item silently returns to its unit's file, and the record,
the tree and `check` all agree (run in the follow-up as Q2-b) [exh]. The independent record is
necessary, not sufficient; the scheme must not be the only record of the boundary. The follow-up
below shows what does catch it.

## The six questions, as corrected by the review

The neutral fixtures test items 1 to 3 only; they have no model environment and no generated code.
Items 4 to 6 rest on the downstream study and its review.

| Item | Verdict | Basis |
| --- | --- | --- |
| 1 per-file exports | derivable from the Layout, with an item override for each glue item placed away from its unit's file | [meas] A-H1, B-H3; downstream: 1 override for 16 placements in one project, 0 for 200 in the other (reported) |
| 2 list of generated files | derivable from target templates, unit-level explicit paths and extra data files | [meas] A-H1, B-H3 |
| 3 generated/hand-written boundary | derivable (`handWrittenOf`), but must not be the only record | [proof] `handWrittenOf_partition`, `check_derived`; [meas] A-H2 |
| 4 dependencies between modules | **not derivable** from names or Lean references. In both downstream outputs there were 0 calls between generated files (every call came from a hand-written file); they are decided by lowering. That the Lean closure is an upper bound is a hypothesis (the closure was limited to the unit prefixes) | downstream, measured and reviewed |
| 5 declarations used only internally | **refuted.** The declarations the study counted were Lean-side helpers that build the IR (constants, IR builders), not declarations of the generated library; the generated code had no non-public, non-test function. Not derivable from the Lean closure; empty under the current lowering (all inlined); decided by lowering | downstream, review finding |
| 6 shareable computation units | **weakened.** Lean-reachable declarations can be enumerated, but the candidates include constants and IR data; whether one is a shareable computation unit needs type filtering and a lowering decision | downstream, review finding |

### Counts: inputs and derived

The Export is input in full: emitted names, sources, roles and `enforcedBy` per target, the target
set of each root, and the root order. The scheme derives placement only.

| | Layout entries (input) | Export (input) | Derived |
| --- | --- | --- | --- |
| shape A | 10: 3 targets, 4 rules, 0 explicit paths, 2 extra files, 1 override | 9 roots, 16 placements | the file of each of the 16 placements; 15 paths, of which 3 are written literally in the Layout (1 override, 2 extra) and 12 come from templates; file order; the hand list (7) from the tree |
| shape B | 15: 4 targets, 7 rules, 3 explicit paths, 1 extra file, 0 overrides | 27 roots, 52 placements | the file of each of the 52 placements; 29 paths, of which 4 are literal (3 explicit, 1 extra) and 25 from templates; file order; the hand list (3) |

Downstream, as corrected by the review: 10 layout entries in one project and 19 in the other, with
3 of 15 and 4 of 45 paths written literally. The 200 placements of the larger project were input;
only their assignment to files was derived. Its root order and per-root target sets were taken
mechanically from the reference request's lists.

## What a user must state, and what is derived

Stated, on these shapes (not shown to be minimal: no entry was removed one at a time to see that
the derivation then fails):

- the Export: for each root its emitted name, source, targets, and per target its role and
  `enforcedBy`; the order of the roots;
- the targets, each with a path template and whether it carries exports;
- one rule per unit: a Lean name prefix, `dir`, `stem`, its targets in order, and only where the
  unit departs from the template, an explicit path per target and its extra data files;
- an item override for each placement that leaves its unit's file (in practice, a contract-glue
  item that shares a contract with another);
- an independent record of generated files (written by the generator, or stated), which catches
  a forgotten override only when that override alone produces its file.

Some of this is stated twice: an override path or an extra-file path repeats its unit's `dir` and
`stem` (for example the host-side override and the test-vector files of shape A).

Derived by the scheme: the unit of each root (longest prefix), the path of each placement, the
list and order of generated files, the exports of each file in order, the hand-written list from
the tree, and the derivation errors above.

Not derived, and not attempted here: emitted names from declaration names, roles, `enforcedBy`,
module dependencies, pruning and sharing decisions (lowering).

## Known limits

The limits as the first study left them. Those marked "(follow-up)" are addressed below, by
checks beside `derive`; `derive` itself still accepts every one of them.

- The file-assembly step of `derive` has no theorem. Resolution has one (follow-up:
  `resolve_exports`); every other statement about `derive` is a test on the fixtures.
- The errors `unknownTarget`, `targetNotInUnit`, `exportOnDataTarget` and `duplicateOverride` are
  not exercised by any case.
- A unit rule with no roots produces empty code files without a derivation error (B-N8); only the
  tree check reports them (follow-up: `emptyCodeFile`, R-f).
- Unit order and root order are inputs; template filling is plain text replacement.
- A catch-all prefix hides a missing rule: shape B's rule for `Lib` takes every `Lib.*` root, so a
  root whose own rule was forgotten is placed in that unit's files with no `noUnit` error
  (follow-up: Q3-a shows it; `nestedUnderUnit`, Q3-b).
- Two overrides to one file, one of them forgotten, are caught by no check of paths (follow-up:
  Q2-b shows it; a manifest from an independent source catches it, Q2-c).
- `derive` itself accepts a target id a unit lists but the Layout does not declare (a file with
  path `""`), a mistyped key of a unit's explicit paths (ignored), and a root name given twice;
  only the tree check reports the result (follow-up: R-c, R-d, R-e).
- B-H3 and B-H4 compare (path, emitted name) only; roles, sources and `enforcedBy` of shape B are
  not compared there (follow-up: Q7-b compares shape B's exports as multisets). A-H1's
  `handWrittenOf tree d.2 == hand` follows from its other two guards.
- No CI job builds this directory, and `scripts/lint-experiments.py` reads `experiments/` only, so
  its exit 0 says nothing about this directory. The checks are run by hand (below).

## Follow-up: checking the placement independently of the derivation

`PREDICTION-2.md` asks seven questions about the review's findings. The question underneath them:
when the list of generated files is not enough, how can the correspondence between declarations
and output locations be checked independently, without the user stating the same thing twice?

### Logical and physical information

| | known | examples | who produces it |
| --- | --- | --- | --- |
| logical | before generation | emitted names, the Export (sources, roles, `enforcedBy`, targets), the Layout, declared Lean names | the user (Export, Layout); the Lean environment (declarations) |
| physical | only after lowering | file contents, the item names a file actually prints, internal helpers | the generator |

`audit` reads logical information only. `manifestCheck` compares the derived request with a
`Manifest` (per file, the names it prints), which is physical; it compares on the Export's names
only, so helpers are ignored. `lockDiff` compares content digests per file.

### The central finding: independence comes from the source, not the form

A check is independent of the derivation only if its comparator is produced by something other
than the Layout. A manifest written by a generator that follows the derived request always agrees
with it, whatever the Layout says, provided no helper has a name of the Export:
`manifestCheck_realize` [proof]. Such a manifest checks realization (the generator obeyed the
request), not intent (the Layout says what was meant). Q1-e is the instance on the forgotten
override [exh]. So a per-file manifest and reading the printed item names back from the files
are the same check, differing only in whether the generator's self-report is trusted; neither is
independent of a forgotten override when the generator consumed the derived request [proof for the
model; the read-back itself is not built, hyp].

What does supply an independent source without a second statement by the user:

- the previously accepted output (a reviewed generation, or a hand-written request being replaced),
  projected to the Export's names per file. Q1-c and Q2-c: a forgotten override is reported as
  `notPrinted` in the file the item fell into and `misplaced` in the file it left [exh]; the
  general statement is `misplaced_mem` [proof]. A helper renamed by a lowering change does not
  change the projection (Q1-g) [exh];
- a content digest per file, by contrast, fires on both (Q1-f, Q2-e for the forgotten override,
  Q1-g for the renamed helper) and does not say which item moved [exh]. It is a cheaper lock with
  false alarms on lowering changes, not a placement check.

Neither catches a forgotten override on a first generation with nothing accepted before it; that
case is left to review of the diff [hyp].

### The seven questions

| # | question | answer | basis |
| --- | --- | --- | --- |
| 1 | a forgotten item override | no logical check can see it: the layout without the override is valid (Q1-a: `derive` and `audit` both `[]`). The record of generated files catches it when the override alone produces its file (A-H2); a manifest of the accepted output catches it always (Q1-c). A manifest from a generator that consumed the derived request never does (Q1-e) | [exh] Q1-a, Q1-c, Q1-e; [proof] `misplaced_mem`, `manifestCheck_realize` |
| 2 | one of several overrides to one file forgotten | the list of paths, the tree check and `audit` all agree with it (Q2-b: paths equal shape A's record, `chk` `[]`, `audit` `[]`). The per-file names of the accepted output report exactly the moved item (Q2-c) | [exh] Q2-b, Q2-c; [proof] `misplaced_mem` |
| 3 | a catch-all prefix | Q3-a reproduces the review's case: the forgotten `Lib.Tri` rule sends three roots into `src/lib.rs` with no error. A rule that accepts only declarations directly in its namespace unless marked `catchAll` reports them (Q3-b) and accepts both shapes (P0); marking `Lib` catch-all silences it by choice (Q3-c). Direct-namespace matching is stricter than longest prefix: a unit whose declarations sit in sub-namespaces needs the flag or more rules | [exh] Q3-a to Q3-c, P0 |
| 4 | repetition of `dir`/`stem` in override and extra paths | relational paths (`under f`: in the directory named by the unit's default file of the target without its extension; `beside f`: in that file's directory) reproduce shape A byte for byte with 0 literal paths instead of 3 (Q4-a, Q4-b). With a renamed stem the literal override stays at the old path with no error, the relational one follows (Q4-d) | [exh] Q4-a, Q4-b, Q4-d |
| 5 | several crates in one target | placement needs nothing new: a crate is a path prefix (`dir`) (Q5-a). Identity does: emitted names repeat across crates. The module's request-wide glue rule reports a false `duplicateGlue` (Q5-b), and resolves `enforcedBy` across crates, so a missing enforcer in one crate is hidden by the other's (Q5-d, module `check` `[]`). Keying a root by (source, name) and checking names and enforcers within a namespace taken from the path (`nsDepth`, one number per target) removes both (Q5-c, Q5-d). An override keyed by (name, target) is ambiguous across crates (Q5-f: one override moves both crates' `seed` into one path, giving a duplicate path) | [exh] Q5-a to Q5-f; the module's rule is on `main` and not changed here |
| 6 | unknown or mistyped extensions | checkable without a new statement: a path bound to a target must have the extension of the target's template (Q6-a, Q6-c), an extra file one of the templates' extensions (Q6-b, Q6-d). Not caught: a wrong extension inside the known set (Q6-d2), and a mistyped template, which defines the known set itself (Q6-e); the tree check catches both | [exh] Q6-a to Q6-e, Q6-d2 |
| 7 | the Export across placement | resolution copies the Export: every resolved placement carries exactly `exportOf r p` (`resolveOne_export`), and with no derivation error the resolved exports are the Export's, in order (`resolve_exports`). The file-assembly step is checked as multiset equality on the fixtures: shape A, its variants (no override, relational, two path typos, A2 with an override forgotten) and shape B with per-target sources (Q7-a, Q7-b). With a missing rule the exports are not preserved (Q7-c), and `derive` reports `noUnit` | [proof] `resolveOne_export`, `resolve_exports`; [exh] Q7-a to Q7-c |

The review's other counterexamples, each accepted by `derive` and reported by `audit` by name:
an undeclared target id (R-c, where the tree check reports only `missingFile ""`), a mistyped
path key (R-d), a duplicate root (R-e; the tree check reports it as a duplicate name in a file),
and a unit with no roots (R-f) [exh].

### Candidates for the independent check, compared

| candidate | catches Q1 | catches Q2 | user states more | independent of a Layout error | label |
| --- | --- | --- | --- | --- | --- |
| list of generated files (record) | only if the override alone makes its file | no | no | yes, if written by another run | [exh] A-H2, Q2-b |
| per-file manifest written by the generator | yes, from the accepted output | yes, from the accepted output | no | no, if the generator consumed the derived request | [proof] `manifestCheck_realize`; [exh] Q1-c, Q1-e, Q2-c |
| item names read back from the files | as the manifest | as the manifest | no | as the manifest; also checks the printer | [hyp] not built |
| content digest per file | yes, without naming the item | yes, without naming the item | no | from the accepted output; false alarms on lowering changes | [exh] Q1-f, Q1-g, Q2-e |
| relational override | no (a forgotten relation is forgotten) | no | no, less: removes the repeated `dir`/`stem` | n/a | [exh] Q4-a, Q4-d |
| exhaustive prefixes, explicit catch-all | n/a | n/a | one flag per catch-all | n/a | [exh] Q3-b, Q3-c |

### What the user states, what is derived, what is checked independently

| | stated by the user | derived | checked independently (source) |
| --- | --- | --- | --- |
| Export | emitted names, sources, roles, `enforcedBy`, targets per root, root order | nothing; copied into the request unchanged (`resolve_exports`) | multiset of exports per request against the accepted request [exh] |
| units | per unit: prefix, `dir`, `stem`, targets; `catchAll` where meant | the unit of each root | `nestedUnderUnit`, `undeclaredTarget`, `unknownPathKey`, `emptyCodeFile` (Layout and Export alone) |
| targets | id, template, whether it carries exports, `nsDepth` | default paths | extensions of bound paths against the template (Layout alone) |
| overrides | per item leaving its unit's file: name, target, and a relation or a path | the path | per-file names against the accepted output (physical) |
| extra data files | per unit: a relation or a path | the path | extension in the known set (Layout alone); the record of files (physical) |
| hand-written files | nothing (or a stated list) | `handWrittenOf tree` | the tree check, which cannot see absorption (`check_derived`) |
| names across crates | nothing beyond `nsDepth` | the namespace of each item | duplicates and enforcers within a namespace |

### Mutants

`mutants.py` mutates `FilePlacement.lean` six times; the unmutated concatenation compiles with no
error, and each mutant is rejected with errors in every case it names [exh, run once]:

| mutant | named cases | errors | in |
| --- | --- | --- | --- |
| misplaced clause dropped from `manifestCheck` | `misplaced_mem`, Q1-c, Q2-c | 4 | those, and `manifestCheck_realize`, whose proof depends on the clause structure |
| `enforcedBy` dropped in `resolveOne` | `resolveOne_export`, Q7-a | 12 | also ShapeA, Q4-a, Q5-d, Q7-b; not ShapeB, whose guards compare names only |
| every rule a catch-all | Q3-b | 1 | Q3-b |
| `under` computed as `beside` | Q4-a | 2 | Q4-a, Q4-d |
| override extension check off | Q6-a | 2 | Q6-a, Q6-c |
| override files dropped in `derive` | Q7-a | 35 | 17 cases |

### Deviation from `PREDICTION-2.md`

One prediction was wrong. Q6-d expected `audit` `[]` for an extra file `.json` in shape A,
meant as a wrong extension inside the known set; but shape A has no `json` template, so it is
outside the known set and `audit` reports `unknownExtension` [exh]. The guard records the observed
value with a comment; the case the prediction meant was added after the build as Q6-d2 (`.rs`),
where `audit` is `[]`. Every other case gave exactly the predicted value on the first build that
parsed; the first two builds failed on fixture syntax (field and argument indentation), before any
guard was evaluated as predicted. All four theorems compiled as stated in `PREDICTION-2.md`, and
use the axioms `propext`, `Classical.choice`, `Quot.sound`. `resolve` was rewritten without loops
for the theorems; every guard of `ShapeA.lean` and `ShapeB.lean` holds unchanged (P0).

### Limits of the follow-up

- Everything except the four theorems is a test on the fixtures. The manifests are written by
  hand as what a generator would print; no generator was run and no generated file was read.
- `manifestCheck_realize` models a generator that follows the request exactly. Whether a real
  generator's printed names equal the export names is not checked here.
- The accepted output as comparator is a hypothesis about the workflow; it does not exist for a
  first generation.
- `nsDepth` assumes a namespace is a path prefix (true of a Rust crate directory, not of a module
  tree declared by hand). Enforcers are matched across targets within a namespace.
- `audit` is a scratch check beside `derive`; no Layout DSL or public API is proposed.

## Reproduce

From a checkout of the branch, with elan installed:

```bash
cd research/file-placement && lake build
python3 -I mutants.py <scratch directory>
cd ../.. && python3 -I scripts/lint-experiments.py --strict .
```

## Pre-registration

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `d139d48ab24b17835ff010b04a3260783ecd7e33d3a2e53456cf4c85cdb84b84` | 2026-12-21T02:11:39Z |
| `PREDICTION-2.md` | `ba6c02f0c1987827e6a410f3accd56817f9efd6c45cc779a5c142dc8b4cd9edd` | 2026-12-21T05:19:39Z |

`PREDICTION.md` was written and its hash recorded before any Lean file or Lake file of this
directory existed and before anything was compiled. It was not changed afterwards. The time is
self-reported; no third party witnessed it.

Changes after the record, none to a case or an expected list: the `[[lean_lib]]` entries of
`lakefile.toml` were split into one library per module with a name only, because the placement
collector accepts no `roots` key; the two hand-run mutants of the first study and the probe were
added as checks and are not in the prediction. The first build gave every predicted result.

`PREDICTION-2.md` was written and its hash recorded before any change to `FilePlacement.lean`,
before `Independent.lean` and `mutants.py` existed, and before any new build. It was not changed
afterwards; the time is self-reported. Changes after the record: the guard of Q6-d records the
observed value instead of the predicted one, and case Q6-d2 was added (see the deviation above).
