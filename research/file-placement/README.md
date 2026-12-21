# Deriving the file placement of a generated library

This directory is research. Nothing here is placed, nothing on `main` builds on it, and **no Layout
DSL or public API is proposed**. It asks whether the file placement of a generated library can be
derived from Lean declaration names plus a small Layout, and records the answer on two neutral
fixtures. It uses `Evidentc/GenerationRequest.lean` as placed on `main` at
`ffff998ced64671ad689bcaca2f32cf1d352cb73` and does not change it.

| File | What it is |
| --- | --- |
| `FilePlacement.lean` | the scratch scheme: `Target`, `UnitRule` (the prefix default), `Override` (per item), `Layout`, `Root` and `Placement` (the Export), `DeriveError`, and `derive`. Lean core and evidentc only |
| `ShapeA.lean` | shape A: 3 targets, 4 unit rules, 2 extra data files, 1 item override, two contract-glue items of one contract in different files; the control H2 and the negative controls N1 to N6, U1 |
| `ShapeB.lean` | shape B: 27 roots, 7 unit rules, 0 item overrides; the negative controls N7, N8 |
| `PREDICTION.md` | the prediction, written before the Lean files existed (hash and time below) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake package; it requires evidentc at the repository root by path |

Every case is a `#guard`, so `lake build` here fails unless each one gives exactly what
`PREDICTION.md` states. The reference requests are written out literally, not built with `derive`.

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
the tree and `check` all agree [code, not run]. The independent record is necessary, not
sufficient; the scheme must not be the only record of the boundary.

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

- `derive` has no theorem. Every statement about it is a test on these two fixtures.
- The errors `unknownTarget`, `targetNotInUnit`, `exportOnDataTarget` and `duplicateOverride` are
  not exercised by any case.
- A unit rule with no roots produces empty code files without a derivation error (B-N8); only the
  tree check reports them.
- Unit order and root order are inputs; template filling is plain text replacement.
- A catch-all prefix hides a missing rule: shape B's rule for `Lib` takes every `Lib.*` root, so a
  root whose own rule was forgotten is placed in that unit's files with no `noUnit` error. A-N2
  catches a missing rule only because shape A has no catch-all [code, not run].
- Two overrides to one file, one of them forgotten, are caught by nothing (above).
- `derive` itself accepts a target id a unit lists but the Layout does not declare (a file with
  path `""`), a mistyped key of a unit's explicit paths (ignored), and a root name given twice;
  only the tree check reports the result.
- B-H3 and B-H4 compare (path, emitted name) only; roles, sources and `enforcedBy` of shape B are
  not compared. A-H1's `handWrittenOf tree d.2 == hand` follows from its other two guards.
- No CI job builds this directory, and `scripts/lint-experiments.py` reads `experiments/` only, so
  its exit 0 says nothing about this directory. The checks are run by hand (below).

## Reproduce

From a checkout of the branch, with elan installed:

```bash
cd research/file-placement && lake build
cd ../.. && python3 -I scripts/lint-experiments.py --strict .
```

## Pre-registration

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `d139d48ab24b17835ff010b04a3260783ecd7e33d3a2e53456cf4c85cdb84b84` | 2026-12-21T02:11:39Z |

`PREDICTION.md` was written and its hash recorded before any Lean file or Lake file of this
directory existed and before anything was compiled. It was not changed afterwards. The time is
self-reported; no third party witnessed it.

Changes after the record, none to a case or an expected list: the `[[lean_lib]]` entries of
`lakefile.toml` were split into one library per module with a name only, because the placement
collector accepts no `roots` key; the two mutants above and the probe were added as checks and are
not in the prediction. The first build gave every predicted result.
