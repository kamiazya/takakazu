# feature-evidence

A report of which compiler features of the shared IR have which kind of evidence, on which target, derived from the evidence files that the repository already commits. It answers questions such as "is a whole-array store through a pointer executed on a GPU and compared with an independent expectation, and would a broken store be detected?" without reading every suite.

It is a report, not a check: it runs no Lean, Cargo or GPU program, it changes no file, and no CI job runs it. Its exit code is 0 unless an input cannot be read or parsed (2).

## Running

From the root of the repository, with Python 3.11 or later and the standard library only:

```sh
python3 -I tests/feature-evidence/feature_evidence.py              # Markdown table, notes and gaps
python3 -I tests/feature-evidence/feature_evidence.py --json       # the same as JSON
python3 -I tests/feature-evidence/feature_evidence.py --require-binding
                                                                   # a GPU record without a commit is stale
python3 -I tests/feature-evidence/test_feature_evidence.py         # the negative controls
```

`--revision` names the commit evaluated; by default it is `git rev-parse HEAD`.

## Rows and columns

Rows are features. `array.return` (a function returns `array<u32, N>` / `[u32; N]`), `array.store-in-place` (a whole-array store through `ptr<function, array<u32, N>>` / `&mut [u32; N]`), `divrem.select-guard` (`/` and `%` by a divisor guarded as `select(d, k, d == 0u)`, k not 0), `abi.params.8` and `abi.params.9` (that many `u32` parameters), and `bitwise.<op>` for the bitwise constructors of `Evidentc.Ir.Expr`.

Columns are kinds of evidence:

| Column | Source | Stage |
|---|---|---|
| `fixture-proof` | the manifest claims `fixture_rust_ast_denotes_model` and `fixture_wgsl_ast_denotes_model` | theorem about the target AST, under the assumed semantics and printers |
| `rust-cpu` | the manifest claim `fixture_cpu_matches_oracle` and the rows of the fixture's `vectors.txt` | executed on the CPU, compared with the Lean vectors |
| `rust-mutants` | the manifest claim `fixture_rust_tests_detect_mutants` | per function, not per feature |
| `wgsl-validate` | the manifest claims `fixture_wesl_output_validates` and `fixture_wesl_package_links` | parsed, validated and linked; not executed |
| `gpu-lavapipe` | `tests/gpu-conformance/records/lavapipe.json`, keys `gpu-test.fixture::<module>::<function>.vectors` | executed on lavapipe, compared with the Lean vectors |
| `gpu-mutants` | the same record, keys `mutants-wesl.<class>.*`, and the classes defined in `tests/gpu-conformance/wesl-mutants.py` | WESL mutants of that class detected on execution |
| `gpu-physical` | any record of `tests/gpu-conformance/records/` whose adapter is not llvmpipe | executed on GPU hardware |

## What is derived, and what is annotated

Derived from the files: the IR constructors (`inductive Expr` in `Evidentc/Ir.lean`); the fixtures (`fixtures` of `tests/generation/expected/manifest.json`); the operations of each fixture, from its IR program in `tests/generation/Constructs/` (the IR, because the emitted text rewrites `not` and WGSL's `rotl`); the functions and their shape, from the signatures and bodies of the emitted WESL; the vector rows and how many have a zero divisor, from `vectors.txt`; the per-class mutant counts, from the record, checked against `EXPECTED` and `mutants()` of `wesl-mutants.py`; the capability level of each operation (native, emulated, conditional, unsupported), from `experiments/target-capabilities/TargetCapabilities/Adapter.lean` when that file exists.

Annotated in a short table at the top of `feature_evidence.py`, each entry with the reason it cannot be derived: which IR constructors are bitwise (the type does not classify them), which feature each WESL mutant class is about (the classes are named in prose), which record keys were compared with an independent expectation (the record holds counts, not comparators), and which input partition a feature's evidence must contain (a divisor of 0 for `divrem.select-guard`; the count is derived, the requirement is intent). An IR constructor that the annotation does not classify is reported as a gap.

Not derived and not annotated: whether a test isolates an interaction of features. The report lists the features of each function (co-occurrence) and says no more.

## Reading the states

| State | Meaning |
|---|---|
| `passed` | the source records a passing result for a function that has the feature |
| `failed` | the source records a failure (for example fewer mutants detected than made) |
| `stale` | the evidence does not belong to the evaluated tree: the record names another commit, its count differs from the rows of this tree's `vectors.txt`, or a class defined in `wesl-mutants.py` is missing from the record or has another count there |
| `skipped/unavailable` | the source of the column is missing |
| `untested` | no evidence, including execution compared only with another target |
| `unsupported` | the capability level of the operation on that target is `unsupported` |
| `n/a` | the column does not apply (reserved; no cell uses it today) |

A feature's cell shows `failed` or `stale` if any of its functions has that state, and otherwise `passed` if one of its functions passed. The gap list names every function whose cell is not passed. Absence of evidence is never `passed`, and a GPU cell is filled only from a GPU record: a manifest claim, CPU vectors or naga validation never fill it.

The lavapipe record names no commit or digest. Its counts belong to a tree only where the `gpu-conformance` check passed on that tree (the check fails when a run differs from the committed record), which this report cannot see. `--require-binding` reports such a record as `stale`.

## Negative controls

`test_feature_evidence.py` copies the inputs into a temporary directory, changes the copy in one way, and requires the change to appear as a gap or as a state other than `passed`; a baseline test requires the affected cells to be `passed` on the unchanged copy.

| Change | Expected |
|---|---|
| a new constructor in `Expr` | an unclassified-operation gap |
| a new fixture function in the WESL without vectors or records | gaps for its features in `rust-cpu`, `rust-mutants` and `gpu-lavapipe` |
| the only GPU run of the nine-parameter function removed from the record | `gpu-lavapipe` of `abi.params.9` and `divrem.select-guard` untested |
| the only mutant class about parameter order removed from the definition and the record | `gpu-mutants` of `abi.params.9` untested |
| that class removed from the record only | `stale` |
| the comparator of the in-place function swapped from the Lean vectors to the Rust target | `gpu-lavapipe` of `array.store-in-place` untested, with the reason |
| the record bound to another commit | every `gpu-lavapipe` cell `stale` |
| a vector row removed after the record was made | `stale` |
| every GPU count removed, and the manifest's GPU claim set to `tested` | `gpu-lavapipe` untested while `rust-cpu` and `wgsl-validate` stay `passed` |
| a mutant class with fewer detections than mutants | `failed` |
| no vector row with a zero divisor | a partition gap |

## Limits

- It is not line or branch coverage, and it is not a proof: a `passed` cell says that a committed source records a passing result, not that the feature is correct on other inputs, programs or devices.
- It reads only the fixtures of `tests/generation` and the records of `tests/gpu-conformance`. The generic lowering theorems of `Evidentc` and the fuzz of `tests/ir-fuzz` (parse and validation of random programs) are not counted; experiments are not read.
- `xorshift32_step` of `tests/generation` is lowered from its own IR, not from `Evidentc.Ir`, so its runs and mutants are not counted for a feature.
- Rust mutants are counted per function; whether one of them targets a feature is not derived.
- The parsers of the Lean and WESL text match the forms these files use today, and are not shown to find every occurrence. A form they do not match drops that feature from the function: the feature's cell then rests on its other functions, or is `untested` when none is left; it never becomes `passed` by that. A file they cannot read stops the report.
- It does not see CI results. Whether the checks that produced the committed sources passed on the evaluated tree is outside the report.
