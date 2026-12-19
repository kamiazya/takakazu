# Inventory: Rust and WGSL guarantees, evidence and policies at 72b0559

Pinned revision: `main` at `72b0559c86ad7262551f2cf4bdb67b9977b800b7`. This inventory only
points at what exists; the technical contracts are those of the cited files and of
[#373](https://github.com/kamiazya/takakazu/issues/373) (compiler layers, inventory in
`docs/compiler-architecture-inventory.md`, made at an earlier revision `b2a087d`),
[#374](https://github.com/kamiazya/takakazu/issues/374) (capabilities, `Evidentc/Backend/`),
[#377](https://github.com/kamiazya/takakazu/issues/377) (conformance, `tests/conformance-harness/`),
[#627](https://github.com/kamiazya/takakazu/issues/627) (feature coverage),
[#517](https://github.com/kamiazya/takakazu/issues/517) (typed capability composition; no
composed provider exists for the `u32` fragment at this revision) and
[#674](https://github.com/kamiazya/takakazu/issues/674) (toolchain and hardware scope). Nothing is
redefined here.

Labels: **proven** (a Lean theorem, named; relative to the stated target AST semantics),
**tested** (a recorded run, finitely many inputs), **assumed** (a reading of a specification that
nothing checks), **unknown**. Theorems were not rebuilt for this study (no `lake build`, for disk
reasons); their axiom reports are the committed ones under `tests/library/axioms/`, which
`tests/library/check.sh` regenerates and compares in the required job `library`. Every report
cited below lists only `propext`, `Classical.choice`, `Quot.sound`; `tests/library/native.txt`
names no theorem (no `Lean.ofReduceBool`).

## Fragment considered

The `u32` families of the shared IR: `Ir.Program` (one result) and `Ir.ArrayProgram` (several
result words, returned or in place), `Evidentc/Ir.lean`. The `f32` and indexed families are
listed where they bear on capability differences only.

## Semantics, contracts and proofs

| Item | Where | Label |
| --- | --- | --- |
| IR semantics `BitVec 32`; `none` is "no value" (trap); no declared failure in the IR | `Evidentc/Ir.lean`; `docs/compiler-architecture-inventory.md` | proven definitions; declared failure absent (open: [#360](https://github.com/kamiazya/takakazu/issues/360)) |
| Rust/WGSL target ASTs, semantics, printers | `Evidentc/Target/Rust.lean`, `Evidentc/Target/Wgsl.lean` | ASTs proven-about; agreement of AST semantics with rustc/WGSL **assumed** (module docs; manifest claims `rust_semantics_faithful`, `wgsl_semantics_faithful` = assumed) |
| Printers produce the AST's meaning | `Rust.lean`, `Wgsl.lean` printers; `tests/generation/printer-check` | **assumed** (`rust_printer_faithful`, `wgsl_printer_faithful` = assumed); parse-back of the reference output **tested** |
| Lowering preserves value | `Ir.Program.toRust_eval`, `Ir.Program.toWgsl_eval`, `Ir.ArrayProgram.toRust_eval`, `Ir.ArrayProgram.toWgsl_eval`, in-place `toRustInPlace_run`, `toWgslInPlace_run` (`Evidentc/Ir/RustLower.lean`, `WgslLower.lean`) | proven (axioms: `tests/library/axioms/Evidentc.Ir.RustLower.txt`, `...WgslLower.txt`) |
| Lowering under each target's own legality only | `Program.toRust_eval_of_legal`, `Program.toWgsl_eval_of_legal` (`Evidentc/Backend/RustLegal.lean`, `WgslLegal.lean`) | proven |
| Check split into IR validity, Rust legality, WGSL legality, losing nothing | `Program.checked_iff_split`, `ArrayProgram.checked_iff_split` (`Evidentc/Backend/Split.lean`, `Array.lean`) | proven |
| Shared pass contract; lowerings as checked passes | `Checked`, `CheckedE`, `Pass.comp` (`Evidentc/Transform/Pass.lean`, `Refusal.lean`); `rustChecked`, `wgslChecked`, `rustChain_eval` (`Transform/Program.lean`) | proven |
| Non-vacuity of each checked lowering | `rustChecked_acceptsSome`, `wgslChecked_acceptsSome` (`Evidentc/Transform/NonVacuous.lean`) | proven (kernel `decide`) |
| Capability table, legalization, diagnostics; availability separate from assurance | `Backend`, `legalize`, `Relation.satisfies_iff_accepts` (`Evidentc/Backend/Capability.lean`); `Adapter.emit_eq_lower` (`Adapter.lean`) | proven; tables declare `exact`/`proven` relative to the assumed AST semantics |
| Capability difference Rust vs WGSL | `rotlZero`, `uselessComparison`, `emptyResults`, `shadowParam` (`Backend/Difference.lean`, `ArrayDifference.lean`) | proven |
| Refusal kinds (`capability`, `precondition`, `evidence`, `internal`), compile time only | `Refusal.Kind` (`Transform/Refusal.lean`), `Diagnostic.kind_*` (`Backend/ToChecked.lean`) | proven |
| Target set is closed (Rust, WGSL); other targets only as `OpenAdapter` without capability table | `Backend.Target`, `Reason`, `Scope` (`Backend/Split.lean`); `OpenAdapter`, `toOpen_accepts_more` (`Backend/Open.lean`) | proven; a gap for a third target (#374) |
| Assurance order of a capability vs claim status | `Assurance.toStatus_greatest`, `status_not_monotone` (`Backend/Status.lean`) | proven |

## Refusals and negative controls

| Item | Where | Label |
| --- | --- | --- |
| False capability declaration, wrong numeric semantics, missing assumption, too-weak relation | `wgslNativeRotation_flagged`, `wgslShiftBy_unconditional_refuted`, `missing_assumption_rejected`, `upToNaN_rejected_for_exact` (`Backend/Negative.lean`) | proven |
| Mismatched composition, missing side condition, rejected legalization | `no_bridge`, `unchecked_wgsl_refuted`, `rustChecked_rejects`, `wgslChecked_rejects` (`Transform/Negative.lean`) | proven |
| Invalid emitted source rejected by the tools | `scripts/check-generated.sh` modes `rust-shift32`, `wgsl-shift32`, `rust-rem0`, `wgsl-rem0`; `tests/ir-fuzz` teeth | tested |
| Mutants of the emitted Rust detected | `tests/generation/mutants.py` (`rust_tests_detect_mutants`) | tested |
| Mutants of the emitted WESL detected on lavapipe | `tests/gpu-conformance/wesl-mutants.py`, record `records/lavapipe.json` | tested (non-required workflow) |

## Toolchain validation and execution

| Item | Where | Environment identity | Label |
| --- | --- | --- | --- |
| Every accepted random program of every family compiles (rustc `-D warnings`) and validates (naga) | `tests/ir-fuzz/check.sh`, required job `ir-fuzz`; 8000 rounds per pull request, 60000 daily | rustc 1.97.1 (`RUST_TOOLCHAIN`), naga-cli 30.0.2 (`NAGA_CLI_VERSION`), `ubuntu-26.04` (`.github/workflows/experiments.yml`) | tested |
| Reference consumer: generated Rust and WESL, committed output compared with regeneration | `tests/generation/check.sh`, required job `generation` | rustc 1.97.1, naga-cli 30.0.2, wesl 0.6.0, x86_64 Linux; values checked by `scripts/tested-claims.py` (a run with other versions fails) | tested |
| Rust output equals the oracle on vectors | `cpu_step_matches_oracle`, `fixture_cpu_matches_oracle` (`tests/generation/expected/manifest.json`) | same | tested; the oracle is the Lean model (`Reference.step`), not independent |
| Independent oracles with a Rust adapter | `tests/conformance-harness` (two-sum, splitmix64; each model's `check_vectors.py` from IEEE 754 or the reference C code) | rustc 1.97.1, required job `conformance-harness` | tested |
| WESL on a Vulkan driver vs the Rust output and Lean vectors | `tests/gpu-conformance/check.sh` (`run.sh`), workflow `gpu-conformance` (not required, path-filtered); record `records/lavapipe.json` dated 2026-12-15 | Mesa 26.2.4 lavapipe (llvmpipe, LLVM 22.1.2), wgpu 30.0.2, wesl 0.6.0, x86_64 Linux | tested on lavapipe; target agreement, not an independent oracle (#377) |
| WGSL SplitMix64 vs Rust and a native `u64` Rust implementation | `tests/gpu-conformance/run-splitmix64.sh` (run by hand), `records/splitmix64.json` dated 2026-12-02 | Mesa 25.2.8 (Ubuntu 24.04 package, LLVM 20.1.2); the current CI image has Mesa 26.2.4 | tested in that environment; **not current** for the CI image |
| `gpu_matches_lean` of the reference crate inside the required job | manifest | no adapter required, no run recorded | unknown |
| Physical GPU execution | none | none | unknown |
| Other CPU architectures for Rust | none | none | unknown |

## Policies that apply

| Policy | Where | What it fixes for a backend |
| --- | --- | --- |
| Claim honesty, no weakening, tested claims bound to recorded versions | `AGENTS.md` ("Tested claims") | evidence identity for tested claims; fail on version drift |
| Placement: eligibility, approval and admission separate; applicability decided by policy; validity and staleness of evidence; lifecycle with `needs revalidation`; Before 0.1 delegation | `docs/placement-policy.md`, `governance/Governance/Lifecycle.lean` | where code goes and who approves; not whether a target is publicly supported |
| Research on branches and draft pull requests | [#604](https://github.com/kamiazya/takakazu/issues/604), [#589](https://github.com/kamiazya/takakazu/issues/589) | research probes do not land on main |
| No warranty; claims are evidence records | `README.md` | no production guarantee is made today |

## What has no record

- No per-fragment support decision or admission record for Rust or WGSL: support follows from the
  project's stated scope (`README.md`: "from Lean mathematics to Rust and WESL") and the
  maintainer's #604 decision ("upstream remains responsible for compiler correctness and target
  conformance").
- No feature-coverage matrix per fragment (#627 open).
- No compatibility or migration statement per fragment; before 0.1 the API may change
  (`docs/placement-policy.md`, "Before 0.1"); #519 open.
- No evidence binding with fail-closed revalidation beyond the tested-claims version check
  (#674 open).
