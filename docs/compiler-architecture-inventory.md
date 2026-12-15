# Compiler architecture: inventory at b2a087d

This is the inventory that [issue #373](https://github.com/kamiazya/takakazu/issues/373) asks for before any boundary is chosen: what the shared compiler, the standard library, the shared scripts and the experiments define today, which layer each piece belongs to, which obligations are shared and which are target-specific, and how the work could be decomposed. It is a snapshot of revision `b2a087d` (main, "Compare the f32 results of the GPU programs with NaN-aware equality (#379)"); every `file:line` below refers to that revision. The exception is [Status at 950c13a](#status-at-950c13a) in section 5, which records the open questions at revision `950c13a` and whose references are to that revision. `Evidentc/Outcomes` is not on revision `b2a087d`, and sections 1 to 4 do not cover it. The document proposes no change to the shared libraries and no placement.

Statements marked **Judgment** are the author's reading; everything else is taken from the code at the cited line, or from a count whose method is given.

## How the inventory was made

- Lean sources were read under `Evidentc/`, `std/` and `experiments/*/`, always excluding `.lake/`, `out/` and `target/`.
- Dependencies between packages come from the `[[require]]` entries of each `lakefile.toml`.
- 45 of the 55 experiments with Lean code `import Evidentc` (the umbrella module), so imports alone do not say which shared module an experiment uses. Consumers were therefore counted by the identifiers that each module defines (for example `ArrayProgram`, `Cost.`, `Template.fill`, `U64.Pair`), searched in the experiment's own `.lean` files. A count is an upper bound on use in proofs and a lower bound on nothing: an experiment that uses a module only through another experiment is not counted.
- Script consumers come from the paths `scripts/<name>` in each experiment's `check.sh`, other shell and Python files, and Rust `#[path = ...]` attributes.

## 1. Inventory

### 1.1 evidentc (`Evidentc/`, about 19,000 lines of Lean, Lean core and evident-std only)

**Computational IR families.** Five program kinds share one expression language for `u32` and one for `f32`:

| Family | Definition | Check | What it is |
|---|---|---|---|
| `Ir.Program` | `Evidentc/Ir.lean:250` (`Expr` `:166`, `Stmt` `:207`) | `Program.checked` `:625` | `u32` parameters, statements (`decl`, `assign`, constant-bound `loop`), one `u32` result; semantics `BitVec 32` |
| `Ir.ArrayProgram` | `Evidentc/Ir.lean:976` | `ArrayProgram.checked`; `inPlaceChecked` `:1071` | several result words, lowered as a returned array or as an in-place update of a state array |
| `Ir.F32Program` | `Evidentc/Ir.lean:1297` (`FExpr` `:1266`, `FWord` `:1258`) | `F32Program.checked` `:1662` | `u32` body, `f32` declarations, one `f32` result; semantics over every `Binary32Ops` |
| `Ir.IndexedProgram` | `Evidentc/Ir/Indexed.lean:105` (`IStmt` `:92`) | `checked` `:547`, `stateChecked` `:554` | one `u32` array updated in place by `load`/`store` at index expressions; indices proven in range (`Expr.inBounds` `:374`, `Expr.bound_sound` `:263`) |
| `Ir.F32IndexedProgram` | `Evidentc/Ir/F32Indexed.lean:69` (`FIStmt` `:58`) | `checked` `:241` | several `f32` arrays, read and written at checked indices (stencils) |

`u64` is not a type of the IR but a modelling pattern of `u32` pairs (`Evidentc/Ir/U64.lean:367`, `Pair`), with the reasons for not adding a type in the module header (`Evidentc/Ir/U64.lean:1-40`). `exp` is an `F32Program` written with the IR's own operations (`Evidentc/Ir/Exp.lean`, `Ir.Exp.program`).

**Target ASTs, semantics and printers.**

| Function form | Rust | WGSL |
|---|---|---|
| one `u32` parameter (`FnDef`) | `Evidentc/Target/Rust.lean:349` | `Evidentc/Target/Wgsl.lean:453` |
| `U32FnDef` | `Rust.lean:360` | `Wgsl.lean:464` |
| `F32FnDef` | `Rust.lean:370` | `Wgsl.lean:474` |
| `ArrayFnDef` | `Rust.lean:381` | `Wgsl.lean:484` |
| `InPlaceFnDef` | `Rust.lean:392` | `Wgsl.lean:495` |
| `IndexedFnDef` | `Evidentc/Target/RustIndexed.lean:77` | `Evidentc/Target/WgslIndexed.lean:80` |
| `FIndexedFnDef` | `Evidentc/Target/RustF32Indexed.lean:63` | `Evidentc/Target/WgslF32Indexed.lean:64` |

Each AST has its own `Expr`/`Stmt` (`Rust.lean:265`, `:291`; `Wgsl.lean:378`, `:403`), its semantics with the assumed language rules written in the module docs (`Rust.lean:33-206`, `Wgsl.lean:32-330`), and a printer (`Rust.lean:207`, `Wgsl.lean:331`). Shared target-side pieces: `Binary32Ops` and the finite binary32 model `Binary32.rne` (`Evidentc/Target/Binary32.lean:111`), the loop iteration `forRange` and block scope (`Evidentc/Target/Loop.lean`), the out-of-range behaviour as a parameter `Oob`/`OobOf` (`Evidentc/Target/Memory.lean:43`, `:83`), the identifier rule `Target.validName` (`Evidentc/Target/Identifier.lean:140`) and the WGSL predeclared names (`Evidentc/Target/WgslPredeclared.lean`).

**Lowerings** (IR to target AST). Each is a total function plus a checked wrapper `toX?` that returns `Except String` and refuses an unchecked program with a fixed message (for example `Evidentc/Ir/RustLower.lean:367-369`).

| Family | Rust lowering and theorem | WGSL lowering and theorem |
|---|---|---|
| `Program` | `RustLower.lean:147`, `toRust_eval` `:356` | `WgslLower.lean:199`, `toWgsl_eval` `:438`, `toWgsl_noConstArith` `:529` |
| `ArrayProgram` (array) | `RustLower.lean:398`, `toRust_eval` `:466` | `WgslLower.lean:580`, `toWgsl_eval` `:618` |
| `ArrayProgram` (in place) | `RustLower.lean:406`, `toRustInPlace_run` `:508` | `WgslLower.lean:589`, `toWgslInPlace_run` `:687` |
| `F32Program` | `RustLower.lean:659`, `toRust_evalF32` `:737` | `WgslLower.lean:844`, `toWgsl_evalF32` `:953` |
| `IndexedProgram` | `IndexedLower.lean:74`, `toRust_run` `:182` | `IndexedLower.lean:246`, `toWgsl_run` `:359` |
| `F32IndexedProgram` | `F32IndexedLower.lean:72`, `toRust_runWith` `:140` | `F32IndexedLower.lean:205`, `toWgsl_runWith` `:272` |

That is six lowering pairs, twelve preservation theorems and six WGSL `noConstArith` theorems. The lowering modules hold about 2,850 lines (RustLower 870, WgslLower 1127, IndexedLower 464, F32IndexedLower 386); the ASTs about 1,300 lines for Rust and 1,600 for WGSL, docs included.

**Rewrites and optimizations**, each proven to preserve the value and composed with the checked lowerings:

| Pass | Where | Main theorems | Consumers (experiments) |
|---|---|---|---|
| constant folding, sharing, Horner for `u32` | `Evidentc/Ir/Rewrite.lean`, `Evidentc/Ir/Horner.lean` | `Expr.eval_fold` `Rewrite.lean:197`, `ArrayProgram.rewrite_eval` `:964`, `rewrite_toRust?_eval` `:1006`, `Program.rewrite_eval` `:1053`, `Expr.eval_horner` `Horner.lean:382` | heat-grid, splitmix64, ir-fuzz |
| power trees and sharing for `f32` (exact) | `Evidentc/Ir/F32Rewrite.lean` | `F32Program.rewrite_evalWith` `:445`, `rewrite_eval` `:461`, `rewrite_toRust?_eval` `:475`, `rewriteDivPow2_eval` `:688` | derive-rayleigh, dimensioned-quantities, exp-f32, two-sum, vector-length, ir-fuzz |
| division by a constant as a rounded reciprocal (changes rounding, opt-in) | `Evidentc/Ir/F32DivRecip.lean` | `F32Program.rewriteDivRecip_eval` `:374`; error bound in `experiments/binary32-real` | derive-rayleigh, binary32-real, ir-fuzz |
| folding and sharing for indexed and in-place programs | `Evidentc/Ir/IndexedRewrite.lean` | `IndexedProgram.rewrite_runWith` `:1014` | heat-grid, ir-fuzz |
| immutable bindings (`let` vs `let mut`) | `Evidentc/Ir/Let.lean` | `execLet_rel` `:385` | every lowering (internal) |
| loop unrolling (relation only, not a pass) | `Evidentc/Ir/Loop.lean` | `Stmt.exec_loop_unroll` `:189` | chip-word (modular-arithmetic imports it) |

Every rewrite returns a record of what it applied (`Log`, `Rewrite.lean:835`) that generators write into the manifest member `rewrites`, which `scripts/rewrites-check.py` compares with the emitted text.

**Cost.** `Evidentc/Target/Cost.lean` counts operations per printed function (`static`, `per_call`), with one function per AST form (`ofRust*` from `:259`, `ofWgsl*` from `:281`) and a manifest member. It is computed on the target ASTs, not on the IR.

**Claims, reports and manifests.**

- `Evidentc/Claim.lean`: `Claim` (`:56`), `BuildProfileClaim` (`:77`), `Level` (`:131`), `claimsJson` (`:92`), `runCheck` (`:215`), over the assurance model of evident-std.
- `Evidentc/Report.lean`: manifest claims with a `Target` (`rust`, `wesl`, `shared`, `:37`) and a `Layer` (`model`, `lowering`, `printing`, `linking`, `execution`, `:52`), parsed back from JSON (`parseManifest` `:140`) into a per-target, per-layer report (`report` `:191`).
- `Evidentc/Fingerprint.lean`: layers with canonical text and SHA-256 (`Layer` `:19`, `fingerprints` `:31`), read by `scripts/required-bump`.
- `Evidentc/Template.lean`: `$name` placeholder filling (`fill` `:16`).
- `Evidentc/ContractTarget.lean`: the representation of each contract predicate in each target (`rustType` `:26`, `weslText` `:30`); the vocabulary has one predicate, `nonzero`.
- `Evidentc/Wesl/Package.lean`: a WESL package model, the layout rule and its checker (`checkLayout_iff` `:278`), linking (`strip_eval` `:877`, `link_standalone` `:920`), and `emittedPackage` (`:1037`), whose signature names the nine functions of `crates/evident-kernels`.

**Consumers of each evidentc module** (experiments whose own `.lean` files use identifiers of the module; method above; the regular expression used for each module is in the appendix):

| Module | Consumers | Notes |
|---|---|---|
| `Claim` | 50 | every experiment with a manifest |
| `Target.Rust` AST | 42 | |
| `Target.Wgsl` AST | 41 | |
| `Target.Cost` | 37 | |
| `Template` | 35 | |
| `Target.Binary32` | 28 | |
| `Ir.Program` (`u32`) | 17 | integer-prng excluded: its `Ir.Program` is its own (below) |
| `Ir.ArrayProgram` | 17 | |
| `Fingerprint` | 16 | |
| `Ir.F32Program` | 14 | |
| `Ir.U64` | 7 | block-scan, decimal, exact-rational, limb-float, prefix-xor, realization-relations, splitmix64 |
| `Target.Memory` (`Oob`) | 7 | |
| `Ir.F32Rewrite` | 6 | |
| `Ir.IndexedProgram` | 4 | heat-grid, integer-sqrt, shape-indexed-matmul, ir-fuzz |
| `Ir.F32IndexedProgram` | 4 | scalar-params, storage-lowering, wave-grid, ir-fuzz |
| `Ir.Rewrite` (`u32`) | 3 | heat-grid, splitmix64, ir-fuzz |
| `Ir.F32DivRecip` | 3 | |
| `Ir.Exp` | 3 | exp-f32, binary32-real, reference-realization |
| `ContractTarget` | 3 | integer-prng, refined-values, refinement-api |
| `Ir.IndexedRewrite` | 2 | heat-grid, ir-fuzz |
| `Ir.Loop` | 1 (+1 import) | chip-word; modular-arithmetic imports it |
| `Report`, `Wesl.Package` | 1 | evident-kernels only |

### 1.2 evident-std (`std/`, Lean core only)

- `std/EvidentStd/Contract.lean`: the contract language: `StatePred` (`:20`, one constructor, `nonzero`), `Contract` (`:36`) and `Contract.Sound`. Used by integer-prng, refined-values, refinement-api, runtime-monitor, metamorphic-relations and contract-vacuity.
- `std/EvidentStd/Assurance.lean`: `Status` (`:87`), `Claim` with premises and assumptions (`:161`), `combineStatus` (`:185`), `derive` (`:194`), `no_silent_weakening` (`:250`), `Requirement` (`:274`), `check` (`:312`) with `check_met_iff` (`:328`), and independent supports (`Support` `:442`, `Conclusion` `:464`, `checkSupports` `:669`). Used directly (`Assurance.`) by contract-vacuity, evident-kernels, integer-prng and realization-relations; every manifest uses it through `Evidentc.Claim`.

### 1.3 Shared scripts (`scripts/`)

| Script | Purpose | Consumers |
|---|---|---|
| `check-axioms.py` | checks `#print axioms` reports (allowed axioms, `--native`, count) | 55 (every experiment with `Axioms.lean`, and the placement-policy self-test) |
| `tested-claims.py` | records observed values and verifies tested claims against them; `teeth` negative control; `same` for committed GPU records | 52 |
| `check-generated.sh` | builds emitted Rust with rustc `-Dwarnings`, validates emitted WGSL/WESL with naga; negative modes `rust-shift32`, `wgsl-shift32`, `rust-rem0`, `wgsl-rem0` | 49 |
| `cost-check.py` | committed static cost vs generated cost vs manifest, with a negative control | 31 |
| `f32_results.rs` | NaN-aware equality of `f32` results, with a self-test | 9 (8 `vectors_cpu.rs` and gpu-conformance, which includes it in 9 binaries) |
| `required-bump` | version bump from layer fingerprints | 7 (the crate experiments and evident-kernels) |
| `rewrites-check.py` | manifest `rewrites` vs declarations in the emitted text | 3 (derive-rayleigh, heat-grid, splitmix64) |
| `identifier-check.py`, `wgsl-predeclared-naga.py` | run rustc/naga on every keyword, reserved word and predeclared name; results recorded in `identifier-check.txt`, `wgsl-predeclared-naga.txt` | 0 (run by hand; not called by any `check.sh`) |
| `experiments-matrix.py`, `lint-experiments.py`, `new-experiment.py`, `placement-collect.py`, `classify-change.py` | CI selection, consistency lint, scaffolding, placement and acceptance governance | CI and placement-policy |

### 1.4 gpu-conformance (`experiments/gpu-conformance`)

A Rust crate (`Cargo.toml`, wgpu `=30.0.2`, wesl `=0.6.0`) with `src/main.rs` (the nine package functions of `crates/evident-kernels`, linked through the WESL package) and 20 binaries under `src/bin/`, one per experiment, each compiling the experiment's generated Rust from its `out/` with `#[path]` and running its WGSL on Mesa lavapipe. 21 committed records under `records/`, written by `record.sh` through `tested-claims.py`. Each of the 21 programs requests its own adapter (`request_adapter`) and builds its own pipeline and dispatch; there is no shared harness module, only the shared comparator `f32_results.rs` (9 binaries). `run.sh` and `run-posterize.sh` run in `.github/workflows/gpu-conformance.yml`, and `run.sh` runs `run-storage.sh` as its last step; the other 17 run scripts (`run-*.sh`) are run by hand, so their records are as recent as their date (`experiments/gpu-conformance/README.md`, section Records).

### 1.5 Experiments

57 directories. Abbreviations for shared checkers: AX `check-axioms.py`, TC `tested-claims.py`, CG `check-generated.sh`, CC `cost-check.py`, RW `rewrites-check.py`, F32 `f32_results.rs`, RB `required-bump`, GR a committed gpu-conformance record. Own checkers: V `vectors_cpu.rs` (compiles the emitted Rust and compares it with vectors printed by the Lean model), P `check_vectors.py` (an independent Python implementation of the model checked against the Lean vectors). "Shared" in the IR column means the families of section 1.1; "own" means the experiment defines a representation and proofs that the shared library does not have.

| Experiment | Frontend / representation it defines | IR it lowers to | Targets emitted | Shared checkers | Own checkers |
|---|---|---|---|---|---|
| adaptive-predicates | geometric predicates over binary32 (mathlib) | none | none (hand-written `prototype/*.rs`) | AX CG TC | V |
| affine-forms | affine forms (`Form`, `TM1`) | none: text written in `Main.lean`, `i32` coefficients | Rust, WESL (hand-written text) | AX CG CC TC | V |
| binary-format | binary floating-point formats (`Format`, `Val`, `Laws`) | none | none | AX TC | V |
| binary32-real | real-valued error model `Binary32Real.Expr` (mathlib) | reads shared `F32Program` (`ofIrProgram`) | none | AX | — |
| block-scan | `Dialect`, `Block`, `Tree`; builds on prefix-xor's statements | shared `ArrayProgram` | Rust, WESL | AX CG CC TC GR | V P |
| bounded-u32 | model function | shared `ArrayProgram` | Rust, WESL (crate) | AX CG RB TC | V P |
| chip-word | model function | shared `Program` (+ `Loop`) | Rust, WESL (crate) | AX CG RB TC | V P |
| complex-pairs | complex arithmetic on binary32 (mathlib) | shared `F32Program` | Rust, WESL | AX CG CC F32 TC | V P |
| contract-shrinking | shrinking problems and verdicts | shared `ArrayProgram` (mutants) | Rust only | AX CG TC | `shrink_cpu.rs` P |
| contract-vacuity | contract specs, witnesses, coverage (evident-std only) | none | none | AX | `mutants.py` |
| conversions | conversion kinds over `Binary32` | none | none (hand-written `prototype/conversions.{rs,wgsl}`) | AX CG TC GR | V |
| crc16 | model function | shared `Program` | Rust, WESL (crate) | AX CG RB TC | V P |
| dct-lifting | lifting steps (`Cyc`), mathlib | shared `ArrayProgram` | Rust, WESL | AX CG CC TC | V, `wesl_eval.py` |
| decimal | decimal formats (`Format`, `DFloat`, `Ctx`) | shared `ArrayProgram` + `U64` | Rust, WESL | AX CG CC TC | V P |
| derive-rayleigh | symbolic relation and solution (`Expr`, `Rel`, `Solution`), finite `FExpr`, `lower` | shared `F32Program` via `irProgramOf` (`DeriveRayleigh/Emit.lean:206`); `F32Rewrite`, `F32DivRecip` | Rust, WESL | AX CG CC RW TC GR | `reference_cpu.rs`, `edge_cpu.rs` |
| dimensioned-quantities | dimension-typed `Expr`, `Model.check` | shared `F32Program` via `Model.toIr` (`Dimensioned/Erase.lean:88`); `F32Rewrite` | Rust, WESL | AX CG CC TC | V, `negative/*.lean` |
| evident-kernels | crate assembly: WESL package, canonical form, scanner | consumes ASTs of six experiments | Rust crate, WESL package | AX CG RB TC GR | `printer-check/` (syn, naga), `link-check/` (wesl), `mutants.py` |
| exact-rational | `Frac`, `ZInt`, `Q` | shared `ArrayProgram` + `U64` | Rust, WESL | AX CG CC TC | V P |
| exact-sum | accumulators (`Acc`, `Tree`) | none | none (hand-written `prototype/exact_sum.{rs,wesl}`) | AX CG F32 TC GR | V P |
| exp-f32 | `Ir.Exp.program` (shared) | shared `F32Program` | Rust, WESL | AX CG CC F32 TC GR | V P |
| failure-outcomes | declared outcomes (`Decl`, `FailureCase`, `Outcome`, `Requirement`, `Semantics.lean:45-67`), macro `declare_outcomes` (`Dsl.lean:40`) | none | none | AX | — |
| fixed-point | formats and plans (`Format`, `Plan` `FixedPoint/Dot.lean:92`) | shared `Program` + `F32Program` | Rust, WESL | AX CG CC TC GR | V |
| float-float | double-word arithmetic | shared `F32Program` | Rust, WESL | AX CG CC F32 TC GR | V |
| forward-dual | `Expr`, `Arith`, `Dual` | shared `F32Program` via `Expr.lower` (`ForwardDual/Defs.lean:129`) | Rust, WESL | AX CG CC F32 TC | V |
| gpu-conformance | — | — | runs WGSL on lavapipe | TC F32 | 20 programs, run scripts, `record.sh` |
| heat-grid | `Params`, `Boundary` | shared `ArrayProgram` + `IndexedProgram`; `Rewrite`, `IndexedRewrite` | Rust, WESL | AX CG CC RW TC GR | V P |
| integer-prng | `Op` (`IntegerPrng/Model.lean:15`) | **own IR** `Instr` (`IntegerPrng/Ir.lean:23`) with own lowerings to the shared `Rust.FnDef`/`Wgsl.FnDef` (`Ir.Program.toRust`, `IntegerPrng/RustLower.lean:40`; `Ir.Program.toWgsl`, `IntegerPrng/WgslLower.lean:43`; theorem `Ir.Program.toRust_eval` `RustLower.lean:105`, checked wrapper `rustStepOf` `:126`) | Rust (step, safe API, host helper), WESL (crate) | AX CG RB TC | `oracle_cpu.rs` and four other Rust programs, `compare_gpu.py`, `run_gpu.mjs` |
| integer-sqrt | model | shared `Program` + `IndexedProgram` | Rust, WESL | AX CG CC TC | V |
| ir-fuzz | random programs of all five kinds | all shared | Rust, WGSL files | CG | `compile.py` |
| iterative-refinement | linear systems (`System`, `Factor`) | none | none (`prototype/*.rs`) | AX CG TC | V |
| limb-float | limb words | shared `ArrayProgram` + `U64` | Rust, WESL | AX CG CC TC | V P |
| log-domain | table, `Val`, `Res` (mathlib) | shared `Program` | Rust, WESL | AX CG CC TC | V P |
| metamorphic-relations | relations (`Spec`, `Entry`) | shared `Program` + `F32Program` | Rust, WESL | AX CG TC | `relations_cpu.rs`, `check_relations.py` |
| modular-arithmetic | residues, CRT (`Poly`, `Case`) | shared `Program` | Rust, WESL | AX CG CC TC | V |
| monoid-scan | `Instance`, `LawfulInstance` | shared `ArrayProgram`, one per instance (`MonoidScan/Kernel.lean:55`) | Rust, WESL; hand-written generic Rust (`generic/monoid_generic.rs`) | AX CG CC TC | V P, probes, `negative/`, `count_ops.py`, `measure.py` |
| ntt-convolution | NTT (`Admissible`, `Case`) | shared `ArrayProgram` | Rust, WESL | AX CG CC TC | V P |
| overflow-policy | `Policy` | shared `Program`, `ArrayProgram`, via expression builders (`OverflowPolicy/Lower.lean:177-190`) | Rust, WESL | AX CG CC TC GR | V P |
| placement-policy | governance checks | — | — | AX (self-test), lint, scaffolding, placement | `assess_checks.py`, `collect_checks.py`, `doc_tables.py` |
| posterize-f32 | mutants | shared `F32Program`; own mutant printers (`PosterizeF32/Mutant.lean:47`) | Rust, WESL | AX CG CC F32 TC GR | V P |
| prefix-xor | model | shared `ArrayProgram` + `U64` | Rust, WESL | AX CG CC TC GR | V P |
| realization-relations | `Realization` (`RealizationRelations/Basic.lean:50`), `Preserves₂`, `IsRounded`, `IsChecked` | reuses overflow-policy's `Program` | none | AX TC | `check_tool_names.py`, `check_examples.py` |
| reference-realization | enclosures of `e^x` (mathlib) | none | none | AX TC | — |
| refined-values | `Refined` (subtype), check erasure | shared `ArrayProgram`, built by hand (`RefinedValues/Kernel.lean:188-210`) | Rust, WESL | AX CG CC TC | V P |
| refinement-api | API entries with evidence | none: templates around integer-prng's ASTs and `ContractTarget` | Rust API (`NonZeroU32`), WESL | AX CG TC | V P, `rounding_cpu.rs`, `reject_u32.rs`, `zero_call.wgsl` |
| runtime-interval | intervals (`Ival`) | none | none (`prototype/*.rs`) | AX CG TC | V |
| runtime-monitor | `Contract`, `Term`, `Atom` translated to IR `Expr` | shared `ArrayProgram` (`RuntimeMonitor/Monitor.lean:393`, `:437`) | Rust, WESL | AX CG CC TC | `monitor_cpu.rs` P `check_observations.py` |
| scalar-params | `ParamProgram` (`ScalarParams/Ir.lean:49`), extending `F32IndexedProgram` | **own extension** with **own target AST forms** `PFnDef` (`ScalarParams/Target.lean:60`, `:107`) and lowering proofs (`ScalarParams/Lower.lean:37-148`) | Rust, WESL | AX CG TC GR | V P, `gather_cpu.rs`, `check_gather.py` |
| shape-indexed-matmul | `Shape` | shared `IndexedProgram`, one per shape | Rust, WESL; hand-written `matrix.rs` | AX CG CC TC | V P, `negative/` |
| splitmix64 | model | shared `ArrayProgram` + `U64`; `Rewrite` | Rust, WESL | AX CG CC RW TC GR | V P |
| storage-lowering | compute `Kernel` over storage buffers and `global_invocation_id` (`StorageLowering/Kernel.lean:76`) | shared `F32IndexedProgram` to **own** `Kernel` (`toKernel?` `StorageLowering/Lower.lean:172`, `toKernel?_dispatch` `Theorem.lean:224`); WGSL text from templates around shared `Wgsl.FIStmt` | WGSL compute entry; Rust loop form | AX CG TC GR | `same_as_wave_grid.py` |
| swar-byte-eq | model | shared `Program` | Rust, WESL | AX CG CC TC GR | V P |
| tile-pattern | model | shared `Program` | Rust, WESL | AX CG CC TC GR | V P |
| two-sum | error-free transforms | shared `F32Program` | Rust, WESL | AX CG CC F32 TC GR | V P |
| vector-length | scaled norm | shared `F32Program` | Rust, WESL | AX CG CC F32 TC GR | V P |
| wave-grid | `Params`, `Coef` | shared `F32IndexedProgram` | Rust, WESL | AX CG CC TC GR | V P, `check_readme.py` |
| xoshiro128-output | model | shared `Program` | Rust, WESL (crate) | AX CG RB TC | V P |
| xoshiro128-state | model | shared `ArrayProgram` (array and in place) | Rust, WESL (crate) | AX CG RB TC | V P |

Summary counts (fact, from the table): 38 experiments emit target code from a shared IR family through the shared lowerings only (37 for Rust and WGSL, contract-shrinking for Rust only; ir-fuzz among them as a fuzzer); integer-prng and scalar-params lower through IR or AST definitions of their own; storage-lowering adds its own WGSL entry-point lowering; evident-kernels assembles the ASTs of six experiments into a crate; 5 experiments (adaptive-predicates, conversions, exact-sum, iterative-refinement, runtime-interval) have hand-written prototype target code only; affine-forms and refinement-api emit hand-written or templated text; 6 experiments emit nothing (binary-format, binary32-real, contract-vacuity, failure-outcomes, realization-relations, reference-realization); gpu-conformance and placement-policy are infrastructure. 42 experiments keep a `vectors_cpu.rs` and 31 a `check_vectors.py`, no two of the latter identical (checked by hash).

### 1.6 Dependencies between experiments

From the `path` entries of the `[[require]]` sections of each `experiments/<name>/lakefile.toml` (`ci.json` `lake-dependencies` and the other forms that `scripts/experiments-matrix.py` reads were not counted). Every experiment with Lean code except contract-vacuity requires evidentc (`../..`); contract-vacuity and integer-prng also require evident-std (`../../std`) directly. 14 require mathlib: adaptive-predicates, binary32-real, complex-pairs, dct-lifting, derive-rayleigh, exp-f32, float-float, forward-dual, iterative-refinement, log-domain, reference-realization, runtime-interval, vector-length, wave-grid.

24 experiments require at least one other experiment; 18 experiments are required by another:

| Required experiment | Required by | Count |
|---|---|---|
| binary32-real | adaptive-predicates, complex-pairs, derive-rayleigh, exp-f32, float-float, iterative-refinement, runtime-interval, vector-length | 8 |
| overflow-policy | conversions, decimal, metamorphic-relations, realization-relations, refined-values, runtime-monitor | 6 |
| integer-prng | chip-word, evident-kernels, refinement-api | 3 |
| fixed-point | dct-lifting, decimal, dimensioned-quantities | 3 |
| refined-values | metamorphic-relations, refinement-api, runtime-monitor | 3 |
| two-sum | float-float, metamorphic-relations, refined-values | 3 |
| bounded-u32 | contract-shrinking, evident-kernels | 2 |
| contract-vacuity | contract-shrinking, runtime-monitor | 2 |
| conversions | realization-relations, refined-values | 2 |
| binary-format | limb-float | 1 |
| block-scan | monoid-scan | 1 |
| chip-word | evident-kernels | 1 |
| crc16 | evident-kernels | 1 |
| exact-rational | limb-float | 1 |
| modular-arithmetic | ntt-convolution | 1 |
| prefix-xor | block-scan | 1 |
| xoshiro128-output | evident-kernels | 1 |
| xoshiro128-state | evident-kernels | 1 |

The 24 requiring experiments, with what they require: adaptive-predicates (binary32-real), block-scan (prefix-xor), chip-word (integer-prng), complex-pairs (binary32-real), contract-shrinking (bounded-u32, contract-vacuity), conversions (overflow-policy), dct-lifting (fixed-point), decimal (fixed-point, overflow-policy), derive-rayleigh (binary32-real), dimensioned-quantities (fixed-point), evident-kernels (integer-prng, chip-word, xoshiro128-output, xoshiro128-state, bounded-u32, crc16), exp-f32 (binary32-real), float-float (binary32-real, two-sum), iterative-refinement (binary32-real), limb-float (binary-format, exact-rational), metamorphic-relations (overflow-policy, two-sum, refined-values), monoid-scan (block-scan), ntt-convolution (modular-arithmetic), realization-relations (overflow-policy, conversions), refined-values (overflow-policy, conversions, two-sum), refinement-api (integer-prng, refined-values), runtime-interval (binary32-real), runtime-monitor (refined-values, overflow-policy, contract-vacuity), vector-length (binary32-real).

**Judgment.** binary32-real (the real-valued error model) and overflow-policy (integer policies written as IR expressions) are already shared libraries in all but location; the realization layer of section 2.3 is where they sit.

## 2. Responsibilities by layer

The layers are those named in issue #373. For each: what is shared, what is experiment-specific, duplicated work, and what Rust and WGSL/WESL each need that the other does not.

### 2.1 Frontend

- **Shared:** nothing that parses or elaborates a model. `failure-outcomes` has the only macro syntax (`declare_outcomes`, `FailureOutcomes/Dsl.lean:40`), and it is checked per declaration by `rfl`, not proven (`Dsl.lean` header).
- **Experiment-specific:** every model is ordinary Lean definitions, and most generators build IR terms by hand in a `Kernel.lean` or `Main.lean` (for example `RefinedValues/Kernel.lean:188` `arr3`, `MonoidScan/Kernel.lean:55` `scanProgram`). Six experiments have a model-side expression language with a translation: derive-rayleigh (`Expr` to `FExpr` to `F32Program`), dimensioned-quantities (`Expr` to `F32Program`, `Model.erase_sound` `Erase.lean:353`), forward-dual (`Expr.lower`), runtime-monitor (`Term.toExpr`), overflow-policy (expression builders), integer-prng (`Op` to its own `Instr`).
- **Duplicated work:** each translation proves its own correspondence theorem against its own evaluator (`DeriveRayleigh/Emit.lean:221` `irProgramOf_evalWith`, `ForwardDual/Defs.lean:191`, `Dimensioned/Erase.lean:157`). They share no notion of environment correspondence or variable binding; each fixes names and parameters by hand.
- **Rust vs WGSL:** nothing at this layer is target-specific today.

### 2.2 Mathematical representation

- **Shared:** `EvidentStd.Contract` (one predicate), `Binary32` as a finite model, `U64` pairs.
- **Experiment-specific:** the domain types (monoids, matrices with shape indices, dimensions, refinements, rationals, intervals, affine forms) live in the experiments. `failure-outcomes` defines failure as part of a specification (`Decl`, first-error precedence, `Semantics.lean:60`), and nothing downstream consumes it.
- **Duplicated work:** none visible as code duplication; the issue is that representation decisions are made by the author of each generator, before the IR (`docs/type-realization.md`, section 3, "The existing concrete approach").

### 2.3 Realization / middle-end

- **Shared:** none in evidentc. What exists is in experiments: realization relations and their composition (`RealizationRelations/Basic.lean:50`, `Preserves₂.comp` `:87`, `IsRounded.comp` `Approx.lean:77`, `IsChecked.comp` `Approx.lean:275`); the four-link chain from domain to tool and the theorem that the end-to-end claim is never `proven` while the tool link is not (`RealizationRelations/Links.lean:94`, `:136`); real-valued error composition for `f32` (`binary32-real`, `Binary32Real.Expr.allowed_rel`); overflow policies (`overflow-policy`); conversions (`conversions/Conversions/Kinds.lean`); fixed-point plans (`FixedPoint/Dot.lean:92`); check erasure (`refined-values`).
- **Experiment-specific choices that are realization decisions:** the `u64` representation as pairs (shared pattern, chosen per model); the format choice in fixed-point and decimal; per-instance and per-shape monomorphization in monoid-scan and shape-indexed-matmul (`docs/type-realization.md`, section 3, table row "Computational IR": "An instance or a shape is an argument of a Lean function that returns a concrete program").
- **Duplicated work:** none of these results is connected to the IR as a pass; each experiment proves its own `program_eval` against its realized value. **Judgment:** this is the layer whose absence most directly forces each model to rebuild its evidence path.

### 2.4 Computational IR

- **Shared:** the five families and their checks (section 1.1). Their semantics are target-neutral (`BitVec 32`, every `Binary32Ops`, every `Oob`).
- **Experiment-specific:** integer-prng's `Instr` (predates or bypasses the shared IR; `IntegerPrng/Ir.lean:23`), scalar-params' `ParamProgram` (scalar parameters on `F32IndexedProgram`, unit `scalar-params/lowering` registered for `evidentc-core` in `governance/units.json`), storage-lowering's `Kernel` (unit `storage-lowering/lowering`, also `evidentc-core`).
- **Fact with architectural consequence:** the IR checks are the conjunction of both targets' legality rules, not IR well-formedness alone. `Expr.checked` (`Evidentc/Ir.lean:448-460`) requires the left operand of `+`, `-`, `*`, shifts and rotations to read a variable (`hasVar`, `:352`) because rustc cannot type a method call on an untyped literal (E0689, `Rust.lean:74`) and because WGSL makes an overflowing const-expression an error (`Ir.lean:434`); it refuses some comparisons because rustc's `unused_comparisons` lint rejects them (`Ir.lean:444-445`); names must pass `Target.validName`, the union of Rust and WGSL keywords, reserved words and WGSL predeclared names (`Identifier.lean:140`). **Judgment:** this is target legalization folded into the IR. A third target would either shrink the fragment for every target (adding its restrictions to the same check) or need a separate per-target legality predicate, which is the capability boundary #374 asks for.
- **Rust vs WGSL:** `u64` stays out of the IR because WGSL has none (`U64.lean:1-40`); rotation is in the IR, and WGSL, which has no rotation operator, gets it as two shifts (`Ir.rotateLeft_eq_xor`, used at `WgslLower.lean:324`), valid only for `0 < k < 32`, which is one of the conjuncts of `Expr.checked`.

### 2.5 Target legalization

- **Shared:** the checks above, used as the precondition of every lowering theorem; diagnostics are one fixed string per family (`Ir.Program.uncheckedMessage`, used at `RustLower.lean:369`). There is no record of which rule failed, no notion of "unsupported by this target" versus "invalid program", and no capability vocabulary.
- **Experiment-specific:** storage-lowering's per-cell check (`toKernel?`, `Lower.lean:172`), scalar-params' `ParamProgram.checked` (`ScalarParams/Ir.lean:122`), integer-prng's `ShiftsBelow` (`IntegerPrng/Ir.lean:39`).
- **Duplicated work:** each experiment-specific lowering re-establishes name validity and bounds for its own forms.

### 2.6 Backend (AST, printer, emission, packaging)

- **Shared:** the two ASTs, printers, cost, the WESL package model.
- **Experiment-specific:** the text around the functions: doc comments, module headers, host code, the Rust API with `NonZeroU32` (integer-prng `Main.lean:42-67`, refinement-api), WESL entry points (storage-lowering templates, `StorageLowering/Kernel.lean:146-155`), and each experiment's command-line generator (`lake exe generate rust|wesl|manifest|vectors|cost|check`; counted as `Main.lean` files with at least one match arm whose pattern starts with that subcommand: `manifest` 50, `vectors` 44, `rust` 42, `wesl` 40, `cost` 30, `check` 30; files with several arms for one subcommand, such as dimensioned-quantities' `["rust", model]` and the three `rust` arms of refinement-api, count once; about 13,200 lines of `Main.lean` in total).
- **Model-specific code in the shared core:** `Evidentc.Wesl.emittedPackage` (`Evidentc/Wesl/Package.lean:1037`) takes exactly the nine functions of `crates/evident-kernels` as parameters and names them. **Judgment:** this belongs to the crate's assembly, not to a backend interface.
- **What each target needs that the other does not** (facts with references):

| Need | Rust | WGSL/WESL |
|---|---|---|
| integer arithmetic spelling | `wrapping_add`/`_sub`/`_mul` methods, receiver must be typed (`Rust.lean:66-88`) | native `+`, `-`, `*`; const-expressions must not overflow (`WgslLower.lean:529` `toWgsl_noConstArith`) |
| rotation | `rotate_left` | none; `(a << k) ^ (a >> (32 - k))` (`WgslLower.lean` header) |
| shift by an expression | panics (debug) or masks (release) at 32 or more (`Rust.lean:59-60`, `:79`) | taken modulo 32 at run time; a const shift of 32 is an error |
| division by zero | panics; constant zero rejected by `unconditional_panic` (`Rust.lean:44-51`) | shader-creation error for a constant, `a` or `0` at run time (`Wgsl.lean:48-55`) |
| out-of-range index | panics (`Oob.trap`) (`Memory.lean:13`) | an outcome set left open by § 6.5.7, a parameter `Oob` (`Memory.lean:13-19`) |
| `u64` | native, unused (pairs instead) | absent |
| mutability lints | `let` vs `let mut` under `-D warnings` (`Ir/Let.lean`, `execLet_rel` `:385`) | none |
| identifiers | keywords and reserved words of Rust | keywords, reserved words and predeclared names (`WgslPredeclared.lean`) |
| index type | `as usize` cast, counted in cost (`Cost.lean` header) | `u32` index |
| refinement in the signature | `NonZeroU32` (`ContractTarget.lean:26`) | a comment only (`ContractTarget.lean:30`) |
| floating point | IEEE binary32 with round-to-nearest-even assumed, no FMA contraction (`Rust.lean:144-160`) | no rounding mode, division to 2.5 ULP, subnormal flushing, ignored zero signs, Finite Math Assumption, reassociation and fusion allowed (`Wgsl.lean:248-305`) |
| build profiles | bits may differ between `debug` and `release` (`BuildProfileClaim`, `Claim.lean:77`) | none |
| packaging and linking | Cargo crate | WESL package layout, import and linking model (`Wesl/Package.lean`); the real linker assumed (`Evidentc.lean` header) |
| execution model | function call | compute entry points, storage buffers, invocations and their order (storage-lowering), uniformity (`Wgsl.lean:129-157`) |

### 2.7 Assurance

- **Shared:** the claim model and requirement check (evident-std, `Evidentc.Claim`), fingerprints, the per-target/per-layer report (one consumer), `check-axioms.py`, `tested-claims.py`, `check-generated.sh`, `cost-check.py`, `rewrites-check.py`, `f32_results.rs`, the gpu-conformance records.
- **Experiment-specific:** each manifest is written by hand in its `Main.lean`. The target assumptions are restated per experiment as separate claims with their own wording, not referenced from one place. Number of experiments whose own Lean files define a claim with that id (an anonymous-constructor literal `⟨"id"`, outside `.lake/`), evident-kernels excluded because its manifests collect the claims of the six crate experiments: `wesl_output_validates` 40, `rust_output_parses` 40, `rust_semantics_faithful` 32, `wgsl_semantics_faithful` 30, `rust_lowering_exact` and `wgsl_lowering_exact` 20 each, `wgsl_printer_faithful` 16, `rust_printer_faithful` 15. For example, crc16's `rust_lowering_exact` restates the whole scope of `Ir.Program.checked` in prose (`experiments/crc16/Main.lean:58-68`).
- **Duplicated work:** 42 `vectors_cpu.rs` and 31 distinct `check_vectors.py`; 20 GPU programs with their own adapter and dispatch code; per-experiment rules in 51 `tested-claims.txt` files.
- **Only one experiment tests printer faithfulness** (evident-kernels `printer-check/`, parsing the printed text back with syn and naga for the nine crate kernels); everywhere else it is an `assumed` claim (for example crc16 `rust_printer_faithful`).
- **WGSL execution in CI:** only `run.sh` (with `run-storage.sh`) and `run-posterize.sh` of gpu-conformance run in a workflow; dct-lifting interprets its printed WESL in Python (`wesl_eval.py`). Every other experiment validates its WGSL with naga only.

## 3. Shared and target-specific obligations

Each row: where the obligation is stated, and what kind of evidence stands behind it. "Proven" names the theorem; "assumed" means a claim of status `assumed` in the manifests.

| Obligation | Statement in the IR (shared) | Rust | WGSL | Evidence |
|---|---|---|---|---|
| wrapping `+`, `-`, `*` | `BitVec 32` semantics (`Ir.lean` header) | `wrapping_*` | native wrap at run time; no const-expression arithmetic | lowering theorems (proven); `noConstArith` (proven); language rules assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`) |
| shift amount | constant `k < 32`, or `Expr.below32` (`Ir.lean:375`, `below32_eval` `:684`) | must not reach 32 (profile-dependent otherwise) | must not reach 32 (taken mod 32) | proven bound; negative controls `rust-shift32`, `wgsl-shift32` in `check-generated.sh` (tested) |
| divisor not zero | `Expr.nonZero` (`Ir.lean:364`, `nonZero_eval` `:655`) | panic otherwise | error or `a`/`0` otherwise | proven bound; `rust-rem0`, `wgsl-rem0` (tested) |
| checked or saturating overflow as a value | not in the IR; written as `[value, ok]` words (`OverflowPolicy/Lower.lean:183`) | — | — | proven per policy in overflow-policy |
| declared failure, precedence | not in the IR; specification only (`failure-outcomes`) | no `Option`/`Result` in the AST (`docs/type-realization.md` section 3) | — | none downstream |
| index in range | `Expr.inBounds` (`Indexed.lean:374`), `runWith_eq_run` (`Indexed.lean:991`, `F32Indexed.lean:365`) | panic = `Oob.trap` | any `Oob` outcome | proven for every `Oob` |
| binary32 operations | semantics over every `Binary32Ops`, IR's instance `Binary32.rne` | RNE assumed, no FMA | allowed results wider than RNE (`Wgsl.lean:248-305`) | lowering proven for every interface; per-target agreement assumed; WGSL tolerance proven only for derive-rayleigh under an assumed error model (`sky_cpu_gpu`, `DeriveRayleigh/ErrorBound.lean`; claim `wgsl_error_model`, `ErrorBound.lean:36`) |
| NaN results | one quiet NaN in the model; any NaN on targets (`Binary32.lean:43-61`) | any bits | any bits, or indeterminate under Finite Math | comparison up to NaN (`f32_results.rs`, tested) |
| division by a power of two as a multiplication (`rewriteDivPow2`) | part of `F32Rewrite`; exact in `Binary32.rne`, not over every interface (`Evidentc.lean:140-147`) | same bits as the original under RNE | "can only narrow the results allowed" (division within 2.5 ULP, multiplication correctly rounded): an argument by hand in the module, not a theorem (`Evidentc.lean:144-146`) | proven in RNE (`F32Program.rewriteDivPow2_eval`, `F32Rewrite.lean:688`); the WGSL side is a hand argument |
| division by a constant as a multiplication by the rounded reciprocal (`rewriteDivRecip`) | separate, opt-in (`F32DivRecip.lean`); changes the rounding, also in RNE | results differ from `x / c` on some inputs | the same, on top of WGSL's own freedom | proven only that the rewritten program computes `divRecipResult`, each replaced `x / c` as `x * rne(1/c)` (`F32Program.rewriteDivRecip_eval`, `F32DivRecip.lean:370-376`); the change of the error proven over ℝ in binary32-real (`Binary32Real.mul_recip_err` and siblings) |
| control-flow uniformity | constant-bound loops only | — | argued against the specification, "not proven and not tested", naga does not check it (`Wgsl.lean:129-157`) | none |
| order of invocations, data races | — | — | assumed sequential interleaving (`StorageLowering/Kernel.lean:39-46`) | proven for every order of whole invocations (`toKernel?_dispatch`); race freedom assumed |
| identifiers | `Target.validName` (`Identifier.lean:140`) | keywords | keywords, reserved, predeclared | lists recorded by hand-run scripts (`identifier-check.txt`, `wgsl-predeclared-naga.txt`) |
| lint-clean output | `let` choice (`execLet_rel`), comparison rule (`Ir.lean:444`) | `-D warnings` | — | proven value preservation; `check-generated.sh` self-test (tested) |
| contract predicates | `StatePred.holds` | type `NonZeroU32` | comment only | text not checked by proof (`ContractTarget.lean` header) |
| printed text is the AST | — | assumed | assumed | tested for nine kernels only (evident-kernels printer-check) |
| linking | — | — | `Wesl/Package.lean` model; real linker assumed | proven on the model; link-check (tested) |

**Judgment.** The obligations divide into three kinds: (i) value preservation from IR to AST, proven once per family and target and reused by every model; (ii) preconditions that make the target defined, proven as syntactic bounds in the shared check; (iii) target semantics, printer and tool behaviour, assumed and restated per experiment. Only (i) and (ii) are shared contracts today, and (ii) is shared by being the union of both targets' rules.

## 4. Alternative decompositions

Facts used in this section are cited above; the costs and falsifiers are judgments.

### (a) Keep the current IR families; add a thin common contract per lowering

What exists: `Binary32Ops` and `Oob` already make the IR semantics parametric in what differs between targets, and the twelve lowering theorems share one shape (`checked` program, every argument, value preserved). A contract would state, per family: the source semantics, a target-specific legality predicate (split out of `checked`), the target AST semantics, the preservation theorem, and the named target assumptions as claim references instead of prose.

- Cost here: splitting `Expr.checked` into IR well-formedness plus one legality predicate per target, then restating twelve theorems against the split; one claim-reference format so that `rust_semantics_faithful` and its siblings come from one place; a typed diagnostic in place of `uncheckedMessage`. No change to the families or their consumers.
- Third target: one AST, printer and up to six lowering pairs, at roughly the size of one current target (Judgment: about 3,000 Lean lines on the evidence of section 1.1), and only for the families it supports.
- Falsified if: a third target needs a semantic parameter that cannot be expressed as an instance of the existing interfaces (for example a typed failure result, or an integer type that is not `BitVec 32`), so that the contract has to change for every family; or if the split legality predicates cannot be proven independent (the preservation proof for one target needs another target's rule).

### (b) One universal IR

Replace the five families by one IR with types, arrays, scalar parameters and failure.

- Cost here: re-proving the twelve lowerings and all rewrites against the new IR, and migrating the 38 generators that use the shared families; the issue excludes a mandatory universal IR and a wholesale rewrite. The existing families differ in their environments (`Env` with mutability; separate `f32` environments; arrays), and their proofs depend on those differences (`execLet_rel`, `runWith_eq_run`).
- Falsified (as a better choice) if: the union of families needs more case analysis per lowering than the families have together; or a target supports only a fragment and must reject most constructors anyway, which reintroduces fragments.
- **Judgment:** not justified by anything in the inventory; the families are already the fragments a capability interface would need.

### (c) Dialects with legalization (an MLIR-like structure, implemented in Lean, no LLVM/MLIR dependency)

Treat each family as a dialect; add target-legal dialects (for example a Rust-legal and a WGSL-legal `Program`, `scalar-params`' `ParamProgram`, storage-lowering's `Kernel`) and legalization passes between them, each a verified transformation with a contract.

- What exists: storage-lowering is already a legalization from `F32IndexedProgram` to a WGSL execution model; `U64` pairs are a legalization of `u64` done by hand; the `let`/`let mut` choice is a legalization proven in `Let.lean`.
- Cost here: a pass interface with typed source and target, preserved properties and side conditions (overlaps with #376), plus a registry of which dialect a target accepts; each new dialect needs its own semantics.
- Falsified if: the legal dialects of Rust and WGSL turn out to be the same set of terms for every family in use (then the extra level adds nothing over (a)); or if composing a legalization with a rewrite needs facts about both that no pass contract can state locally.

### (d) Baseline: per-model direct lowering

The status of integer-prng, affine-forms and refinement-api: each model lowers or prints on its own. It is the most expensive to extend (each target multiplies per model) and the weakest where text is hand-written (no lowering theorem; `docs/type-realization.md` section 3, last row of the boundary table). Kept here as the baseline to measure against.

**Judgment on the comparison.** (a) is the smallest change and is compatible with (c): a legality predicate per target is a degenerate legalization. Whether (c) is worth its cost depends on evidence that (a) cannot produce: a target whose legal fragment is not a subset of an existing family. The third-target probe (#378) is the cheapest way to get that evidence.

## 5. Open questions and suggested slices

### Open questions

1. Can `Expr.checked` be split into IR well-formedness and per-target legality without changing any existing generated output? Which of its conjuncts are needed by the preservation proofs and which only by the tools (lints, const-expression rules)?
2. Where should a typed failure live: as a sixth family, as an output convention on the existing ones (as overflow-policy does with `[value, ok]`), or only at the frontend (`failure-outcomes`) with a realization to words?
3. Can the target assumption claims (`rust_semantics_faithful` and siblings) be referenced by id from one shared source, and would the requirement checker of evident-std then compose them through `derive`, as realization-relations does for its four links?
4. Should realization relations (`realization-relations`) and error models (`binary32-real`) become pass contracts on IR terms, or stay as theorems that each model applies?
5. Which parts of gpu-conformance are a harness (adapter, buffers, dispatch, record) and which are per model (inputs, comparator, tolerance)? Can its records stay the format that `tested-claims.py` verifies?
6. Does `emittedPackage` move to evident-kernels, or does the backend interface get a generic package assembly?
7. Which units already registered for `evidentc-core` (`scalar-params/lowering`, `storage-lowering/lowering`, `failure-outcomes/semantics`, `overflow-policy`, `conversions`, `realization-relations`, `binary-format`, `tile-pattern/sub` in `governance/units.json`) would a common interface subsume, and which would it consume?

### Status at 950c13a

This subsection records, for each open question above, what is known at revision `950c13a` (main, "target-capabilities: a relation satisfies another exactly when it accepts no pair the other rejects (#397)"). Every `file:line` in it refers to that revision, not to `b2a087d`. The questions are left as they were written. A status is one of: **answered** (the evidence on main settles the question), **partly** (some of it is settled; what remains is named), **open** (nothing on main answers it), **unknown** (it could not be decided from what was read). Results that exist only on branches not merged into main are listed apart under [Not on main yet](#not-on-main-yet) and are not counted in any status. Experiments are cited by their README unless a theorem is named; a destination is the one proposed in `governance/units.json`, and proposing a destination moves nothing.

| Question | Status at 950c13a | Main evidence |
|---|---|---|
| 1. Split of `Expr.checked` | partly | target-capabilities |
| 2. Where a typed failure lives | partly | failure-outcomes, failure-execution, batch-failures |
| 3. Target assumption claims by id | open | target-capabilities names them as strings only |
| 4. Realization relations and error models as pass contracts | partly | transform-composition |
| 5. gpu-conformance: harness and per-model parts | partly | conformance-harness |
| 6. `emittedPackage` | open | none |
| 7. Units proposed for `evidentc-core` | partly | table below |

1. **Partly.** The experiment target-capabilities ([#374](https://github.com/kamiazya/takakazu/issues/374)) splits the check of `Ir.Program` and `Ir.ArrayProgram` into IR validity and per-target legality, with one reason code per conjunct, and proves the split exact: `Expr.checked_iff_split` (`experiments/target-capabilities/TargetCapabilities/Split.lean:308`), `Program.checked_iff_split` (`Split.lean:404`), `ArrayProgram.checked_iff_split` (`Array.lean:92`). Its README table (`experiments/target-capabilities/README.md:32-53`) says which reasons a lowering theorem takes as hypotheses (`Reason.semantic`, `Split.lean:141`) and which only the tools need; the per-target theorems `Program.toRust_eval_of_legal` (`RustLegal.lean:183`) and `Program.toWgsl_eval_of_legal` (`WgslLegal.lean:208`) use only their own target's legality. Output: for every checked program the adapters emit the AST of the existing lowering (`rustAdapter_emit_checked`, `wgslAdapter_emit_checked`, `Adapter.lean:210`, `:216`), and target-capabilities-models proves the AST equal on the three functions of xoshiro128-output and tile-pattern; it compares printed text only through the same printers, not with the files the generators emit (its README, section Result). Third phase, after the third-target probe ([#378](https://github.com/kamiazya/takakazu/issues/378)): the shift and rotation amount bounds are no longer in the IR validity but in the legality of Rust and of WGSL (`Scope.rustAndWgsl`; `Difference.shiftFar_irValid`, `Difference.lean:85`). What remains: only sufficiency is proven; that a reason marked as needed is necessary is shown only for `wgslRotationEmulation` (`Negative.wgsl_rotation_zero_refuted`, `Negative.lean:60`) and, for `ArrayProgram`, `wgslEmptyArray` and `wgslRedeclaration` (`ArrayDifference.lean:55`, `:75`). `F32Program` and the indexed families are not split (README, section Scope). `Evidentc/Ir.lean` and `Evidentc/Ir/` did not change since `b2a087d` (`git diff b2a087d 950c13a`; under `Evidentc/` only `Evidentc/Outcomes.lean`, `Evidentc/Outcomes/Dsl.lean` and `Evidentc/Target/Binary32.lean` changed, with `Evidentc.lean`): `Expr.checked` (`Evidentc/Ir.lean:448`) and `Program.checked` (`Ir.lean:625`) are as before, and no generator emits through the adapters. The change "a relation satisfies another exactly when it accepts no pair the other rejects" ([#397](https://github.com/kamiazya/takakazu/pull/397)) does not bear on this question: it concerns the relation a capability provides to a request (`Relation.satisfies`, `experiments/target-capabilities/TargetCapabilities/Capability.lean:111`), not the legality that `legalize` enforces, which is fixed by the target.
2. **Partly.** On main the failure semantics lives in the evidentc library: the commit "Move the failure outcome semantics into the evidentc library ([#380](https://github.com/kamiazya/takakazu/pull/380))" moved the modules of failure-outcomes to `Evidentc/Outcomes.lean` and `Evidentc/Outcomes/Dsl.lean` (declared outcomes and their check, no lowering). failure-execution gives a separate small `u32` language whose runs keep declared outcomes, abnormal events and exhausted fuel apart, proven sound against those declarations (`Realizes.exec`, `experiments/failure-execution/FailureExecution/Certify.lean:54`); it has no lowering to the IR or the target ASTs (its README, Unknown). batch-failures realizes a batch with two declared failures as status and value words, a bit mask and a sentinel in one `u32` array of the existing indexed family, preserved by the Rust and WGSL lowerings (`lowered_batch`, `experiments/batch-failures/BatchFailures/Lowering.lean:580`). So main has the frontend option (a specification in the library) and one realization as an output convention on an existing family, as overflow-policy does; no sixth family was built or compared. What remains: a typed failure result in a target AST (Rust `Option`/`Result`, which failure-execution lists as deferred), lowering of failure-execution's language, concurrent batches, and the choice among the three options.
3. **Open.** target-capabilities records the target assumptions of each capability as a list of names (`assumptions : List String`, `experiments/target-capabilities/TargetCapabilities/Capability.lean:142`), and `legalize` rejects a program whose capability relies on a name the environment does not grant (`legalize_rejects_missing_assumption`, `Capability.lean:468`). The names are strings inside that experiment, not ids from one shared source, and it records evidence by name only without checking that it exists (its README, What is proven, tested and assumed). It defines its own `Assurance` and does not use evident-std's `derive`; no experiment on main composes the target assumptions through `derive`.
4. **Partly.** transform-composition ([#376](https://github.com/kamiazya/takakazu/issues/376)) states a pass contract with an input relation and an output relation (`Pass`, `experiments/transform-composition/TransformComposition/Pass.lean:51`) whose composition composes the relations (`Pass.comp`, `Pass.lean:66`), in the way realization-relations composes realizations, without requiring that package. Its instances are the `u32` rewrite and the Rust and WGSL lowerings, all exact. What remains: approximate passes, the composition of error bounds, and any use of realization-relations or binary32-real are not shown (its README, Scope and what is not shown); the contract did not shorten the proofs in this phase, and whether it reduces the work of a new pass is not measured.
5. **Partly.** conformance-harness ([#377](https://github.com/kamiazya/takakazu/issues/377), proposed for test-infrastructure) splits a conformance check into a test specification and an independent oracle per model, an invocation adapter per target and model, and a shared comparison, verdict (`verdict`, `experiments/conformance-harness/ConformanceHarness/Verdict.lean:78`) and record, with the tolerance as a comparator contract of the specification. It shows this for a Rust target on two-sum and splitmix64, reuses `scripts/f32_results.rs`, and records its runs with `scripts/tested-claims.py` plus its own `verify_record.py`. What remains: a WGSL or GPU adapter is unknown (claim `not_shown`); `experiments/gpu-conformance` is unchanged since `b2a087d`, so the split of its own programs (adapter, buffers, dispatch) and whether its records keep their format are not answered. Since [#397](https://github.com/kamiazya/takakazu/pull/397), target-capabilities defines a relation as the set of pairs of binary32 results it accepts (`Relation.accepts`, `Capability.lean:102`), with the definitions of NaN and distance of the comparator contracts `exact-bits`, `nan-equal` and `ulps:K` repeated, and proves that a relation satisfies another exactly when it accepts no pair the other rejects (`Relation.satisfies_iff_accepts`, `Capability.lean:650`); `exact` no longer satisfies a tolerance in ulps, since two equal NaNs are accepted by `exact` and rejected by every `boundedUlps` (`Relation.exact_nan_not_boundedUlps`, `Capability.lean:621`). This aligns the two vocabularies of guarantees but does not change the status: the definitions are repeated, not shared, and that they equal those of conformance-harness is checked by reading, not proven (the README of target-capabilities); conformance-harness does not use them.
6. **Open.** `Evidentc.Wesl.emittedPackage` is still at `Evidentc/Wesl/Package.lean:1037`, with the same signature; `Evidentc/Wesl/` did not change since `b2a087d`, and no experiment on main or on the branches below gives a generic package assembly. *Later:* the crate `crates/evident-kernels` was retired in "Retire the evident-kernels crate and its experiment" ([#622](https://github.com/kamiazya/takakazu/pull/622)); `emittedPackage`, which named its functions, was removed after it. That does not answer the question: `Package.ofKernels`, which already existed at these revisions, remains, and no backend interface assembles a package.
7. **Partly.** The table below classifies the units of `governance/units.json` at `950c13a` that list `evidentc-core` among their destinations, all of them (the list has grown since the question was written). "The interfaces" are those on main that are proposed for `evidentc-core` as a common interface: the capability interface of target-capabilities (`Backend`, `Adapter`, `OpenAdapter`) and the pass contract of transform-composition. Both are instantiated on the `u32` family `Ir.Program` only (target-capabilities also splits `Ir.ArrayProgram`, without an adapter). A unit is **subsumed** when an interface replaces it, **consumed** when an interface works on it as it is, **not related** when neither the unit nor the interfaces refer to each other and its subject is outside what the interfaces state, and **unknown** when the answer depends on an extension of the interfaces that nothing on main shows. No unit is shown to be subsumed.

| Unit | Classification | Evidence at 950c13a |
|---|---|---|
| `binary-format/package` | unknown | a floating-point model of several formats; the interfaces have no `f32` instance |
| `binary-format/model` | unknown | as above |
| `tile-pattern/sub` | consumed | `Ir.Expr.sub` (`Evidentc/Ir.lean:184`) is an IR operation: target-capabilities gives it its reasons (`Split.lean:247`), the pass instances cover every checked `Ir.Program` |
| `overflow-policy/package` | consumed (its `Ir.Program` programs); unknown (its `Ir.ArrayProgram` programs) | it adds no IR operation and writes each policy as a checked program of the shared IR, `Ir.Program` or `Ir.ArrayProgram` (`experiments/overflow-policy/README.md:29`, `OverflowPolicy/Programs.lean:125`); the adapters and the pass instances work on every checked `Ir.Program` (`Adapter.lean:210`, `:216`), while `Ir.ArrayProgram`, which holds the `[value, ok]` words of question 2, has a split check but no adapter and no pass instance. Unlike `tile-pattern/sub`, which is an IR operation the interfaces give reasons to, this unit is programs written with existing operations |
| `conversions/package` | unknown | no interface refers to it |
| `realization-relations/package` | unknown | `Pass.comp` composes relations in the same way without requiring it (`Pass.lean:66-70`); approximate passes not shown (question 4); its links to the Rust and WGSL ASTs use a checked `Ir.Program` of overflow-policy (`experiments/realization-relations/RealizationRelations/Links.lean:17`), which the interfaces would consume, but the realizations themselves are not related to them on main |
| `storage-lowering/lowering` | unknown | a lowering of the indexed `f32` family; target-capabilities excludes the indexed families (its README, Scope) |
| `failure-outcomes/semantics` | not related | its modules are in `Evidentc/Outcomes.lean`; neither interface refers to failures, and transform-composition lists failure precedence as not shown (question 2) |
| `scalar-params/lowering` | unknown | a lowering of `f32` indexed programs with parameters; outside the families the interfaces are typed on |
| `target-capabilities/package` | (one of the interfaces) | the capability interface itself |
| `transform-composition/package` | (one of the interfaces) | the pass contract itself; it does not require target-capabilities (its README, Scope) |
| `batch-failures/semantics` | not related | batch observations over `Evidentc.Outcomes`; no lowering in this unit |
| `failure-execution/analysis` | not related | its own language and analysis; no lowering to the IR |
| `model-frontend/package` | consumed (its output) | its checked translation returns only checked `Ir.Program`s (`Model.toChecked_checked`, `experiments/model-frontend/ModelFrontend/Translate.lean:187`), which the adapters and the pass instances accept; on main it reaches Rust and WGSL through the existing checked lowerings (`Model.toRust_eval`, `Translate.lean:215`), not through the interfaces, and the interfaces do not use the frontend itself |
| `batch-failures/lowering` | unknown | uses the indexed family and its checked lowerings (`Lowering.lean:580`), which the interfaces do not cover |

What remains for question 7: whether the interfaces, once extended to the `f32` and indexed families and to approximate relations, would consume or subsume the units marked unknown.

#### Not on main yet

These results are on branches that are not merged into main at `950c13a`. They are not counted above.

- end-to-end-request ([PR #396](https://github.com/kamiazya/takakazu/pull/396); read at its head `6a8d9da` when this was written): a compilation request that composes the model frontend, the pass contract, the open adapters and the comparator contracts, with an end-to-end theorem composed from their theorems; it evaluates the WGSL ASTs in Lean with the harness's verdict, not on a GPU (questions 5 and 7: on that branch `model-frontend/package` is composed with both interfaces). It reports that `OpenAdapter` has no field for a guarantee weaker than exact equality.
- reuse-measurement (experiment end-to-end-reuse; read at its head `816db0f` when this was written): the request applied to integer-prng and crc16, with splitmix64 and two-sum refused by the frontend; it counts declarations before and after.
- failure-execution-kernels (read at its head `046b366` when this was written): kernels certified against the declarations of failure-outcomes, and an expression fragment related to the IR and the Rust and WGSL ASTs; it shows that the Rust AST evaluates both branches of `if`, so a lazy guard has no value in it (question 2).

### Suggested order of slices

Each slice can be evaluated on its own and maps to one child issue.

1. **Backend and capability interface ([#374](https://github.com/kamiazya/takakazu/issues/374)).** Split the legality of `Program` and `ArrayProgram` per target, with typed diagnostics, and restate their four lowering theorems; demonstrate on two models with a capability difference (splitmix64 with `U64`, two-sum with WGSL's floating-point scope). Success: byte-identical output, unchanged consumers, a partial backend that rejects an unsupported family with a typed reason.
2. **Third-target probe ([#378](https://github.com/kamiazya/takakazu/issues/378)), early and small.** Run it against the draft interface of slice 1 with integer-prng, overflow-policy and a refined nonzero input, as the issue describes. Its purpose is to falsify slice 1's interface (decomposition (a)) before more is built on it; a negative result points to (c).
3. **Common conformance ([#377](https://github.com/kamiazya/takakazu/issues/377)).** Factor the GPU harness and the vector comparison (`vectors_cpu.rs`, the gpu-conformance programs) into shared adapters with the existing comparator `f32_results.rs` and the existing record format, starting with two models that already have GPU records (two-sum, splitmix64). It can run in parallel with slice 1, since it needs only the emitted files.
4. **Verified pass composition ([#376](https://github.com/kamiazya/takakazu/issues/376)).** Give the existing rewrites (`Rewrite`, `F32Rewrite`, `F32DivRecip`, `IndexedRewrite`) and the lowerings a common pass contract, with the exact/approximate distinction that `F32DivRecip` already makes; reuse `realization-relations` and `binary32-real` for the approximate case. It depends on slice 1 for the legalization step.
5. **Frontend ([#375](https://github.com/kamiazya/takakazu/issues/375)).** Compare the six model-side translations of section 2.1 and prototype a bounded frontend whose output is the input of slice 4. Last, because the frontend's output contract is fixed by the IR and realization interfaces; its comparison of existing translators can start at any time.

The full end-to-end demonstration that #373 asks for (a representative model through all slices, for Rust and WESL) follows slices 1, 3 and 4, and is where reuse is measured: model-specific translation and proof effort, adapter effort, consumers and regression evidence, against the per-experiment counts of section 1.5.

## Appendix: how the consumers of section 1.1 were counted

An experiment counts as a consumer of a module when at least one of its own `.lean` files (`find experiments/<name> -name '*.lean' -not -path '*/.lake/*'`) matches the extended regular expression below (`grep -E`). The patterns are names that the module defines; they were checked by reading the matches, and the three refinements noted were made after false matches.

| Module | Regular expression |
|---|---|
| `Claim` | `claimsJson\|runCheck\|BuildProfileClaim` |
| `Report` | `Report\.(report\|parse)` |
| `Fingerprint` | `fingerprints\|Layer\b.*source\|printLayerText` |
| `Template` | `Template\.(fill\|replace)` |
| `Target.Binary32` | `Binary32(Ops\|\.[a-z])` |
| `Target.Rust` AST | `Rust\.[A-Z]` |
| `Target.Wgsl` AST | `Wgsl\.[A-Z]` |
| `Target.Cost` | `Cost\.` |
| `Target.Memory` | `\bOob(Of)?\b` |
| `Target.Identifier` (not in the table: 3 direct users, every check uses it) | `validName` |
| `ContractTarget` | `ContractTarget\.` |
| `Ir.Program` | `Ir\.Program\b\|(^\|[^A-Za-z0-9])Program\.(toRust\|toWgsl\|checked\|eval)\b\|: Program\b\|: Ir\.Program` (refined: a first pattern also matched `F32Program.checked`); integer-prng then removed by hand, its `Ir.Program` being its own |
| `Ir.ArrayProgram` | `ArrayProgram` |
| `Ir.F32Program` | `F32Program` |
| `Ir.IndexedProgram` | `[^2]IndexedProgram` |
| `Ir.F32IndexedProgram` | `F32IndexedProgram` |
| `Ir.Rewrite` | `ArrayProgram\.rewrite\|Ir\.Program\.rewrite\|[^2A-Za-z]Program\.rewrite\|shareHorner` (refined: a first pattern also matched `F32Program.rewrite`) |
| `Ir.F32Rewrite` | `F32Program\.rewrite(\b\|_[a-z])\|F32Program\.rewriteDivPow2` (refined: a first pattern also matched `.rewrite.1` on `ArrayProgram`) |
| `Ir.IndexedRewrite` | `IndexedProgram\.rewrite\|rewriteInPlace` |
| `Ir.F32DivRecip` | `rewriteDivRecip` |
| `Ir.U64` | `U64\.(Pair\|[a-z])\|Ir\.U64` |
| `Ir.Exp` | `Exp\.program` |
| `Ir.Loop` | `exec_loop_unroll\|unroll_of_not_reads\|Ir\.unroll` (modular-arithmetic imports the module and matches none) |
| `Wesl.Package` | `Wesl\.` |
| evident-std `Assurance` (section 1.2) | `Assurance\.` |
| evident-std `Contract` (section 1.2) | `StatePred\|Contract\.Sound\|EvidentStd\.Contract` |
