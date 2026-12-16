# Oracle independence of the verification suites

Question: for each verification claim that the repository's suites make, where does the expected
value come from, and is that source independent of the code under test? A check whose oracle
shares the implementation's mistakes cannot catch them.

Base revision: `07df11b1eeb0f286a42e8f8514d554f150dc78d0` (origin/main). This directory is a
research record on the branch `research/oracle-independence`; it changes no suite, model or
workflow.

## Pre-registration

This section was written and committed before the inventory and the controls were made.

### Hypothesis

H: a measurable share (at least one, reported as a fraction) of the claims that the suites check
relies only on oracles that are not independent of the code under test (classes C, D, E, F-self,
or B without any independent check of the model), so that some defect classes, notably an error
shared by the specification (model) and the generated code, cannot be detected by the current
suites.

Refutation: H is refuted if every inventoried claim has at least one oracle of class A or F-ext,
or a class-B oracle whose model is itself checked against a class A or F-ext oracle on the same
inputs or for all inputs.

### Taxonomy of oracle sources

| Class | Expected value comes from |
| --- | --- |
| A | an independent source written from an external specification: a second implementation (from IEEE 754, a reference C program, a paper), published test vectors, or a property stated in the external literature (for example the period of a maximal-length generator). Subtypes `A-impl`, `A-vec`, `A-prop`. |
| B | the Lean model or specification from which the generated code is derived, evaluated (compiled Lean, `decide`, `#eval`) to produce expected values. |
| C | a differential comparison between two outputs of the same generator or model (Rust vs WGSL, CPU vs GPU, two lowerings), with no third value. |
| D | acceptance (or a required rejection) by an external tool only: rustc, syn, naga, wesl. |
| E | a committed snapshot of the system's own earlier output (`expected/`, golden records). |
| F-self | a proof checked by the Lean kernel that the code (or AST) equals the repository's own model. |
| F-ext | a proof checked by the Lean kernel against a definition that is not the repository's (for example `Real.exp` of mathlib), i.e. the model is related to an externally defined object. |
| M | a meta-check: tests of the tests (mutants, teeth), or bookkeeping of evidence (a manifest states the counts a check observed). Not an oracle on the code; it inherits the detection power of the oracle it exercises. |

Defect classes:

| Code | Defect |
| --- | --- |
| S | wrong specification: the model does not mean what was intended (a wrong constant in the model, a wrong formula). |
| G | wrong code generation or lowering: the generated AST or code differs from the model. |
| P | printer error: the printed text differs from the AST. |
| T | target mismatch: the target (rustc, a GPU driver) computes differently from the semantics assumed for it. |
| SH | an error shared by both sides of the comparison (common mode), for example in a definition that both the model and the generator import. |
| R | regression: the output changed from an earlier accepted version. |

Predicted detection power (pre-registered; the controls test a part of it):

| Class | S | G | P | T | SH | R |
| --- | --- | --- | --- | --- | --- | --- |
| A | yes | yes, if executed on the generated code | yes, if executed on the printed text | yes, if executed on the target | yes, unless the independent source made the same mistake | yes |
| B | no | yes | yes, if executed on the printed text | yes, if executed on the target | no | yes |
| C | no | only when the two sides lower differently | only when the printers differ | yes, if one target differs | no | only when one side changes |
| D | no | only defects that make the code invalid | only syntax or type errors | no | no | only invalidating changes |
| E | no | no (only change) | no (only change) | no | no | yes |
| F-self | no | yes, for the proven region and under the assumed target semantics | no (printers are assumed) | no (semantics assumed) | no | yes |
| F-ext | yes, for the stated relation | yes, if the proof reaches the code | no | no | yes, unless the external definition is wrong | yes |
| M | inherits | inherits | inherits | inherits | inherits | inherits |

### Method and criteria

1. Unit of inventory: a check step that compares something with an expected value (a step of a
   suite's `check.sh`, a generated test, a theorem listed in `Axioms.lean`). Where a manifest
   names claims, the check is mapped to them.
2. For each check: the oracle class; the file and line where the expected value is produced; and
   whether that producer imports, generates from, or shares code with what it checks
   (`independent`, `same-model`: derived from the same model as the code, `shared-code`: imports
   the definition under test, or `n/a` for a tool or a proof). Traced by reading code and imports
   with `git grep` and Python's `ast`.
3. A claim is *covered independently* when at least one of its checks is of class A or F-ext, or
   class B with the model itself checked by A or F-ext. Otherwise it is a *gap*.
4. Controls: for each oracle class claimed, plant a wrong expected value or a wrong implementation
   in a scratch copy and run only the comparison step (Python, or a script with no Lean or cargo
   build), and observe whether it is caught. A class without a runnable control is recorded as
   `unknown`, not as confirmed.
5. No Lean and no cargo build is run in this study (the machine is shared with a build).
   Consequently the outputs of Lean programs are taken from committed files, not regenerated.

Measures reported: number of checks per class; number and fraction of claims that are gaps; for
each defect class, which claims can detect it.

## Deviations from the pre-registration

Recorded after the pre-registration commit, before the results were read as a whole.

1. **Class A is split into A-ext and A-int.** Most independent checkers of the experiments are
   written from IEEE 754 for the arithmetic but from the repository's own description of the
   function (README, PREREGISTRATION.md). They share no code with the model or the generator, but
   they share the description. A-ext: the whole expected value comes from outside the repository
   (a reference C program, a standard library, the mathematical function itself to 60 digits, a
   published property). A-int: an independent implementation of the repository's description.
   The pre-registered class A is A-ext, so the **strict** count follows the pre-registration;
   the **lenient** count also accepts A-int. Both are reported.
2. **Value claims and acceptance claims.** A claim such as "rustc accepts the emitted file" has
   an external tool as its natural oracle; counting it as a gap says nothing about shared defects.
   The headline numbers are for value claims (claims about computed values, structure or
   printed text); acceptance claims (D or structural only) are counted apart.
3. **Compiler fixtures.** For the fixtures of `tests/generation` (`array_state`, `guarded_div`),
   whose model is not meant to match anything outside the repository, a wrong specification is not
   a defect of interest. They are flagged (`s_applicable: false`) and an extra verdict
   `independent_compiler` says whether the oracle shares code with the compiler.
4. **Transitive anchoring.** A GPU-vs-CPU comparison (C) whose CPU side is emitted Rust that is
   itself checked against Lean vectors that an independent checker verified is anchored on the
   `vectors` inputs only, not on the random inputs. This is reported as a separate field and not
   counted as independent.
5. **Experiments outside the sample** are classified by the pattern of the claim identifier (no
   hand tracing). The classifier was measured against the hand classification of the sample.

## Results

Reproduce: `python3 -I research/oracle-independence/inventory.py` (writes `inventory.json`,
under one second) and `python3 -I research/oracle-independence/controls.py` (writes
`controls.json`, about 50 s, needs naga-cli). `inventory.py --check` fails if `inventory.json`
is stale; `inventory.py --table` rewrites the table below. Environment of the recorded run:
Python 3.13.18, naga-cli 30.0.2, x86_64 Linux, base `07df11b`.

### Scope

- All seven suites of `tests/`, traced by hand (76 rows: the tested claims of their manifests and
  records, the proven claims of the generation manifest and of the harness, and the checks that
  carry no claim, such as drift and fuzz).
- Ten experiments traced by hand (72 rows), chosen across kinds: splitmix64 (integer generator,
  external reference C), two-sum (IEEE 754 error-free transformations), exp-f32 (transcendental),
  certifying-bfs (graph checker), dimensioned-quantities (no Python oracle), conversions
  (hand-written prototype), fixed-point (fixed-point arithmetic), wave-grid (f32 stencil),
  storage-lowering (GPU storage layout) and binary-format (floating-point formats).
- The tested claims of the other 13 experiments with a `tested-claims.txt` (87 rows), classified
  by identifier. The identifier classifier agrees with the hand classification on 55 of the 72
  sampled rows (76 %); 13 of the 17 disagreements are claims it leaves unclassified or calls a
  measurement, and 4 change the class (for example a hand-written GPU prototype taken for a CPU
  comparison). That is agreement on the class. On the verdict (independent or not), the
  automatic rules applied to the sample agree with the hand verdict on 39 of 46 correctness
  claims under the lenient reading and 38 of 46 under the strict one (23 and 22 of the 30 value
  claims); 13 sampled claims drop out of the automatic side as unclassified or measurement
  (`summary.auto_verdict_vs_hand`). Treat the automatic rows as indicative. Some claims that
  are about correctness fall into "measurement" there and are not counted: assumed-ops
  `rust_exp_exhaustive` and `rust_exp_sample`, posterize-f32 `fract_rounding_range` and
  scalar-params `u32_parameter_compiled` (`summary.auto_rows_as_measurement`).
- 235 rows in all: 185 correctness claims (142 value, 43 acceptance) and 50 controls or
  measurements, which are not oracles (M: mutants, teeth, evidence bookkeeping).

### Headline

| Set | Claims | Gaps, lenient (no A-ext, A-int or F-ext) | Gaps, strict (no A-ext or F-ext) |
| --- | --- | --- | --- |
| value claims, all rows | 142 | 58 (40.8 %) | 110 (77.5 %) |
| value claims, all rows traced by hand (no automatic row) | 99 | 52 (52.5 %) | 73 (73.7 %) |
| value claims traced by hand, status tested or check only (proven 13, unknown 2, refuted 1 left out) | 83 | 37 (44.6 %) | 58 (69.9 %) |
| the same, compiler fixtures excluded | 80 | 35 (43.8 %) | 55 (68.8 %) |
| value claims, automatic rows | 43 | 6 (14.0 %) | 37 (86.0 %) |
| value claims, all rows, the 13 whose only oracle is an F-self proof excluded | 129 | 45 (34.9 %) | 97 (75.2 %) |
| tested value claims, proofs and compiler fixtures excluded | 123 | 41 (33.3 %) | 92 (74.8 %) |
| proven claims (generation, harness) | 13 | 12 | 12 |
| acceptance claims (D only) | 43 | 43 | 43 |

The rows overlap: 99 hand + 43 automatic = 142 value claims; 83 is a subset of the 99. The
row without the F-self proofs gives 45 lenient and 97 strict gaps (an independent review that
subtracted the 12 proven gaps rather than the 13 F-self-only rows had 46 and 98).

The hypothesis H is **supported (tested, not proven)**: under either reading, a large share of
the value claims has no independent oracle, and H holds on the rows traced by hand alone,
without the automatic rows (52 of 99 lenient, 73 of 99 strict). The controls below illustrate
that the classes these claims rely on do not detect an error shared by the model and the
generated code. Among the not-caught results, only C6 (naga, class D) is an empirical
observation of a tool; C1 and C1c (emulated), C5b, C7b and C8b follow from how the comparison is
built.

The lenient gaps by oracle signature: C only 23, F-self only 13, B only 11, B+D 4, B+C 3, E 3,
C+E 1. Of the 19 GPU-vs-CPU claims with C only, 15 are anchored transitively on the `vectors`
inputs (their experiment checks the emitted Rust against Lean vectors that an independent
checker verified); on their random inputs the CPU is the only oracle.

### Gaps: claims whose only oracle is not independent

Value claims with no A-ext, A-int or F-ext oracle (lenient gaps), grouped by what the oracle is.
`inventory.json` lists each one with its producers (`summary.gaps_lenient_value`).

- **B on the same model, nothing independent of the model.**
  - `tests/generation` `cpu_step_matches_oracle`: the vectors are `Reference.step`, which
    evaluates the op list `xorshift32` (`Reference/Model.lean:32`). The Rust is
    `(Ir.lower xorshift32).toRust` (`Reference/RustLower.lean:158`) and the WGSL likewise
    (`Reference/WgslLower.lean:167`). A wrong shift amount in that list reaches both sides
    (control C1). The one independent oracle of this model is `period_full` (A-ext, a published
    property). It rejects every single-constant mutant of the triple (C3), but runs only with
    `--exhaustive`, on the daily schedule and manual runs, not on pull requests. It also cannot
    reject a wrong triple among the 81 full-period ones. Criterion 3 of the pre-registration could
    count `period_full` as an A-ext oracle over all inputs; it is still counted a gap here
    because it does not run on pull requests, and it constrains only the period of the step,
    not each value (any of the 81 full-period triples passes it).
  - `tests/generation` `gpu_matches_lean` and `tests/gpu-conformance` "gpu-test of the
    reference crate": the same vectors, on a GPU.
  - `experiments/dimensioned-quantities` `cpu_matches_vectors`: the vectors are the lowered IR
    program evaluated over `Evidentc.Binary32.rne`, the program that is lowered. There is no
    Python or other independent check, so a wrong constant of the Rayleigh formula in the IR
    reaches both sides. `generator_refuses_rejected_models_*` likewise.
  - `experiments/fixed-point` `cpu_matches_vectors`: the IR programs evaluated, with no
    independent check of the vectors. `generate vectors` also fails unless every result equals
    Lean's value model (`Main.lean:246-249`): B against B, which changes no conclusion. `comparison_measured` (A-ext, the exact filter within a
    tolerance) covers other inputs, with the coefficients written again from the same design.
  - `tests/conformance-harness` `runner_matches_lean`: a hand port compared with the Lean
    definitions it ports. No specification exists outside the repository.
  - `experiments/conversions` `prototype_matches_vectors`: a hand-written prototype (from the
    WGSL specification) against a Lean model (also from it). The two readings are independent of
    each other but both written here, and neither is checked against an external
    implementation.
- **C only: agreement between two outputs of one generator.** 19 GPU-vs-CPU claims, the
  conformance harness's NaN-bit count, `tests/ir-fuzz` (Horner rewrite vs original, both evaluated by the same IR evaluator), and
  storage-lowering's Lean kernel vs Lean loop program. The CPU side of the GPU programs is the
  emitted Rust of the same generator, included by `#[path]` from the experiment's `out/` (traced
  mechanically, `inventory.py`), with two exceptions: `conversions.rs` includes the hand-written
  prototype of experiments/conversions, and `storage_uniform.rs` includes no generated code (it
  compares with the Lean vectors). exp-f32's GPU claims compare within 17 ulp of that CPU result.
  The same GPU comparison is often counted twice, once as a row of `tests/gpu-conformance` and
  once as a claim of the experiment's manifest (exp, wave, posterize, scalar-params, fixed-point,
  storage); the counts are of claims as written, not of distinct runs.
- **F-self only: proofs that relate the repository's definitions to each other.** The 13 proven
  claims of the generation manifest and the harness, and every theorem of `tests/library`
  (1527 axiom reports, not classified one by one; a few relate a definition to a Lean core
  function, for example `Evident.Numerics.Binary32.log2_eq_nat_log2`, which is F-ext against
  Lean core). These prove that code denotes the model under assumed target semantics. They do
  not reach the printed text, the target, or whether the model is the intended one.
  `xorshift32`'s `step_injective` and `step_ne_zero` hold for every xorshift triple.
- **E: snapshots.** The drift check of `tests/generation` (`check.sh:193`, `diff -r` against
  `expected/`), the library's axiom shards, and storage-lowering's `same_loop_as_wave_grid`.
  They detect a change; they accept any output once it is regenerated and committed (C7b).
- **B+D round trips** (`rust_printer_faithful`, `wgsl_printer_faithful`, the negation cases):
  the parsed text is compared with the AST the generator lowered. This detects printer errors
  (P) only, which is all these claims say.

Claims that rest on A-int only (lenient but not strict; 52, listed in
`summary.gaps_strict_only_value`) detect code-generation, printer and target errors and a model
that departs from its description. They do not detect a description that is itself wrong
(control C5b), unless the checker also carries hand-computed known values (C5c).

### Claims with an independent oracle

Every claim of `tests/reference-realization` (F-ext against mathlib's `Real.exp`, A-ext against
60-digit `decimal`); `tests/graph-generators` (A-int: union-find, Kahn and brute-force
enumeration written from the pre-registration); the conformance harness's two model runs (the
vectors pass the models' own checkers first); and in the experiments, every
`reference_matches_python` and the `cpu_matches_*` claims whose vectors the same check verifies
with Python. A-ext sources found: Vigna's reference C (splitmix64, with published known outputs),
OpenBSD's `arc4random_uniform` (bounded-u32), Rust's standard library and hardware IEEE 754
(overflow-policy `cpu_matches_std`, binary-format, `trunc_convert_match_cpu`), 60- and 70-digit
`decimal` references (exp-f32, f32-transcendentals, assumed-ops), and the exact relations of the
error-free transformations (two-sum).

### Table (claims traced by hand)

`Detects` uses the codes of the pre-registration: S wrong specification, G wrong code
generation, P printer error, T target mismatch, SH error shared by both sides, R regression.
A suffix narrows it: for example `G-invalid-only` for D, `S-transcription` for A-int.

<!-- table:start -->
| Suite | Claim | Status | Oracle (class: producer) | Shared with code under test | Detects | Independent (lenient / strict) |
| --- | --- | --- | --- | --- | --- | --- |
| tests/generation | cpu_step_matches_oracle | tested | B: `tests/generation/Main.lean:695` | same-model | G, P, R, T | NO / no |
| tests/generation | period_full (--exhaustive) | tested | A-ext: `tests/generation/generate.sh:209` | independent | G, P, R, S, SH, T | yes / yes |
| tests/generation | generated_code_keeps_nonzero (--exhaustive) | tested | B: `tests/generation/Reference/Contract.lean:29`<br>C: `tests/generation/generate.sh:177` | same-model | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, T | NO / no |
| tests/generation | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/generation | host_helper_compiles | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/generation | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/generation | wesl_package_links | tested | D: `external tool`<br>B: `tests/generation/Main.lean:556` | same-model | G, G-invalid-only, P, P-syntax-type-only, R, R-invalidating, T | NO / no |
| tests/generation | rust_printer_faithful | tested | B: `tests/generation/Reference/Canonical.lean:1`<br>D: `external tool` | same-artifact | G, G-invalid-only, P, P-syntax-type-only, R, R-invalidating, T | NO / no |
| tests/generation | wgsl_printer_faithful | tested | B: `tests/generation/Reference/Canonical.lean:1`<br>D: `external tool` | same-artifact | G, G-invalid-only, P, P-syntax-type-only, R, R-invalidating, T | NO / no |
| tests/generation | rust_tests_detect_mutants | tested | M: `tests/generation/mutants.py:1` | n/a | - | - |
| tests/generation | gpu_matches_lean | unknown | B: `tests/generation/Main.lean:695` | same-model | G, P, R, T | NO / no |
| tests/generation | fixture_cpu_matches_oracle | tested | B: `tests/generation/Main.lean:670`<br>B: `tests/generation/Main.lean:683` | independent | G, P, R, T | NO / no |
| tests/generation | fixture_wgsl_constructs | tested | A-int: `tests/generation/check.sh:266` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/generation | fixture_wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/generation | fixture_wesl_package_links | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/generation | fixture_rust_tests_detect_mutants | tested | M: `tests/generation/mutants.py:1` | n/a | - | - |
| tests/generation | fixture_gpu_matches_lean | unknown | B: `tests/generation/Main.lean:670` | independent | G, P, R, T | NO / no |
| tests/generation | step_injective | proven | F-self: `tests/generation/Reference/Model.lean:43` | same-model | G-proven-region | NO / no |
| tests/generation | zero_fixed | proven | F-self: `tests/generation/Reference/Model.lean:48` | same-model | G-proven-region | NO / no |
| tests/generation | nonzero_preserved | proven | F-self: `tests/generation/Reference/Model.lean:80` | same-model | G-proven-region | NO / no |
| tests/generation | ir_lowering_exact | proven | F-self: `tests/generation/Reference/Ir.lean:61` | same-model | G-proven-region | NO / no |
| tests/generation | rust_ast_denotes_model | proven | F-self: `tests/generation/Reference/RustLower.lean:166` | same-model | G-proven-region | NO / no |
| tests/generation | wgsl_ast_denotes_model | proven | F-self: `tests/generation/Reference/WgslLower.lean:175` | same-model | G-proven-region | NO / no |
| tests/generation | contract_output_nonzero | proven | F-self: `tests/generation/Reference/Contract.lean:14` | same-model | G-proven-region | NO / no |
| tests/generation | fixture_reference_vectors | proven | F-self: `tests/generation/Constructs/ArrayState.lean:73`<br>F-ext: `tests/generation/Constructs/GuardedDiv.lean:74` | independent | G-if-proof-reaches-code, G-proven-region, R, S-for-stated-relation, SH | yes / yes |
| tests/generation | fixture_ir_matches_model | proven | F-self: `tests/generation/Constructs/GuardedDiv.lean:97` | independent | G-proven-region | NO / no |
| tests/generation | fixture_rust_ast_denotes_model | proven | F-self: `tests/generation/Constructs/GuardedDiv.lean:97` | independent | G-proven-region | NO / no |
| tests/generation | fixture_wgsl_ast_denotes_model | proven | F-self: `tests/generation/Constructs/GuardedDiv.lean:97` | independent | G-proven-region | NO / no |
| tests/generation | check:drift (step 2) | check | E: `tests/generation/check.sh:193` | same-artifact | R | NO / no |
| tests/generation | check:fingerprints (step 3) | check | C: `tests/generation/check.sh:223`<br>E: `tests/generation/check.sh:223` | same-artifact | G-if-lowerings-differ, P-if-printers-differ, R, R-one-side, T | NO / no |
| tests/generation | check:negation printing (step 6) | check | B: `tests/generation/F32NegPrint.lean:1`<br>D: `external tool` | same-artifact | G, G-invalid-only, P, P-syntax-type-only, R, R-invalidating, T | NO / no |
| tests/conformance-harness | runner_matches_lean | tested | B: `tests/conformance-harness/ConformanceHarness/Verdict.lean:43` | independent | G, P, R, T | NO / no |
| tests/conformance-harness | two_sum_rust | tested | B: `experiments/two-sum/Main.lean:228`<br>A-ext: `experiments/two-sum/check_vectors.py:145` | same-artifact | G, P, R, S, SH, T | yes / yes |
| tests/conformance-harness | splitmix64_rust | tested | B: `experiments/splitmix64/Main.lean:177`<br>A-ext: `experiments/splitmix64/check_vectors.py:23` | same-artifact | G, P, R, S, SH, T | yes / yes |
| tests/conformance-harness | nan_bits_reproduced | refuted | C: `experiments/two-sum/vectors_cpu.rs:1` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/conformance-harness | negative_controls | tested | M: `tests/conformance-harness/verify_record.py:1` | n/a | - | - |
| tests/conformance-harness | agreeing_mutants | tested | M: `tests/conformance-harness/check.sh:18` | n/a | - | - |
| tests/conformance-harness | contract_properties | proven | F-self: `tests/conformance-harness/ConformanceHarness/Contract.lean:85` | same-model | G-proven-region | NO / no |
| tests/conformance-harness | outcomes_and_verdict | proven | F-self: `tests/conformance-harness/ConformanceHarness/Contract.lean:85` | same-model | G-proven-region | NO / no |
| tests/graph-generators | python_oracle | tested | A-int: `tests/graph-generators/check_vectors.py:41` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | lean_vectors | tested | B: `tests/graph-generators/Main.lean:5`<br>A-int: `tests/graph-generators/check_vectors.py:41` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | class_witnesses | tested | B: `tests/graph-generators/Main.lean:9`<br>A-int: `tests/graph-generators/check_vectors.py:41` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | enumeration_counts | tested | A-int: `tests/graph-generators/check_vectors.py:139` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | shrink_runs | tested | B: `tests/graph-generators/Main.lean:24`<br>A-int: `tests/graph-generators/check_vectors.py:41` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | edge_removal_disconnects | tested | B: `tests/graph-generators/Main.lean:208`<br>A-int: `tests/graph-generators/check_vectors.py:41` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/graph-generators | negative_controls | tested | M: `tests/graph-generators/Main.lean:21` | n/a | - | - |
| tests/graph-generators | bfs_coverage | tested | measurement: `tests/graph-generators/records/certifying-bfs.json:1` | n/a | - | - |
| tests/graph-generators | bfs_coverage_prediction | tested | measurement: `tests/graph-generators/records/certifying-bfs.json:1` | n/a | - | - |
| tests/reference-realization | sampled_agreement | tested | F-ext: `tests/reference-realization/ReferenceRealization/Proof/Enclosure.lean:262`<br>A-ext: `tests/reference-realization/check.sh:246` | independent | G, G-if-proof-reaches-code, P, R, S, S-for-stated-relation, SH, T | yes / yes |
| tests/reference-realization | sampled_sweep (--exhaustive) | tested | F-ext: `tests/reference-realization/ReferenceRealization/Proof/Enclosure.lean:33` | independent | G-if-proof-reaches-code, R, S-for-stated-relation, SH | yes / yes |
| tests/reference-realization | perturbation_detected | tested | M: `tests/reference-realization/check.sh:198` | n/a | - | - |
| tests/reference-realization | reference_independent | tested | structural: `tests/reference-realization/check.sh:7` | n/a | - | - |
| tests/reference-realization | no_runtime_dependency | tested | structural: `tests/reference-realization/check.sh:93` | n/a | - | - |
| tests/ir-fuzz | check:checked programs compile and validate | check | D: `tests/ir-fuzz/compile.py:63` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/ir-fuzz | check:teeth (scope rejections) | check | D: `tests/ir-fuzz/check.sh:9` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| tests/ir-fuzz | check:Horner rewrite returns the same words | check | C: `tests/ir-fuzz/Main.lean:27` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/ir-fuzz | check:minimum counts | check | M: `tests/ir-fuzz/check.sh:50` | n/a | - | - |
| tests/library | check:theorems of evident and evidentc hold | check | F-self: `tests/library/Axioms.lean:1` | same-model | G-proven-region | NO / no |
| tests/library | check:axioms shards equal committed | check | E: `tests/library/axioms_shards.py:1` | same-artifact | R | NO / no |
| tests/library | check:boundary and entry modules | check | structural: `tests/library/boundary.py:1` | n/a | - | - |
| tests/gpu-conformance | main (run.sh): xorshift32_step vs Rust | tested | C: `tests/gpu-conformance/src/main.rs:30` | independent | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | main (run.sh): gpu-test of the reference crate | tested | B: `tests/gpu-conformance/src/main.rs:1` | same-model | G, P, R, T | NO / no |
| tests/gpu-conformance | main (run.sh): WESL mutants | tested | M: `tests/gpu-conformance/wesl-mutants.py:1` | independent | - | - |
| tests/gpu-conformance | conversions | tested | A-int: `tests/gpu-conformance/src/bin/conversions.rs:71` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/gpu-conformance | exp | tested | C: `tests/gpu-conformance/src/bin/exp.rs:24` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | fixed_point | tested | C: `tests/gpu-conformance/src/bin/fixed_point.rs:54` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | overflow_policy | tested | C: `tests/gpu-conformance/src/bin/overflow_policy.rs:55`<br>A-ext: `tests/gpu-conformance/src/bin/overflow_policy.rs:83` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| tests/gpu-conformance | posterize | tested | C: `tests/gpu-conformance/src/bin/posterize.rs:25` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | prefix_xor | tested | C: `tests/gpu-conformance/src/bin/prefix_xor.rs:24`<br>A-int: `tests/gpu-conformance/src/bin/prefix_xor.rs:54` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S-transcription, SH-code, T | yes / no |
| tests/gpu-conformance | scalar_params | tested | C: `tests/gpu-conformance/src/bin/scalar_params.rs:33` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | scalar_params_u32 | tested | C: `tests/gpu-conformance/src/bin/scalar_params_u32.rs:24` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| tests/gpu-conformance | splitmix64 | tested | C: `tests/gpu-conformance/src/bin/splitmix64.rs:21`<br>A-ext: `tests/gpu-conformance/src/bin/splitmix64.rs:48` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| tests/gpu-conformance | storage | tested | C: `tests/gpu-conformance/src/bin/storage.rs:195`<br>B: `tests/gpu-conformance/src/bin/storage.rs:211` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, T | NO / no |
| tests/gpu-conformance | storage_uniform | tested | B: `tests/gpu-conformance/src/bin/storage_uniform.rs:87`<br>A-int (anchor): `experiments/storage-lowering/uniform_reference.py:72` | same-model | G, P, R, S-transcription, SH-code, T | yes / no |
| tests/gpu-conformance | two_sum | tested | C: `tests/gpu-conformance/src/bin/two_sum.rs:35`<br>A-ext: `tests/gpu-conformance/src/bin/two_sum.rs:129` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| tests/gpu-conformance | wave | tested | C: `tests/gpu-conformance/src/bin/wave.rs:30` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/splitmix64 | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/splitmix64 | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/splitmix64 | reference_matches_python | tested | A-ext: `experiments/splitmix64/check_vectors.py:39` | independent | G, P, R, S, SH, T | yes / yes |
| exp/splitmix64 | cpu_matches_reference | tested | B: `experiments/splitmix64/Main.lean:177`<br>A-ext: `experiments/splitmix64/vectors_cpu.rs:4` | same-artifact | G, P, R, S, SH, T | yes / yes |
| exp/splitmix64 | cpu_gpu_agreement_rust | tested | C: `tests/gpu-conformance/src/bin/splitmix64.rs:21`<br>A-ext: `tests/gpu-conformance/src/bin/splitmix64.rs:48` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| exp/splitmix64 | cpu_gpu_agreement_wesl | tested | C: `tests/gpu-conformance/src/bin/splitmix64.rs:21`<br>A-ext: `tests/gpu-conformance/src/bin/splitmix64.rs:48` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| exp/two-sum | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/two-sum | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/two-sum | reference_matches_python | tested | A-ext: `experiments/two-sum/check_vectors.py:145` | independent | G, P, R, S, SH, T | yes / yes |
| exp/two-sum | cpu_matches_reference | tested | B: `experiments/two-sum/Main.lean:228`<br>A-ext (anchor): `experiments/two-sum/check_vectors.py:145` | same-artifact | G, P, R, S, SH, T | yes / yes |
| exp/two-sum | cpu_relation_random | tested | A-ext: `experiments/two-sum/vectors_cpu.rs:12` | independent | G, P, R, S, SH, T | yes / yes |
| exp/two-sum | dekker_two_prod_tested | tested | A-ext: `experiments/two-sum/vectors_cpu.rs:5` | independent | G, P, R, S, SH, T | yes / yes |
| exp/two-sum | gpu_sum_relation_lavapipe | tested | A-ext: `tests/gpu-conformance/src/bin/two_sum.rs:129`<br>C: `tests/gpu-conformance/src/bin/two_sum.rs:35` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| exp/two-sum | gpu_dekker_lavapipe | tested | C: `tests/gpu-conformance/src/bin/two_sum.rs:35`<br>A-ext: `tests/gpu-conformance/src/bin/two_sum.rs:133` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, S, SH, T | yes / yes |
| exp/exp-f32 | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/exp-f32 | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/exp-f32 | reference_matches_python | tested | A-int: `experiments/exp-f32/check_vectors.py:207` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/exp-f32 | reference_within_bound | tested | A-ext: `experiments/exp-f32/check_vectors.py:6` | independent | G, P, R, S, SH, T | yes / yes |
| exp/exp-f32 | trunc_convert_match_cpu | tested | A-ext: `experiments/exp-f32/vectors_cpu.rs:3` | independent | G, P, R, S, SH, T | yes / yes |
| exp/exp-f32 | cpu_matches_reference | tested | B: `experiments/exp-f32/Main.lean:174`<br>A-int (anchor): `experiments/exp-f32/check_vectors.py:207`<br>A-ext (anchor): `experiments/exp-f32/check_vectors.py:6` | same-artifact | G, P, R, S, S-transcription, SH, SH-code, T | yes / yes |
| exp/exp-f32 | cpu_within_bound | tested | A-ext: `experiments/exp-f32/vectors_cpu.rs:1` | independent | G, P, R, S, SH, T | yes / yes |
| exp/exp-f32 | cpu_gpu_agreement_rust | tested | C: `tests/gpu-conformance/src/bin/exp.rs:24` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/exp-f32 | cpu_gpu_agreement_wesl | tested | C: `tests/gpu-conformance/src/bin/exp.rs:24` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/certifying-bfs | lean_vectors | tested | B: `experiments/certifying-bfs/Main.lean:428`<br>A-int: `experiments/certifying-bfs/check_vectors.py:86` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/certifying-bfs | python_oracle | tested | A-int: `experiments/certifying-bfs/check_vectors.py:86` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/certifying-bfs | rust_checker_agrees | tested | B: `experiments/certifying-bfs/Main.lean:428`<br>A-int (anchor): `experiments/certifying-bfs/check_vectors.py:86` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/certifying-bfs | rust_checker_mutants | tested | M: `experiments/certifying-bfs/check.sh:157` | n/a | - | - |
| exp/certifying-bfs | checker_cost | tested | measurement: `experiments/certifying-bfs/records/timing.json:1` | n/a | - | - |
| exp/certifying-bfs | checker_cost_with_digest | tested | measurement: `experiments/certifying-bfs/records/timing.json:1` | n/a | - | - |
| exp/dimensioned-quantities | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/dimensioned-quantities | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/dimensioned-quantities | incompatible_addition_rejected_by_types | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/dimensioned-quantities | point_addition_rejected_by_types | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/dimensioned-quantities | generator_refuses_rejected_models_rust | tested | B: `experiments/dimensioned-quantities/Main.lean:6` | same-model | G, P, R, T | NO / no |
| exp/dimensioned-quantities | generator_refuses_rejected_models_wesl | tested | B: `experiments/dimensioned-quantities/Main.lean:6` | same-model | G, P, R, T | NO / no |
| exp/dimensioned-quantities | metadata_retained_rust | tested | A-int: `experiments/dimensioned-quantities/check.sh:16` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/dimensioned-quantities | metadata_retained_wesl | tested | A-int: `experiments/dimensioned-quantities/check.sh:16` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/dimensioned-quantities | cpu_matches_vectors | tested | B: `experiments/dimensioned-quantities/Main.lean:391` | same-artifact | G, P, R, T | NO / no |
| exp/dimensioned-quantities | cpu_mutants | tested | M: `experiments/dimensioned-quantities/check.sh:22` | n/a | - | - |
| exp/conversions | reference_vectors | tested | measurement: `experiments/conversions/Main.lean:263` | n/a | - | - |
| exp/conversions | prototype_matches_vectors | tested | B: `experiments/conversions/Main.lean:263` | independent | G, P, R, T | NO / no |
| exp/conversions | prototype_mutants | tested | M: `experiments/conversions/check.sh:12` | n/a | - | - |
| exp/conversions | gpu_conversions_lavapipe | tested | A-int: `tests/gpu-conformance/src/bin/conversions.rs:71` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/conversions | gpu_out_of_range_lavapipe | tested | measurement: `tests/gpu-conformance/src/bin/conversions.rs:50` | n/a | - | - |
| exp/fixed-point | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/fixed-point | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/fixed-point | f32_literals_nearest | tested | A-ext: `experiments/fixed-point/check.sh:15` | independent | G, P, R, S, SH, T | yes / yes |
| exp/fixed-point | cpu_matches_vectors | tested | B: `experiments/fixed-point/Main.lean:242` | same-artifact | G, P, R, T | NO / no |
| exp/fixed-point | cpu_mutants | tested | M: `experiments/fixed-point/check.sh:20` | n/a | - | - |
| exp/fixed-point | comparison_measured | tested | A-ext: `experiments/fixed-point/vectors_cpu.rs:14` | independent | G, P, R, S, SH, T | yes / yes |
| exp/fixed-point | cpu_gpu_agreement_rust | tested | C: `tests/gpu-conformance/src/bin/fixed_point.rs:54` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/fixed-point | cpu_gpu_agreement_wesl | tested | C: `tests/gpu-conformance/src/bin/fixed_point.rs:54` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/wave-grid | rust_output_parses | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/wave-grid | wesl_output_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/wave-grid | reference_matches_python | tested | A-int: `experiments/wave-grid/check_vectors.py:74` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/wave-grid | cpu_matches_reference | tested | B: `experiments/wave-grid/Main.lean:266`<br>A-int (anchor): `experiments/wave-grid/check_vectors.py:74` | same-artifact | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/wave-grid | cpu_gpu_agreement_rust | tested | C: `tests/gpu-conformance/src/bin/wave.rs:30` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/wave-grid | cpu_gpu_agreement_wesl | tested | C: `tests/gpu-conformance/src/bin/wave.rs:30` | shared-code | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/storage-lowering | kernel_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/storage-lowering | lean_kernel_matches_loop | tested | C: `experiments/storage-lowering/Main.lean:17` | same-model | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/storage-lowering | gpu_values | tested | C: `tests/gpu-conformance/src/bin/storage.rs:195`<br>B: `tests/gpu-conformance/src/bin/storage.rs:211` | shared-code | G, G-if-lowerings-differ, P, P-if-printers-differ, R, R-one-side, T | NO / no |
| exp/storage-lowering | same_loop_as_wave_grid | tested | E: `experiments/storage-lowering/same_as_wave_grid.py:2` | same-artifact | R | NO / no |
| exp/storage-lowering | uniform_kernel_validates | tested | D: `external tool` | n/a | G-invalid-only, P-syntax-type-only, R-invalidating | NO / no |
| exp/storage-lowering | uniform_lean_kernel_matches_program | tested | C: `experiments/storage-lowering/Main.lean:18` | same-model | G-if-lowerings-differ, P-if-printers-differ, R-one-side, T | NO / no |
| exp/storage-lowering | uniform_reference_matches_python | tested | A-int: `experiments/storage-lowering/uniform_reference.py:72` | independent | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/storage-lowering | uniform_negative_controls | tested | M: `experiments/storage-lowering/Main.lean:44` | n/a | - | - |
| exp/storage-lowering | uniform_as_element_control | tested | M: `experiments/storage-lowering/Main.lean:46` | n/a | - | - |
| exp/storage-lowering | uniform_gpu_values | tested | B: `tests/gpu-conformance/src/bin/storage_uniform.rs:87`<br>A-int (anchor): `experiments/storage-lowering/uniform_reference.py:72` | same-artifact | G, P, R, S-transcription, SH-code, T | yes / no |
| exp/binary-format | reference_vectors | tested | measurement: `experiments/binary-format/Main.lean:305` | n/a | - | - |
| exp/binary-format | rust_matches_vectors | tested | A-ext: `experiments/binary-format/vectors_cpu.rs:5` | independent | G, P, R, S, SH, T | yes / yes |
| exp/binary-format | model_mutants | tested | M: `experiments/binary-format/check.sh:15` | n/a | - | - |
| exp/binary-format | reference_mutants | tested | M: `experiments/binary-format/check.sh:15` | n/a | - | - |
<!-- table:end -->

## Controls

`controls.py`, 23 controls, all with the expected result (`controls.json`). A `suite` control
runs the repository's own comparison code or tool unchanged, on planted input. An `emulated`
control re-implements a Rust or Lean comparison in Python (word equality on the same inputs),
reading the generated side from the committed `tests/generation/expected/` and the model from
the committed Lean source, because no Lean or cargo build was run.

| Id | Class | Step | Planted | Caught | Observed |
| --- | --- | --- | --- | --- | --- |
| C0 | B, A-ext | emulated | none: committed vectors vs committed Rust, and vs Marsaglia's xorshift32 | no | 1088 rows, 0 and 0 mismatches |
| C1 | B | emulated | model op list 13 -> 12, vectors and Rust both from it | **no** | 0 of 1088 differ |
| C1b | A-ext, hypothetical | emulated | the same wrong vectors vs Marsaglia's published step, a comparator that exists only in `controls.py`, in no suite (the suite's only A-ext check of this model is `period_full`, C3) | yes | 1075 of 1088 |
| C1c | C | emulated | the same wrong model, WGSL vs Rust | **no** | 0 differ |
| C2 | B | emulated | generated Rust 13 -> 12, model right | yes | 1075 of 1088 |
| C2b | C | emulated | Rust 13 -> 12, WGSL right | yes | 1075 of 1088 |
| C3 | A-ext (property) | emulated | the 9 single-constant or direction mutants of (13, 17, 5); period by GF(2) matrix order | yes | 9 of 9 not full period |
| C3b | A-ext (property) | emulated | (information) triples (<<a, >>b, <<c), a < c, of full period | - | 81 of 14415 (Marsaglia lists 81) |
| C4 | A-ext | suite: `experiments/splitmix64/check_vectors.py` | vectors of a model whose first multiplier ends in b8 | yes | line 1 differs; baseline passes on 64 lines |
| C5 | A-int | suite: `experiments/prefix-xor/check_vectors.py` | model with the initial state inverted | yes | line 1 differs; baseline passes on 204 lines |
| C5c | A-int | suite, scratch copy of the checker | the same inversion in the checker too, known values kept | yes | caught by the hand-written known values |
| C5b | A-int | suite, scratch copy of the checker | the same inversion in the checker, known values dropped | **no** | 204 lines equal |
| C6 | D | suite: naga-cli 30.0.2 | WGSL `<< 13u` -> `<< 12u`; `>> 17u` -> `<< 17u` | **no**, no | both validate |
| C6 | D | suite: naga-cli 30.0.2 | `13u` -> `13i`; a missing `;` | yes, yes | rejected |
| C7 | E | suite: `diff -r` | the wrong model's output, expected/ not updated | yes | diff exit 1 |
| C7b | E | `diff -r`, by construction | the same output committed to expected/: a directory diffed with its own copy, so exit 0 is certain; an illustration, not a measurement | **no** | diff exit 0 |
| C8 | M | suite: `scripts/tested-claims.py verify` | manifest count 1088 -> 1087 | yes | verify exit 1 |
| C8b | M | `scripts/tested-claims.py verify`, by construction | the record a run against the wrong model would write (0 mismatches, as C1); the inputs are those of the baseline and no such run happened; an illustration, not a measurement | **no** | verify exit 0 |

Further negative controls of the instruments themselves: `inventory.py` stops when a producer
locator matches no line (observed while it was written: `locator not found:
tests/reference-realization/check.sh /crates//`), and `inventory.py --check` fails on an
`inventory.json` with one byte appended (observed: exit 1).

**Classes without a runnable control here: F-self and F-ext (unknown).** Checking a proof needs
Lean. The repository has kernel-checked negative controls of its own, for example
`noRemainder_not_sound` in `tests/reference-realization`, which this study did not run. The B
and C controls are emulated, not runs of the suites' Rust tests. Their result follows from the
construction of the vectors (`Main.lean:695`, `Reference.step`) and the code
(`Ir.lower xorshift32`), which the emulation reads from the committed sources. C7b and C8b
likewise follow from construction. Of the not-caught results, only C6 (naga accepting a wrong
value or direction) is an empirical observation.

## Limitations

- The inventory is a static reading. A producer locator points at the defining line found by a
  pattern, sometimes the first line of a file (`:1`) when the producer is the whole file. A wrong
  tracing is possible; the hand rows were read, the automatic rows were not.
- "Independent" is judged from imports, `#[path]` includes and docstrings at file level. Shared
  assumptions below that level are not tracked: the Lean kernel and compiler, mathlib (shared by
  reference-realization and exp-f32's bound, as its README states), Python's `struct` rounding,
  and the same author writing both sides.
- A-int vs A-ext was graded from each checker's own statement of its source (docstring keywords
  in the automatic rows). The grade of two checkers differs between the automatic and the hand
  classification (two-sum: A-int automatically, A-ext by hand; exp-f32 the other way round).
- Claims are counted with equal weight. One claim may cover 4 million GPU inputs and another one
  printed line. The shares are about claims, not about inputs or risk.
- Attaching an experiment's Python checkers to its B claims in the automatic rows assumes that
  they check the same vectors file the B claim compares with; this was not traced
  (`auto_row` in `inventory.py`).
- The emulated controls illustrate what an oracle class can see on these artifacts. They do not show
  that the suites' Rust tests behave the same way, though they compare the same words.
- No control was run for F. Proven claims are classified, not exercised.
- Only `tests/` and 23 of 28 experiments with a `check.sh` were covered (the 10 sampled, and 13
  more by identifier). Experiments without `tested-claims.txt` (f32-transcendentals,
  binary32-real, failure-outcomes, finite-graphs-mathlib, contract-vacuity) have Lean-only or
  untracked claims and are not in the counts.
- `tests/feature-evidence` (an open draft pull request) annotates which GPU record keys were
  compared with an independent expectation. This study classifies the source of each expected
  value instead and does not reuse that annotation.
