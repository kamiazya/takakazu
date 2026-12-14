# metamorphic-relations

Tests that need no reference output. A kernel whose correct output is not known in advance can still be tested through a relation between two of its executions: swapping the arguments of a symmetric operation gives the same output, enlarging an argument of a monotone one does not lower the output, decoding an encoded value gives the value back. The experiment defines such a test as a value (a precondition, a source input, a transformation to a follow-up input, a relation between the two outputs), proves each relation it tests in the numeric semantics of the kernel, runs the relations on the generated Rust, and records what a relation cannot detect.

The idea is metamorphic testing (Segura, Fraser, Sanchez and Ruiz-Cortés, "A Survey on Metamorphic Testing", IEEE Transactions on Software Engineering 42(9), 2016, <https://doi.org/10.1109/TSE.2016.2532875>), from which the terms source test case, follow-up test case and metamorphic relation are taken. No text or formalization is taken from the survey.

## Design

**A specification** (`Metamorphic.Spec`, in `Metamorphic/Relation.lean`). Over test cases `ι`, with a first execution `f : α → β` and a second `g : α' → β'`:

| Field | Meaning |
|---|---|
| `pre : ι → Bool` | the precondition; the relation is claimed only where it holds |
| `source : ι → α` | the source input |
| `followUp : ι → β → α'` | the follow-up input, from the test case and the source output |
| `rel : ι → β → β' → Bool` | the relation between the source output and the follow-up output |

`check f g i` runs `f` on the source input, `g` on the follow-up input, and evaluates the relation. `Holds f g` is the relation on every test case that satisfies the precondition. For a symmetry or a monotonicity `f` and `g` are the same kernel; for a round trip they are an encoder and a decoder, and the follow-up input is the source output. This module is about any types and any functions, and depends on Lean core only: no IR, no generator, no target.

**The kernels are reused.** The `u32` kernels are programs of `experiments/overflow-policy` (`u32_saturating_add`, `u32_wrapping_add`, and the saturating conversions `u32_to_i32_saturating` and `i32_to_u32_saturating`, read here as an encoder and a decoder), with the theorems of that experiment about their values. The binary32 kernels are `f32_add` and `f32_sub`, two programs of the shared IR written here, one operation each; their semantics is the IR's (`Evidentc.Binary32`, round to nearest even), not a model of this experiment.

**The specifications** (`Metamorphic/U32.lean`, `Metamorphic/F32.lean`):

| Specification | Test case and precondition | Source input, follow-up input | Relation | Status |
|---|---|---|---|---|
| `u32_saturating_add_comm`, `u32_wrapping_add_comm` | `a b`; none | `(a, b)`; `(b, a)` | equal outputs | proven for every pair (`satAdd_comm`, `wrapAdd_comm`) |
| `u32_saturating_add_mono` | `a c b`; `a ≤ c` | `(a, b)`; `(c, b)` | source output ≤ follow-up output | proven (`satAdd_mono`) |
| `u32_wrapping_add_mono` | `a c b`; `a ≤ c` and `c + b < 2^32` | `(a, b)`; `(c, b)` | source output ≤ follow-up output | proven under the precondition (`wrapAdd_mono`) |
| `sign_saturating_round_trip` | `x`; `x < 2^31` | `x` to the encoder; its output to the decoder | the decoder's output is `x` | proven; holds if and only if `x < 2^31` (`roundTrip_check_iff`) |
| `f32_add_comm` | `x y`; none | `(x, y)`; `(y, x)` | equal bits, or two NaNs | proven for every pair of bit patterns (`addComm_holds`) |
| `f32_add_sub_tolerance` | `x y`; biased exponents in `[117, 137)` | `(x, y)` to `f32_add`; `(s, y)` to `f32_sub` | `d` finite and `2 |d − x| ≤ ulp(x + y) + ulp(d)` | proven under the precondition (`addSubTol_holds`) |
| `f32_add_sub_identity` | `x y`; both finite | as above | `d` has the bits of `x` | refuted (`roundTrip_identity_refuted`) |

Every "proven" above is a theorem about the model: the IR's semantics of the kernel. Through the checked lowerings of the evidentc library, the Rust and WGSL ASTs that the generator prints satisfy the five `u32` specifications (`targets_hold`), with the exact domain of the round trip (`targets_roundTrip_iff`). For binary32, the ASTs of `f32_add` and `f32_sub` return the sum and the difference of whichever binary32 interface they are evaluated over (`f32_targets`); evaluated over the model, they satisfy `f32_add_comm` and `f32_add_sub_tolerance` (`f32_targets_hold`). Nothing is proven about an evaluation over another interface, and so nothing about a target's `f32`.

**Preconditions are part of the statement.** The monotonicity needs the order of its test case: on `(a, c, b) = (2, 1, 0)` the saturating sum gives `2` and `1` (`satAdd_mono_needs_order`). The wrapping sum is monotone only while the follow-up sum does not overflow: on `(a, c, b) = (1, 2^32 − 1, 1)` the outputs are `2` and `0` (`wrapAdd_mono_needs_pre`). The precondition is sufficient and not the weakest: on `(2^32 − 1, 2^32 − 1, 1)` it fails and the relation holds (`wrapAdd_mono_pre_not_weakest`). For the round trip the precondition is exact: `2^31` is encoded as `2^31 − 1` (`roundTrip_needs_pre`).

## Floating point: no identity of the real numbers is assumed

Over the real numbers `(x + y) − y = x`. In binary32 it is false: with `x = 1` and `y = 2^24` the sum rounds to `2^24` and the difference is `+0` (`roundTrip_identity_refuted`, decided by the kernel on the bit patterns `0x3F800000` and `0x4B800000`; `not_holds_identity`). A test that asserted the identity would fail on correct code.

What holds instead is stated in the semantics of binary32, and proven there:

- **Symmetry, bit for bit.** `Evidentc.Binary32.add x y = Evidentc.Binary32.add y x` on every pair of bit patterns, NaNs, infinities and zeros included (`add_comm`). The model has one NaN, `0x7FC00000`. IEEE 754 does not fix the sign or payload of a NaN result, so the relation of `f32_add_comm` is weaker than equal bits on purpose: equal bits, or two NaNs.
- **A tolerance derived from the error bound.** Rounding to nearest errs by at most half a spacing (`TwoSum.two_mul_err`, from `experiments/two-sum`). Applied to the two roundings of `d = (x ⊕ y) ⊖ y`, for finite `x`, `y`, a finite sum and a finite `d`, in units of `2^-149`: `2 |d − x| ≤ 2^ulpExp|x + y| + 2^ulpExp|d|` (`add_sub_tolerance`), where `x + y` is the exact sum and `2^ulpExp|v|` the spacing of binary32 values at `|v|`. The tolerance is a function of the inputs and of the observed output, so the test still needs no reference output. For operands with biased exponents in `[117, 137)` (magnitudes in `[2^-10, 2^10)`) neither operation overflows (`finite_of_inRange`, from `RefinedValues.finite_add`), so the relation holds on every such pair. The bound is an upper bound, not the smallest one. `within_boundary` fixes it on values: with `x = 1` and `y = 2^-10` the result `0x3F800001` meets the bound with equality and is accepted, `0x3F800002` is rejected, `0x3F7FFFFF` is accepted and `0x3F7FFFFE` is rejected.

No theorem of an existing experiment states this bound for the pair of operations; it is derived here from the per-operation lemmas of `experiments/two-sum`.

## What a run establishes

Four kinds of statement are kept apart.

| Kind | What it is here |
|---|---|
| Mathematical proof | `Spec.Holds` of a kernel's model, for every test case that satisfies the precondition (the table above), and of the emitted ASTs (`targets_hold`) |
| Conditional coverage | a specification says nothing outside its precondition, and a run reports how many test cases it exercised: with none exercised it passes whatever the code is (`Spec.violations_eq_nil_of_exercised_eq_nil`), so the harness fails such a run |
| Sampled observation of the target | the relations evaluated on the compiled Rust, on the test cases listed. A run reports no violation if and only if the relation holds on the listed test cases that satisfy the precondition (`Spec.violations_eq_nil_iff`): nothing about any other input |
| Statistical inference | none. The pseudo-random test cases come from a fixed xorshift32 sequence, not from a stated distribution, and no error rate or confidence is inferred |

Because the relation is proven of the model, a run on the target is a check of the implementation against a proven property: a violation cannot be a false alarm of the specification (`Spec.violations_eq_nil_of_holds`), so it shows that the compiled code differs from the model, or that a platform assumption below fails. A violation of an unproven relation would not separate those from a wrong relation; `f32_add_sub_identity` is the example, and it has counterexample rows only.

`lake exe generate rows` prints the test cases, one per line, a specification and its words; `f32` values are bit patterns. No line carries an output:

```
u32_saturating_add_comm 0x00000001 0xFFFFFFFF
u32_wrapping_add_mono 0x00000000 0x00000001 0x7FFFFFFE
f32_add_sub_tolerance 0x3F800000 0x40000000
```

The harness `relations_cpu.rs` runs them on the emitted Rust:

```
specification u32_wrapping_add_mono: 443 rows, 443 exercised, 0 violations
specification f32_add_sub_tolerance: 400 rows, 400 exercised, 0 violations
relations: 3179 rows, 3179 exercised, 0 outside a precondition, 0 violations; 7 of 7 specifications exercised
```

`lake exe generate counterexamples` prints the rows of the theorems on which a relation fails; the harness requires that the compiled code violates the relation on each, as the model does. `lake exe generate boundary` prints the rows of `within_boundary` and `within_off_grid`, operands with a given result and the verdict of the tolerance on it; they run no kernel, and pin the bound that the harness and `check_relations.py` compute.

## Negative controls

Decided by the kernel (`decide`, `decide +kernel`), each on fixed values:

- `satAdd_mono_needs_order`, `wrapAdd_mono_needs_pre`, `roundTrip_needs_pre`, `roundTrip_identity_refuted`: the counterexamples above.
- `within_boundary`: the results at the bound of the tolerance and next to it.
- `satFirst_caught`: the saturating sum that returns its first operand on overflow fails the symmetry on `(1, 2^32 − 1)`.
- `satZero_caught`: the one that returns `0` on overflow fails the monotonicity on `(1, 2^32 − 1, 1)`.
- `encOr1_caught`: the encoder that sets the lowest bit fails the round trip on `2`.
- `addTwice_caught`, `subTwice_caught`: `a + (b + b)` fails the symmetry of the binary32 sum on `(1, 2)`, and `a − (b + b)` fails the round trip with the tolerance on `(1, 2)`.

`check.sh` adds controls on the tests, each on fixed values:

- **`check_relations.py`.** Seven added rows must each give exactly one mismatch at the added line: four outside a precondition (`a > c`, an overflowing follow-up sum, `2^31`, an operand outside the range of the tolerance), one of the refuted identity, a counterexample row whose relation holds, and a boundary row with another verdict.
- **The preconditions in `relations_cpu.rs`.** Five rows, one for each clause of a precondition (`a ≤ c` of both monotonicities, `c + b < 2^32`, `x < 2^31`, the range of the exponents), must each be reported as outside the precondition, not as a violation and not as exercised. A run without the rows of one specification must fail, and so must a counterexample row whose relation holds.
- **The tolerance in `relations_cpu.rs`.** Two copies of the harness, with the spacing of the tolerance doubled and halved, must each fail on the boundary rows: the first accepts the two rejected results, the second rejects the two accepted ones.
- **Mutated kernels.** Five mutated copies of the emitted Rust, the functions above, must each fail on their planted row with the two outputs that the theorem about the mutant states, and with violations of the expected specifications and of no other.

## What a relation cannot detect

A relation-based test accepts every function that satisfies the relation. Each case below is a theorem about a named function; no theorem characterizes all the functions a set of relations accepts.

- **A wrong function that satisfies the relation everywhere.** A specification whose relation accepts an output `c` twice holds of the constant function `c` (`Spec.holds_const`). The constant `2^32 − 1` satisfies both the symmetry and the monotonicity of the saturating sum on every test case, and differs from the kernel on `(0, 0)` (`constMax_blind`). The sum that returns `0` on overflow satisfies the symmetry on every pair (`satZero_comm_blind`); only the monotonicity catches it, so relations complement each other.
- **A wrong function that differs only outside the precondition.** The identity in place of the encoder satisfies the round trip on every `x < 2^31` and differs from the encoder on `2^31` (`encId_blind`).
- **A wrong output within the tolerance.** On `x = 0x3A800001`, `y = 0x44400000` the model returns `0x3A800000`, and the tolerance accepts both it and `x` (`tolerance_accepts_two_outputs`).
- **A passing sample.** The first mutant above passes the symmetry on the two test cases `(1, 2)` and `(0, 2^32 − 1)` and does not satisfy it (`sample_not_proof`).

`check.sh` runs the first two as mutated copies of the emitted Rust: each passes every relation, and on a fixed row returns the outputs of its theorem, not those of the emitted function (`2^32 − 1` for `0` on `(0, 0)`; `2^31` for `2^31 − 1` on `2^31`).

## Claims

`lake exe generate manifest` lists the specifications (name, kernels, precondition, inputs, relation, status, theorem, numbers of test cases) and every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `relation_checker`, `u32_symmetry`, `u32_monotonicity`, `u32_round_trip`, `u32_targets`, `f32_symmetry`, `f32_tolerance`, `f32_tolerance_boundary`, `f32_targets`, `mutants_caught_in_model`, `blind_spots` |
| refuted | `f32_identity_holds` (the refutation is a theorem) |
| tested | `rows_hold_in_model` (compiled Lean), `rows_hold_in_python` (an independent evaluation), `rust_output_parses`, `wesl_output_validates`, `cpu_relations` (the compiled Rust on the test cases), `cpu_mutants`, `harness_controls` |
| assumed | `harness_matches_specification`, `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful` |
| unknown | `relation_adequacy`, `statistical_inference`, `wgsl_f32_relations`, `gpu_values`, `not_covered` |

The test cases are edge values (for `u32`, every pair or triple of `0`, `1`, `2`, `2^31 − 2`, `2^31 − 1`, `2^31`, `2^31 + 1`, `2^32 − 2`, `2^32 − 1` that satisfies the precondition; for binary32, every pair of 22 special bit patterns, or of 12 in the range of the tolerance) and 256 pseudo-random test cases for each specification. `check_relations.py` evaluates every precondition and relation again, on models written with Python's `int` and `Fraction` and its own rounding to binary32, and shares no code with the Lean definitions.

## Reproduce

```
bash experiments/metamorphic-relations/check.sh
```

It needs Lean (the version of `lean-toolchain`), Python 3, rustc and naga-cli. It builds evident-std, the evidentc library and this package, checks the axioms of the theorems of `Axioms.lean` (none depends on `Lean.ofReduceBool`), generates the code, the rows and the manifest under `out/`, and runs the checks and controls described above. The emitted WESL is validated by naga and is not run: there is no GPU run of this experiment.

## Trust and resources

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. The rows come from the definitions compiled to native code (`lean_runtime_assumed`); `check_relations.py` evaluates them again.
- **Rust and WGSL.** That the evaluators of the ASTs agree with rustc and with the WGSL specification on the emitted subset, that `f32` `+` and `−` in the compiled code are those of the model up to the NaN result, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful`). WGSL does not fix the rounding of `+` and `−`; whether an implementation satisfies the binary32 relations is unknown (`wgsl_f32_relations`).
- **The harness and the mutations** are written by hand (`harness_matches_specification`). The harness states each precondition and relation in Rust; that these are the Lean ones is assumed, and supported by the second statement in Python and by the controls. A generated harness would not change this: the text of a relation in the generator is trusted as much as the text in a file, unless the relation is a term of a language with a verified printer, which this experiment does not design.
- **Python.** `check_relations.py` trusts Python's `int` and `Fraction`.
- **Other experiments.** The values of the `u32` kernels and their lowerings are theorems of `experiments/overflow-policy`; the rounded sum and its error bound of `experiments/two-sum`; the finiteness of a sum in a range of `experiments/refined-values`. Their names are in `Axioms.lean`, with the axioms they depend on.
- **Resources.** Every Lean process of `check.sh` runs under a bound of 3 GiB of resident memory (`scripts/lean-mem.py`) and fails above it. The numbers of rows are fixed (3179 test cases, 5 counterexample rows, 5 boundary rows, 7 mutated copies of the emitted Rust, 2 changed copies of the harness); nothing is searched, so no search can run out, and a run that exercises no test case of a specification fails instead of passing.

## Not proven

- **Adequacy.** How much of a kernel's behaviour the relations determine is not measured: no mutation score over a defined set of mutants, no count of the functions a relation accepts (`relation_adequacy`).
- **The weakest precondition** of the monotonicity of the wrapping sum is not stated.
- **Tests are generated only in part.** The generator emits the kernels, the test cases, the counterexample rows, the boundary rows and the manifest of the specifications. The harness that runs them, `relations_cpu.rs`, is written by hand and is not derived from the Lean specifications; that it states the same preconditions and relations is assumed (`harness_matches_specification`).
- **The harness is stricter than the specification of the tolerance.** It compares integers in units of `2^-33`: under the precondition the operands are multiples of `2^-33`; that the model's result is one too is checked by `check_relations.py` on every row and not proven; a result that is not one is reported as a violation. Example: with `x = 0x3A800000` and `y = 0x44400000` the relation accepts the result `0x3A7FFFFF` (`within_off_grid`), which is not a multiple of `2^-33`, and the harness reports it as a violation. That rounding the two terms of the tolerance down to multiples of `2^-33` leaves the comparison unchanged is argued by reading, not proven.
- **Not every clause of the harness has a control.** The controls cover each clause of each precondition and the spacing of the tolerance. No control changes the comparison of a relation by itself (the `≤` of the monotonicity, the equality of the symmetry and of the round trip, the clause for two NaNs); a harness wrong there is detected only if the rows or the mutated kernels happen to show it, and no theorem covers such a harness.
- **Relations of more than two executions.** Associativity, which also fails in binary32, is not stated as a specification.
- **Other kernels and operations.** Nothing about kernels with loops, arrays or state; no monotonicity of a binary32 operation; no tolerance for multiplication, division or longer expressions; no relative-error tolerance over the real numbers (`experiments/binary32-real` has the standard model with mathlib, which this experiment does not use).
- **Test generation.** The test cases are fixed lists. Generating them from a specification, shrinking a violation and a stopping rule are not attempted, and no typed record of the test evidence is produced beyond the tested claims of the manifest.
- **GPU.** No relation is run on a GPU.
- **Existing libraries.** A definition of a relation between two executions was searched for (`metamorphic`, `followUp`, `follow-up`, `oracle`) in Lean core, `Evidentc/`, `std/`, the other experiments, and the sources of mathlib (revision `c44e0c8e`), Plausible (`77e08edd`) and Batteries in the copies that the experiments with mathlib pin: no match. Plausible's `Testable` tests one proposition on generated values and could run `Spec.Holds`; it is not used, because the relation module would then depend on a package outside Lean core, and the test cases here are fixed lists. Loogle and LeanSearch were not used.

The generator-independent part is `Metamorphic/Relation.lean` alone; it imports nothing, and is listed as a unit of its own (`metamorphic-relations/relation`) apart from the package. It lives in a package that requires the evidentc library and three experiments, so it cannot move as it stands without a package of its own. The specifications of the kernels depend on the IR of the evidentc library, and execution, files and tools are in `relations_cpu.rs`, `check_relations.py` and `check.sh`.
