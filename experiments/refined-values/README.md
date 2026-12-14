# refined-values

Properties of executable numeric values carried as evidence with the value: a `u32` word that is not zero or is below a bound, a binary32 value that is finite or positive. The experiment proves how such evidence is introduced, how it propagates through operations and conversions, when a run-time check can be erased, that a program with no check differs from a validating program on every input the latter rejects, and how positivity of a real quantity differs from positivity of its rounded value. One kernel is emitted as Rust and WESL three times: with a check at every use, with the checks at the boundary only, and with none. The proofs use Lean core, evidentc, `experiments/overflow-policy`, `experiments/conversions` and `experiments/two-sum` only (no mathlib).

Without evidence, every use of a value repeats the check it needs (is the divisor zero, is the index in range), and a generator that cannot see that a check was already made either emits it again or drops it without justification. Here a check is made once, its result is a value with a proof, and the proof is what later uses consume.

## Design

**Values with evidence** (`RefinedValues.Refined`). A refined value is Lean's `Subtype`, `{ x // P x }`: a value and a proof that `P` holds of it. `Refined.check P x` is the run-time check, which returns the value with its evidence or `none`. `weaken` passes to a weaker property and `map f h` applies a function `f` that is known to map `P` to `R`; the value inside the result is the same value, or `f` of it. A literal gets its evidence by evaluation (`⟨5, by decide⟩`), with no check.

**Words** (`RefinedValues.U32`). A `u32` is a `BitVec 32`, as in the IR of the evidentc library, whose `+` and `*` wrap modulo `2^32`. `NonZero x` is `x ≠ 0`, and `Below n x` is `x < n` as natural numbers. The machine's operations are not those of ℕ, so every propagation rule has a side condition that keeps the operation where the two agree, and a counterexample without it.

**Binary32** (`RefinedValues.F32`). A binary32 value is its bit pattern in the model of the evidentc library (`Evidentc.Binary32`: round to nearest, ties to even, with subnormals, infinities and NaN). `Finite x` excludes infinities and NaN. `Positive x`, *rounded* positivity, is a property of the value the machine holds: not a NaN, not a zero, sign bit clear. *Real* positivity is a property of the mathematical quantity, written here as a fraction `p / q` of natural numbers with `q > 0` in units of `2^-149` (the smallest positive binary32 value), positive when `0 < p`. Lean core has no rational numbers, so the statements keep `p` and `q` apart.

**Programs with checks, and their erasure** (`RefinedValues.Erase`). A model of what a generator emits when values carry no evidence: straight-line programs over named `u32` variables whose statements are operations (`dst := a + b`, `a * b`, `a % b`, wrapping, with `a % 0 = a`) and checks (`check p x`: stop with no result unless `p` holds of `x`). Evidence is a list of facts, each a property of one variable. Facts come from the contract assumed at the start, from each check that passed, and from each operation by the propagation rules of the words. `erase Γ ss` removes every check that the facts at its place entail.

**The kernel** (`RefinedValues.Kernel`). `(a * b + a) % m`, an index into a table of `m` entries, with the contract `a, b < 65536` and `1 ≤ m ≤ 65536`. The model program `kernel` validates the three inputs with four checks, computes, and checks again at each use: that `m` is not zero before `%`, and that the result is below `65536`. Three programs of the `u32` IR follow it, each returning `[value, ok]` (`[v, 1]` for a value, `[0, 0]` for a rejected input). The emitted WESL:

```wgsl
fn index_checked(a: u32, b: u32, m: u32) -> array<u32, 2> {
    let r = ((a * b) + a) % select(m, 1u, m == 0u);
    let ok = select(0u, select(0u, select(select(0u, select(select(0u, 1u, r < 65536u), 0u, m == 0u), m < 65537u), 0u, m == 0u), b < 65536u), a < 65536u);
    return array<u32, 2>(select(r, 0u, ok == 0u), ok);
}

fn index_boundary(a: u32, b: u32, m: u32) -> array<u32, 2> {
    let r = ((a * b) + a) % select(m, 1u, m == 0u);
    let ok = select(0u, select(0u, select(select(0u, 1u, m < 65537u), 0u, m == 0u), b < 65536u), a < 65536u);
    return array<u32, 2>(select(r, 0u, ok == 0u), ok);
}

fn index_erased(a: u32, b: u32, m: u32) -> array<u32, 2> {
    return array<u32, 2>(((a * b) + a) % select(m, 1u, m == 0u), 1u);
}
```

`index_erased` validates nothing. It is the code for a caller that already holds the evidence, and it is wrong for any other caller.

## When a check can be erased

- **Where the evidence exists.** In every environment in which the assumed facts hold, the erased program stops exactly when the original stops, and otherwise ends in the same environment (`erase_run`).
- **At an untrusted boundary nothing is assumed**, and the statement then holds on every input (`erase_nil_run`). The first check of each property stays; a repeated check, and a check of a property that follows from earlier checks through the operations, goes. For the kernel, the two checks at the uses are removed and the four validating checks stay (`erase_boundary`), and `index_boundary` returns what `index_checked` returns on every argument (`boundary_agrees`).
- **Under a contract every check can go**, and the result is equal only on inputs that satisfy the contract (`erase_contract`, `contract_erased_agrees`, `erased_agrees`). Outside it the programs differ: on `(65536, 0, 1)` the checked kernel rejects and the erased one returns `0` with `ok = 1` (`trusted_differs`, `erased_differs`, `targets_differ`).
- **A program without checks cannot replace a program that rejects.** A program with no check ends on every input (`checkFree_run`), so it differs from any program on every input that the program rejects, wherever the failing check is (`checkFree_ne_of_rejects`). In particular it differs from a program whose first statement is a check on every input that violates the check (`boundary_check_needed`); and every property of the model other than a bound of `2^32` or more is violated by some word, so no program without checks equals a program whose first statement is a check of such a property (`Pred.violated`, `no_checkFree_equal`). These theorems compare a program with no check at all with a program that rejects. What they say about validation at a boundary is this: when the validated program rejects some input, dropping every check changes the result on that input.
- **One check the lowering does not let go.** The IR of the evidentc library admits a remainder only if its divisor is non-zero by its syntax, and a parameter is not: the erased program with the bare `m` as divisor fails the IR check (`unguarded_rejected`). The guard `select(m, 1u, m == 0u)` therefore stays in all three functions, although the contract gives `m ≠ 0`. Removing it needs an IR that carries refinements, which this experiment does not design (claim `evidence_reaches_lowering`, unknown).

## Real and rounded positivity

Rounding `p / q` units gives a positive binary32 value if and only if `q < 2 · p`, that is, the quantity is above `2^-150`, half the smallest positive value (`positive_ofRat_iff`). At or below that it rounds to `+0` (`rounds_to_zero`); `1/2` unit, a tie, rounds to the bits `0x00000000` and `3/4` unit to `0x00000001` (`threshold_examples`). So `0 < x` in a mathematical model does not give `0 < round x` (`real_positive_not_rounded`); `x ≥ 2^-149` does (`positive_of_ge_min`).

Through the operations, on finite operands:

| Operation | Rounded positivity | Theorem |
|---|---|---|
| `x + y`, both positive | kept | `positive_add` |
| `x - y` | positive if and only if the represented value of `y` is below that of `x`: with subnormals, two different finite values never have a zero difference | `positive_sub_iff` |
| `x * y`, sign bits clear | positive if and only if the real product is above `2^-150`; `2^-100 · 2^-100` is `+0` | `positive_mul_iff`, `mul_underflows` |
| operands rounded before `-` | lost before the subtraction: the integers `2^24 + 1` and `2^24` convert to one binary32 value, and the difference is `+0`; for `b < a ≤ 2^24` it is positive | `rounded_operands_lose_positivity`, `positive_sub_ofU32` |
| a result flushed to zero when subnormal | lost: `0x00C00000 - 0x00800000 = 0x00400000` (`2^-127`) is flushed to `+0`; a normal value is unchanged | `flush_loses_positivity`, `flush_of_isNormal` |

Finiteness needs a range: the sum of two finite values whose magnitudes sum below `2^127` is finite (`finite_add`), and the largest finite value plus itself is `+∞` (`finite_add_overflows`). `+∞` is positive and not finite (`positive_inf`).

## Theorems

All in `RefinedValues/`; `lake env lean Axioms.lean` lists 97 names, those of this package and the theorems of the three experiments that its proofs rely on, and `check.sh` accepts the 97 reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`).

| Theorem | Statement |
|---|---|
| `Refined.check_sound`, `Refined.check_complete`, `Refined.check_eq_none_iff` | the check returns the value checked when it returns one, returns it wherever the property holds, and returns `none` if and only if the property fails |
| `Refined.check_isChecked` | on the representation, the check is the checked form of the identity (`Conversions.IsChecked`) |
| `Refined.check_val` | checking the value of a refined value returns that refined value |
| `Refined.weaken_val`, `Refined.map_val`, `Refined.map_map` | weakening keeps the value; the value of a mapped refined value is `f` of the value; maps compose |
| `Refined.sound_iff_lift`, `Refined.sound_comp`, `nonZero_iff_statePred` | a contract of evident-std is sound for `f` if and only if `f` lifts to the refined types of its two predicates; sound contracts compose when what the first ensures implies what the second requires; `NonZero` is `StatePred.nonzero` |
| `add_exact`, `below_add`, `nonZero_add` | for `a < m`, `b < n` and `m + n ≤ 2^32 + 1` the wrapping sum is the sum in ℕ and is below `m + n - 1`; a non-zero word plus a word, with a sum in ℕ below `2^32`, is non-zero |
| `mul_exact`, `nonZero_mul`, `below_mul` | a product in ℕ below `2^32` is the wrapping product; then non-zero times non-zero is non-zero; for `a ≤ m`, `b ≤ n` and `m · n < 2^32` the product is at most `m · n` |
| `below_rem`, `rem_le`, `rem_zero` | for a non-zero `b`, `a % b < b`; `a % b ≤ a` for every `b`; `a % 0 = a` on `BitVec` |
| `below_weaken`, `below_top`, `nonZero_iff_toNat`, `nonZero_iff_not_below_one` | `Below m` gives `Below n` for `m ≤ n`; every word is below `2^32`; `NonZero` is `toNat ≠ 0` and is the negation of `Below 1` |
| `narrow_of_below`, `ofU32_exact_of_below`, `ofU32_positive`, `positive_ofU32` | a word below `2^k` narrows to `k` bits without a failure or a change; a word of at most `2^24` converts to binary32 exactly; a non-zero word converts to a finite binary32 value with a clear sign bit and a positive number of units, and so to a finite `Positive` value |
| `roundMag_eq_zero_iff`, `positive_ofRat_iff`, `rounds_to_zero`, `positive_of_ge_min` | for `q > 0`, `p / q` units round to the magnitude `0` if and only if `2 · p ≤ q`; the rounding is `Positive` if and only if `q < 2 · p` |
| `positive_iff_signedUnits` | for a finite bit pattern, `Positive x` if and only if the signed number of units that `x` represents is above `0` |
| `positive_iff_lt` | for every bit pattern, `Positive x` if and only if `Binary32.lt (zero false) x`, the comparison `0 < x` of the shared library (IEEE 754 compareQuietLess) |
| `positive_add`, `positive_sub_iff`, `positive_mul_iff`, `positive_sub_ofU32` | the table above |
| `flush_ofRat` | `flush (ofRat neg p q) = TwoSum.ftz neg p q`: `flush` after round to nearest even is the flushing rounding function of `experiments/two-sum` |
| `finite_ofRat_one`, `finite_add` | a whole number of units below `2^276` rounds to a finite value; the sum of two finite values with numbers of units summing below `2^276` is finite |
| `Pred.implies_sound`, `Facts.entails_sound`, `Facts.bound_sound`, `infer_sound`, `Facts.step_sound` | the entailment test is sound; the least bound among the facts about a variable bounds it; every fact inferred for the result of an operation holds of it; the facts after a statement that did not stop hold in the environment after it |
| `erase_run`, `erase_nil_run` | erasure keeps the result where the assumed facts hold, and everywhere when none is assumed |
| `checkFree_run`, `checkFree_ne_of_rejects` | a program with no check ends on every input, so it differs from any program on every input that the program rejects |
| `boundary_check_needed`, `Pred.violated`, `no_checkFree_equal` | the same for a program whose first statement is a check, on every input that violates it; every property other than a bound of `2^32` or more is violated by some word, so no program without checks equals a program whose first statement is its check |
| `kernelValue_exact` | under the contract the word `(a * b + a) % m` is `(a · b + a) mod m` in ℕ and is below `65536` |
| `kernel_run`, `erase_boundary`, `erase_contract`, `contract_hold`, `contract_erased_run`, `contract_erased_agrees` | the checked model program returns the value under the contract and stops outside it; what `erase` leaves of it with no fact and with the contract; the program with no check returns the value on every input and equals the checked one under the contract |
| `programs_checked`, `irChecked_eval`, `irBoundary_eval`, `irErased_eval`, `boundary_agrees`, `erased_agrees`, `irErased_model` | the three IR programs pass the IR check; `index_checked` and `index_boundary` return the words of the checked model program on every argument; `index_erased` returns `[(a * b + a) % (m, or 1 for m = 0), 1]`, equal to `index_checked` under the contract and to the contract-erased model program for `m ≠ 0` |
| `targets_agree`, `targets_differ`, `wgsl_noConstArith` | the same for the Rust and WGSL ASTs of the checked lowerings (`OverflowPolicy.rustArray_eval`, `OverflowPolicy.wgslArray_eval`); the WGSL ASTs contain no arithmetic on const-expressions |

## Composition, and the contracts of evident-std

Evidence composes without a new proof about the composite. `Refined.map_map` composes two maps and their evidence. `Evident.Verification.Contract.Sound c f` says that `f` maps every state satisfying `c.requires` to one satisfying `c.ensures`, which is the premise of `Refined.map`: a contract is sound for `f` if and only if `f` lifts to a function between the refined types of its predicates (`Refined.sound_iff_lift`), and two sound contracts compose when what the first ensures implies what the second requires (`Refined.sound_comp`). `kernelValue_exact` is an instance: each of its steps is one propagation rule, and no statement about the whole expression is proven apart from them.

This is the refinement part of making properties of generated code compositional. The dimension part is `experiments/dimensioned-quantities`, whose units are erased from the code in the same way as the proofs here. An error grade on binary32 values is not treated here.

## Negative controls

Decided by the kernel (`decide` or `decide +kernel`), each with the value it evaluates to:

- `nonZero_add_wraps`: `0xFFFFFFFF + 1 = 0`, two non-zero words with a zero sum.
- `nonZero_mul_wraps`: `0x10000 * 0x10000 = 0`.
- `check_examples`: the check of `Below 8` returns `7` on `7` and `none` on `8`; the check of `NonZero` returns `none` on `0` and `1` on `1`.
- `threshold_examples`, `mul_underflows`, `rounded_operands_lose_positivity`, `flush_loses_positivity`, `finite_add_overflows`, `positive_inf`: the bit patterns given above.
- `erase_incomplete`: `r := a % a` is `0` for every `a`, so the check `r < 1` never fails, and `erase` keeps it. The entailment is a test on the syntax; it is sound and not complete.
- `trusted_differs`, `erased_differs`, `targets_differ`: on `(65536, 0, 1)` the checked programs reject (`[0, 0]`) and the erased ones return `[0, 1]`.
- `irErased_model_differs`: on `(5, 0, 0)` the contract-erased model program returns `5` (`5 % 0 = 5`) and `index_erased` returns `[0, 1]` (`5 % 1 = 0`).
- `unguarded_rejected`: the erased IR program with the bare `m` as divisor fails the IR check.

`check.sh` adds controls on the tests: four vectors with a wrong result (`index_checked` accepting `a = 65536`, `index_boundary` accepting `m = 0`, `index_erased` rejecting an input, and a value without the remainder) must each fail `check_vectors.py` with exactly one mismatch; six mutated copies of the emitted Rust must each fail `vectors_cpu.rs` on the vectors of the changed function only; the committed cost with one count changed must fail the cost check; and the manifest with one count changed must fail the verification of the tested claims. Four copies of `index_checked` are equal to it on every argument, so no test can detect them: without the check `r < 65536`, without the first check that `m` is not zero, without the second one, and without both checks at the uses (`r < 65536` and the second check of `m`). The last copy is `index_boundary`, and `boundary_agrees` proves the equality. For the other three the equality is an argument in prose (the check removed follows from the ones that remain); no theorem states it.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `evidence_rules`, `contracts_compose`, `u32_propagation`, `u32_conversions`, `real_vs_rounded_positivity`, `positive_is_library_comparison`, `positivity_through_operations`, `finiteness_needs_range`, `erasure_safe`, `boundary_validation_required`, `kernel_model`, `kernel_ir_programs`, `lowering_exact_rust`, `lowering_exact_wesl` |
| tested | `programs_match_model` (the compiled Lean against the model), `reference_matches_python` (the vectors against Python's `int`), `rust_output_parses`, `wesl_output_validates`, `cpu_matches_reference` (the compiled Rust against the vectors and a `u64` reference), `cpu_mutants` |
| assumed | `ir_programs_by_construction` and `positive_is_target_comparison_rust`, `positive_is_target_comparison_wesl` (read from the definitions, and from IEEE 754 and the target scope of the shared library, not theorems), `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `evidence_reaches_lowering`, `target_division_by_zero_rust`, `target_division_by_zero_wesl`, `gpu_values`, `not_covered` |

The vectors are, for each of the three functions, every triple of the 7 edge values `0`, `1`, `2`, `65535`, `65536`, `65537` and `2^32 - 1`, then 3000 pseudo-random triples in three families in turn: inside the contract; three uniform words; and `a` and `b` each one of `65534, …, 65537` with `m` one of `0`, `1`, `2`, `65534`, `65535`, `65536`, `65537` and `2^32 - 1`. A test over these inputs says nothing about other inputs; the theorems do.

The static cost of the emitted functions (`cost.json`, compared with the generator's by `check.sh`) counts, for one call, 4 comparisons with a bound and 8 selects in `index_checked`, 3 and 6 in `index_boundary`, and none and 1 in `index_erased`. It is a count of the operations written, not a measurement of time.

## Assumptions on the platform

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. That the proof inside a refined value costs nothing at run time is a property of Lean's code generator, which is not verified; the theorems state only what the value inside is (`weaken_val`, `map_val`). The vectors come from the definitions compiled by Lean to native code (`lean_runtime_assumed`); `check_vectors.py` compares its output with an independent computation in Python.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The emitted WGSL is validated by naga and not run on a GPU.
- **Python.** `check_vectors.py` trusts Python's `int`.

## Not proven

- **The model of programs with checks is home-made.** `Stmt`, `run`, `Facts`, `infer` and `erase` are written in this package; the IR of the evidentc library has no statement that can fail. The theorems about erasure are relative to this model. Proven about it: each inference rule is one of the propagation rules of the words (`infer_sound`), the facts stay true along a run (`Facts.step_sound`), and erasure keeps the result (`erase_run`). The model has no loops, no branches and no memory, its variables are strings, and a variable that was never assigned reads whatever the environment holds.
- **The IR programs are hand translations.** `index_checked`, `index_boundary` and `index_erased` are written to follow `kernel`, `erase [] kernel` and `erase contract kernel`; nothing translates the model's statements to the IR (claim `ir_programs_by_construction`). The IR programs compute the value before the checks and guard every divisor. What is proven is that the results are equal; for `index_erased` against the contract-erased model program only for `m ≠ 0` (`irErased_model`, `irErased_model_differs`).
- **Evidence does not reach the lowering.** The divisor guard stays in all three functions (see above). No refinement is a type of the shared IR, and nothing here proposes one.
- **Remainder by zero on a target.** Lean's `a % 0 = a` on `BitVec` is the model's value. What Rust (a panic) and WGSL do with a zero divisor is not modelled or tested; the emitted code never divides by zero because of the guard.
- **Erasure is sound and not complete, and nothing is optimal.** A redundant check may be kept (`erase_incomplete`). A fact is a property of one variable; a relation between two variables is expressed only through a bound on each. The number of checks removed is not stated to be the largest possible, and the bounds of the propagation rules are sufficient, not the least ones.
- **Degenerate properties and contracts.** `Below 0` holds of no word, so its check rejects every input, and `Below n` for `n ≥ 2^32` holds of every word; neither is rejected as a property. A list of assumed facts that no environment satisfies (`x < 1` together with `x ≠ 0`) makes `erase_run` vacuous: `erase` then removes checks freely, and the theorem says nothing. Whether a contract is satisfiable is not checked here.
- **A contract is trusted, not checked.** With the contract assumed, the erased program is equal only on inputs that satisfy it, and no theorem or test covers a caller that passes other inputs to `index_erased`.
- **`Positive` and the comparison of a target.** Proven: on every bit pattern, `Positive` is the comparison `0 < x` of the shared library, `Binary32.lt (zero false) x` (`positive_iff_lt`, claim `positive_is_library_comparison`), and for a finite value it is positivity of the represented value (`positive_iff_signedUnits`). Not proven, and assumed (claim `positive_is_target_comparison_rust`, `positive_is_target_comparison_wesl`): that Rust's `0 < x` on an `f32` computes that comparison on every bit pattern, which is the shared library's assumption about its targets. For WGSL the same is assumed only on a value that is not subnormal, infinite or a NaN: WGSL may flush a subnormal operand to zero, so `0 < x` may be false there on a positive subnormal `x`.
- **`flush` is not a model of an implementation.** It replaces a subnormal bit pattern by the zero of its sign. After round to nearest even it is `TwoSum.ftz` of `experiments/two-sum` (`flush_ofRat`), which is a rounding function and so cannot be applied to a bit pattern that is already a result. Which targets flush, and when, is not established, and no operation rounded with `ftz` is treated here.
- **Binary32 scope.** Real quantities are non-negative fractions only. The rules of `+`, `-` and `*` assume finite operands; infinities and NaN as operands, division, square root, and any bounded property other than finiteness are not treated. The range `2^127` of `finite_add` is sufficient and is not the largest one. No binary32 code is emitted: the binary32 statements are about the model of the shared library, and nothing here tests them against a compiler or a GPU.
- **Other refinements and operations.** Subtraction, division, shifts and bitwise operations of words; `i32`, other widths and fixed-point values; inference of refinements for a model language.
- **Values on a GPU.** No GPU run was made.

## Searched before writing

- Lean core v4.19.0: `Subtype`, `Subtype.val` and `Subtype.property` are used. Core has no `Subtype.map` or coercion between subtypes (they are mathlib's `Subtype.map` and `Subtype.impEmbedding`), so `Refined.map` and `Refined.weaken` are defined here with mathlib's meanings. `Fin n` is a bounded natural number, not a bounded 32-bit word.
- evident-std: `Contract.Sound` and `StatePred.nonzero` are reused; it has no composition lemma for contracts.
- The shared evidentc library: `Ir.Expr.nonZero` and `Ir.Expr.below32` are properties of the syntax of an expression, not of a value; `Evidentc.Binary32` has `isFinite`, `isNaN`, `isZero`, `signBit`, `units` and `signedUnits` (reused) and no predicate for a positive value; its comparison `lt` (IEEE 754 compareQuietLess of two values, used by `Evidentc.Ir.FExpr.selectLt`) was added later; `Positive` is kept as the definition, since the proofs read its three conditions, and is proven equal to `lt (zero false) x` (`positive_iff_lt`).
- The other experiments: `overflow-policy` has `checkedWords`, the checked lowerings of array programs, and a bound read off the syntax of one expression (`upper`) that removes one comparison; `conversions` has `IsChecked`, `uNarrowChecked`, `ofU32_spec` and the rounding of whole numbers of units; `two-sum` has the decoding of the binary32 sum and difference, and `TwoSum.ftz`, round to nearest even with a subnormal result replaced by a zero, as a rounding function of a sign and a fraction. All are reused; `flush` is the condition of `ftz` as a function of a bit pattern, related to it by `flush_ofRat`. `runtime-interval` has `Pos` (`+∞`, or finite with a positive value over mathlib's ℝ) and the sign classifier `cls`, whose class `pos` has the condition of `Positive`; its package requires mathlib, so neither is reused, and no theorem here relates `Positive` to them. No experiment has a program model with checks and facts about variables.

## Running

```
bash experiments/refined-values/check.sh
```

`check.sh` builds evident-std, evidentc and this package (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3. `out/` and `.lake/` are build output and are not committed.
