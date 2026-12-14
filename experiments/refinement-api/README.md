# refinement-api

A refined target API derived from a contract and its evidence, for the nonzero state of xorshift32. The model, its contract (a nonzero state in, a nonzero state out) and the theorem that discharges it are those of `experiments/integer-prng`; the vocabulary of values with evidence and the theorems on rounded positivity are those of `experiments/refined-values`. Both are used through Lake path dependencies, and their proofs are not repeated. The proofs use Lean core, evidentc and evident-std only (no mathlib).

A refinement enters and persists in three ways, and each is one kind of entry of an API description:

| Entry | Signature | What justifies it |
|---|---|---|
| `raw` | `u32 → u32` | nothing: it claims nothing |
| `const` (proof-backed introduction) | a constant of the refined type, built with the unchecked constructor | the predicate holds of the value |
| `checked` (boundary validation) | `u32 → Option<refined>` | the function is the checked form of the identity on the predicate (`Conversions.IsChecked`) |
| `preserving` (invariant preservation) | `refined → refined`, built with the unchecked constructor and no run-time check | the contract is sound for the step (`Evident.Verification.Contract.Sound`) |

This experiment tests three hypotheses of `docs/type-realization-plan.md` (H11, H12, H13). Other examples of that plan are separate experiments.

## Design

**Description and derivation** (`RefinementApi/Api.lean`). `Entry` is one item of the target API and `Entry.Justified` is the proposition in the table. A model author supplies a constant with a proof (`ConstRequest`) and a step: an operation list, a contract, and the evidence that the contract is sound for the step, which is either a Lean proof or absent (`StepRequest`, `Evidence`). `derive` builds the description: the raw step, the constant and the checked constructor always, and the `preserving` entry only from a proof. Because the evidence is a proof term, a request that claims evidence it does not have does not elaborate.

**The published API** is `derive seedRequest stepRequest`: the seed `1` with `seed_holds`, and `IntegerPrng.xorshift32` with `IntegerPrng.stepContract` and `IntegerPrng.stepContract_sound`. `lake exe generate describe` prints it:

```
raw xorshift32_step: u32 -> u32
const XORSHIFT32_SEED: NonZeroU32 = 1 by RefinementApi.seed_holds
checked xorshift32_state: u32 -> Option<NonZeroU32>
preserving xorshift32_next: NonZeroU32 -> NonZeroU32 by IntegerPrng.stepContract_sound
```

**Rust** is generated from the description, one item for each entry (`lake exe generate rust`):

```rust
pub fn xorshift32_step(state: u32) -> u32 {
    let mut x = state;
    x ^= x << 13u32;
    x ^= x >> 17u32;
    x ^= x << 5u32;
    x
}

pub const XORSHIFT32_SEED: NonZeroU32 = {
    // SAFETY: RefinementApi.seed_holds proves that 1 satisfies the predicate.
    unsafe { NonZeroU32::new_unchecked(1u32) }
};

pub fn xorshift32_state(word: u32) -> Option<NonZeroU32> {
    NonZeroU32::new(word)
}

pub fn xorshift32_next(state: NonZeroU32) -> NonZeroU32 {
    // SAFETY: IntegerPrng.stepContract_sound proves that the step maps every state that satisfies the
    // predicate of the parameter to one that satisfies the predicate of the result.
    unsafe { NonZeroU32::new_unchecked(xorshift32_step(state.get())) }
}
```

Only the raw step is printed from an AST: it is the Rust AST of the checked lowering of `experiments/integer-prng` (`IntegerPrng.rustStepOf`), for which `IntegerPrng.xorshift32Rust_eval` is proven. The constant, the checked constructor and the refined step are fixed text for each kind of entry, filled with the names of the entry, the Rust type of its predicate (`Evidentc.ContractTarget.rustType`) and the name of its theorem. The Rust AST of the shared library has no `NonZeroU32`, no `Option`, no constant item and no `unsafe` block, so these three items are **tested against the vectors of the Lean model, not proven through lowering**.

**WGSL** (`lake exe generate wesl`) has the raw step, printed from the WGSL AST of the checked lowering (`IntegerPrng.wgslStepOf`, `IntegerPrng.xorshift32Wgsl_eval`), the constant as a `u32`, and every refinement as a comment. What the WGSL side can and cannot promise:

- It can promise that the body of the step is the lowered model, so the result is nonzero whenever the argument is (`IntegerPrng.stepContract_sound`, through the lowering theorem).
- It cannot promise that the argument is nonzero. The emitted WGSL has no type that restricts a `u32`, and naga validates a module that calls `xorshift32_step(0u)` (`check.sh`). The invariant lives in the generator (for the constant) and at the host boundary (for a buffer), not in a WGSL type. The host boundary for a seed buffer is `gpu_seed_buffer(&[NonZeroU32])` of `experiments/integer-prng`, with its own compile-fail test; it is not emitted again here.

**The control** is `badOps`, the model with its last shift amount `5` replaced by `0`. `x ^ (x << 0)` is `0`, so this step sends every state to `0`.

**Rounding** (`RefinementApi/Rounding.lean`) states what the theorems of `experiments/refined-values` mean for the type of a rounded result.

## Theorems

`lake env lean Axioms.lean` lists 44 names: the 25 of this package and 19 of `experiments/integer-prng`, `experiments/refined-values` and `experiments/conversions` that the claims rely on. `check.sh` accepts the reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`).

| Theorem | Statement |
|---|---|
| `derive_justified` | every entry of every derived description is justified |
| `derive_preserving_sound` | a `preserving` entry of a derived description has a contract that is sound for its step |
| `derive_preserving_iff` | a derived description has a `preserving` entry if and only if the request carries a proof |
| `derive_consistent` | every derived description is consistent: its refined step, if any, has the operation list of its one raw step (`Consistent`) |
| `mixed_justified`, `mixed_not_consistent` | the list `mixed` (the raw step of `badOps` next to the refined step of the model) has every entry justified and is not consistent |
| `checked_justified` | a `checked` entry is justified for every predicate of the contract language (from `RefinedValues.Refined.check_isChecked`) |
| `api_eq`, `api_justified`, `seed_holds` | the published description is the four entries above, and each is justified; `1 ≠ 0` |
| `next_val` | on refined values the refined step is `IntegerPrng.step` lifted by its contract (`RefinedValues.Refined.map`), and its representation is the step of the representation |
| `checkWord_nonzero`, `checkWord_examples` | the checked constructor of the nonzero predicate returns `none` on `0` and the word on every other word; `none` on `0`, `1` on `1`, `0xFFFFFFFF` on `0xFFFFFFFF` |
| `badStep_eq_zero`, `badStep_one` | the step of `badOps` is `0` on every state; `1 ≠ 0`, `badStep 1 = 0`, and `step 1 = 270369` |
| `badStep_not_sound`, `badStep_evidence` | `stepContract` is not sound for the step of `badOps`, so every request for it with that contract has no evidence |
| `derive_badStep`, `badApi_eq`, `justified_no_badStep` | the description derived from any such request is the raw step, the constant and the checked constructor; no list of justified entries, derived or not, has a `preserving` entry for `badOps` with `stepContract` |
| `round_not_preserving` | it is not the case that every positive quantity `p / q` rounds to a `Positive` binary32 value |
| `mul_not_preserving` | it is not the case that the binary32 product of two finite `Positive` values is `Positive` |
| `mulPositive_val` | the product typed as `Positive` under the side condition `2^149 < 2 · (units x · units y)` has the product as its representation |
| `mul_check_examples` | the run-time check of `Positive` after the product returns `none` on `0x0D800000 · 0x0D800000` and `0x3F800000` on `0x3F800000 · 0x3F800000` |
| `positive_converts_to_zero` | `0x3F000000` (`0.5`) is finite and `Positive`, and converts to `0` under the models of Rust's `as`, of WGSL's conversion and of the checked conversion of `experiments/conversions` |

## Hypotheses

### H11: the three ways a refinement enters and persists can each be generated from the contract

**Partly supported; the plan's refutation condition is met on the points listed below.**

What holds:

- The description of the API is derived from `stepContract` and `stepContract_sound` (`api_eq`), and every entry of a derived description is justified (`derive_justified`); a refined step is in it exactly when the request carries a proof (`derive_preserving_iff`).
- The checked constructor returns no value for `0`: proven for the model (`checkWord_examples`) and tested on the compiled Rust (the vector `state 0 = none`).
- A step that does not preserve the refinement gets no refined signature: proven (`derive_badStep`, `justified_no_badStep`), and tested (`generate describe bad` prints three entries; `vectors_cpu.rs` does not compile against `generate rust bad`, E0425; `negative/BadEvidence.lean`, which claims the model's theorem for `badOps`, fails to elaborate with a type mismatch). rustc rejects an unrefined `u32` passed to `xorshift32_next` with E0308.

What is refuted:

- *The derivation needs information that the contract does not hold.* The contract is two predicates. The derivation also needs: the proof that the contract is sound for the step; the value of the constant and the proof that the predicate holds of it; the names of the items; and, for Rust, how values of the type of a predicate are built and read (`new`, `new_unchecked`, `get`), which `Evidentc.ContractTarget` does not hold (it has the type name only).
- *"Not written as fixed text" does not hold for the emitted code.* The constant, the checked constructor and the refined step are fixed Rust text, one template for each kind of entry. What is derived is which entries exist and what fills the templates. No theorem relates the text of these items to their entries; they are tested on the vectors.

Deviation from the plan: the plan describes this experiment as deriving the host boundary for WGSL from the contract as well. It is not derived here. The host boundary is `gpu_seed_buffer` of `experiments/integer-prng`, referred to and not generated from the description.

### H12: target type checking is not semantic proof

**Supported.** Two hand-mutated copies of the emitted Rust compile under rustc 1.97.1 with `-Dwarnings`, and `vectors_cpu.rs`, which binds every item at its refined type, compiles against each; only the comparison with the vectors of the model rejects them, both at the line `step 1`, whose vector is `270369`:

| Mutant | Compiles | Result at `step 1` |
|---|---|---|
| a step that is not the modelled one: first shift amount `12` | yes | `135201` |
| the non-preserving step `badOps` under the signature `NonZeroU32 -> NonZeroU32`, through the same unchecked constructor: last shift amount `0` | yes | `0` (`badStep_one`) |

The limit: for the second mutant the mismatch is found on the raw step that the refined step wraps. `vectors_cpu.rs` does not call the refined step where the raw step returns `0`, because that call would construct a `NonZeroU32` from `0`, which is undefined behaviour. For the same reason a third mutant, the checked constructor without its check, is not run.

### H13: rounding destroys a mathematical refinement

**Supported** at the model and on a compiled case; whether a target type can state the side condition is **unknown**.

- The existing theorems, cited: `RefinedValues.real_positive_not_rounded` and `RefinedValues.threshold_examples` (`1/2` unit of `2^-149` rounds to the bits `0x00000000`, `3/4` unit to `0x00000001`), `RefinedValues.mul_underflows` (`2^-100 · 2^-100`, bits `0x0D800000`, is `0x00000000`), `RefinedValues.rounded_operands_lose_positivity` (the words `2^24 + 1` and `2^24` convert to one value and their difference is `0x00000000`).
- What the type of a rounded result may carry: not the refinement unconditionally (`round_not_preserving`, `mul_not_preserving`); the refinement under a proven side condition (`RefinedValues.positive_of_ge_min` for rounding, `mulPositive_val` with `RefinedValues.positive_mul_iff` for the product); or the refinement after a run-time check (`mul_check_examples`). A conversion to an integer loses it as well (`positive_converts_to_zero`). A refinement can also survive a rounding that changes the value: every nonzero word converts to a finite `Positive` value (`RefinedValues.positive_ofU32`), although `2^24 + 1` is rounded to the bits `0x4B800000` of `2^24` (`Conversions.ofU32_boundaries`).
- The compiled case: `rounding_cpu.rs`, written by hand, prints the 9 pinned values from compiled Rust, and `check.sh` requires the text to equal the Lean model's. Its type `Positive` (a private field and a checked constructor) returns a product only after the check, and returns `None` for `2^-100 · 2^-100`.
- Open: the side condition of the product relates two run-time values. Whether a Rust or WGSL type at the pinned versions can state it was not investigated (claim `target_side_condition_expressible_rust`, `target_side_condition_expressible_wesl`, unknown); the control uses a check.

## Negative controls

Decided by the kernel, each with the value it evaluates to: `badStep_one` (`1 ↦ 0`, model `270369`), `checkWord_examples` (`0 ↦ none`), `mul_check_examples`, `positive_converts_to_zero`, and the cited theorems above.

In `check.sh`:

- `negative/BadEvidence.lean` must fail to elaborate with exactly one error, a type mismatch at line 18; the request for the model in the same file elaborates.
- The description and the Rust derived for `badOps` must have no refined step, and `vectors_cpu.rs` must not compile against that Rust (E0425 at `vectors_cpu.rs:23:60`).
- `generate rust mixed` must print nothing and exit with code 1: the generator refuses a list whose refined step is not the operation list of its raw step, although every entry of it is justified.
- Five lines with a wrong result (`state 0 = 0`, `next 1 = 0`, `step 1 = 135201`, `next 0 = 0`, and `mul 0d800000 0d800000 = 00000001`) must each fail `check_vectors.py` with exactly one mismatch, at the added line.
- `reject_u32.rs` must fail with exactly one error, E0308 (expected `NonZero<u32>`, found `u32`), at the marked call, and must compile without that call.
- The two mutants above must compile and fail `vectors_cpu.rs` with the pinned first mismatch. These are all the mutants that are run. Not run, so not detected by any test here: the checked constructor without its check, and a constant whose value is `0`; no theorem covers them either, since no theorem is about the emitted text of those items.
- naga must accept the emitted WESL followed by a call `xorshift32_step(0u)`.
- The manifest with one count changed must fail the verification of the tested claims.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `derivation_sound`, `published_api`, `non_preserving_step_refused`, `raw_step_lowering_rust`, `raw_step_lowering_wesl` (theorems of `experiments/integer-prng`), `rounding_loses_refinement` |
| tested | `vectors_match_python`, `rust_output_parses`, `wesl_output_validates`, `wgsl_accepts_zero`, `cpu_matches_vectors`, `unrefined_argument_rejected`, `generator_refuses_bad_step`, `mutants_compile_and_fail_vectors`, `rounding_cpu_matches_lean` |
| assumed | `theorem_names_are_labels`, `refined_items_not_lowered`, `wgsl_has_no_refinement_type`, `positive_is_target_comparison`, `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `target_side_condition_expressible_rust`, `target_side_condition_expressible_wesl`, `gpu_values`, `not_covered` |

The vectors are the constant, then, for each of 1064 words (64 boundary words: `0`, `1`, `2`, the powers of two, their predecessors and `2^32 - 1`; and 1000 pseudo-random words from SplitMix64), the raw step, the checked constructor and, for a nonzero word, the refined step: 3192 lines. A test over these inputs says nothing about other inputs; the theorems do.

## Assumptions on the platform

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. The vectors and the rounding lines come from the definitions compiled by Lean to native code (`lean_runtime_assumed`); `check_vectors.py` compares them with an independent computation on Python's `int` and `fractions`.
- **Rust.** That the evaluator of the Rust AST agrees with rustc on the raw step and that the printer prints that AST is assumed (`rust_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). That `NonZeroU32::new` returns `None` exactly on `0`, and that `new_unchecked` and `get` keep the word, is read from the documentation of `core::num::NonZero` (`refined_items_not_lowered`). That Rust's conversion of an `f64` to `f32` is the rounding of the model is assumed, and compared on two values. That `x > 0.0` tests `Positive` is assumed (`positive_is_target_comparison`): `Positive` is proven equal to the shared library's comparison `0 < x` (`RefinedValues.positive_iff_lt` of `experiments/refined-values`), and `x > 0.0` is `0.0 < x` (`PartialOrd::gt`), and that Rust's `<` on `f32` computes that comparison is the library's assumption about its targets.
- **WGSL.** The emitted WGSL is validated by naga 30.0.2 and not run on a GPU. That WGSL has no type that can carry the predicate (no private members, no opaque user types, no visibility of declarations) was not verified against the text of the WGSL specification for this experiment (`wgsl_has_no_refinement_type`); what is tested is that naga accepts a call with `0`.

## Not proven

- **The description is home-made.** `Entry`, `Entry.Justified`, `Evidence`, the requests and `derive` are written in this package. Proven about them: the meaning of `checked` is the checked form of the identity of `experiments/conversions` and holds of the check of `experiments/refined-values` (`checked_justified`); the meaning of `preserving` is `Evident.Verification.Contract.Sound`; and the derivation emits a refined step exactly from a proof (`derive_preserving_iff`). `Justified` is weak where there is nothing to prove: for `raw` it is `True`; for `checked` it is a statement about Lean's `checkWord`, which holds for every predicate and says nothing about a target; for `const` it is that the predicate holds of the value; for `preserving` it is `Contract.Sound`. `derive_justified` passes on the proofs that the requests carry and adds none, and `derive_preserving_iff` does not tie the operation list or the contract of the entry to the request's.
- **Justification is per entry.** It does not relate the entries of a list to each other, and the emitted refined step calls the raw step by name. A list whose raw step and refined step are different operation lists can have every entry justified and would put the result of one step under the theorem of another (`mixed_justified`). The generator therefore prints Rust and WGSL only for a list that passes `Consistent`, and refuses any other; every derived description passes (`derive_consistent`) and `mixed` does not (`mixed_not_consistent`). `Consistent` compares operation lists only: it does not check names, contracts or the constant.
- **No theorem is about the emitted text of the refined items.** The constant, the checked constructor and the refined step are printed from fixed text, outside the Rust AST of the shared library. The soundness theorem says that the description is justified, not that the Rust items mean what their entries say. A refinement-carrying IR or AST is not designed here.
- **Theorem names are labels.** The name printed in a SAFETY comment is a string carried next to the proof; nothing relates the two (`theorem_names_are_labels`). `check.sh` requires only that each printed name is listed in `Axioms.lean`.
- **The unsafe code rests on the model, the lowering assumptions and the library.** `new_unchecked` is sound in `xorshift32_next` if the compiled raw step computes `IntegerPrng.step`. That is proven for the Rust AST and assumed for rustc and the printer.
- **One predicate, one argument.** The contract language of evident-std has the predicate `nonzero` only, on one 32-bit state. `derive` takes one constant and one step. Requests are not checked for sense: a constant and a step may name different predicates, and two items may be given the same name; the raw step must have the name that the lowering of `experiments/integer-prng` gives it, or generation fails.
- **Vacuous contracts.** A contract that no input satisfies is sound for every step, so `derive` would emit a refined step for it. Whether a contract is vacuous is the subject of `experiments/contract-vacuity` and is not checked here.
- **One non-preserving step.** `badOps` is one operation list, constant `0`. Which other operation lists preserve the predicate is not stated; that the first mutant (shift amount `12`) preserves it is not proven and not needed.
- **Undefined behaviour is not executed.** No test runs the refined step of the non-preserving mutant on a state it sends to `0`, the checked constructor without its check, or a constant built from `0`. What rustc does with `new_unchecked(0)` in a constant item was not tested. No safe code that breaks the invariant of `NonZeroU32` is known to this experiment; unsafe code can.
- **WGSL.** The predicate is not enforced in WGSL at all, and a host boundary is not derived from the description (that of `experiments/integer-prng` is reused as it is). No GPU run was made.
- **Rounding.** Binary32 in the model of the shared library, round to nearest even; other rounding modes, other formats, division, infinities and NaN as operands are not treated. Lean's `x / 0 = 0` does not arise: there is no division. The real quantities are those of `experiments/refined-values` (non-negative fractions `p / q`, kept as two naturals). `rounding_cpu.rs` is hand-written, compared on 9 values, and its `Positive` type is a control, not generated code. No overflow occurs in the integer part: the step uses xor and shifts by constants below 32 only.

## Searched before writing

- `Evidentc.ContractTarget` maps a predicate to a Rust type name and a WGSL condition (reused). It has no description of an API and no constructors.
- `experiments/integer-prng`: `step`, `xorshift32`, `stepContract`, `stepContract_sound`, `rustStepOf`, `wgslStepOf` and their theorems are reused. Its generator fills one fixed template with the contract's type names for every operation list, its mutants included, with no evidence as an input; that is the gap this experiment addresses. Its `gpu_seed_buffer` and compile-fail test for the host boundary are referred to, not copied.
- `experiments/refined-values`: `Refined`, `Refined.check`, `Refined.map`, `NonZero`, `Positive`, `Finite` and the theorems on rounded positivity are reused; it has no API description. `experiments/conversions`: `IsChecked`, `rustAsU32`, `wgslToU32`, `toU32Checked` and `ofU32_boundaries` are reused.
- `experiments/contract-vacuity` is about contracts that carry no information; it does not describe an API.
- Lean core v4.19.0: `Subtype` (through `Refined`). No notion of a target API with refinements was found in Lean core, Evidentc, evident-std or the other experiments (searched for `NonZeroU32`, `new_unchecked`, descriptions of signatures and entries).

## Running

```
bash experiments/refinement-api/check.sh
```

`check.sh` builds evident-std, evidentc and this package (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust for the model and for the control, WESL, the description, vectors, rounding lines, manifest), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs`, the compile-fail cases, the mutants and `rounding_cpu.rs`, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3; no external crate is used. `out/` and `.lake/` are build output and are not committed.
