# posterize-f32

Can a kernel that clamps an `f32` be generated from an IR, with the Rust and WGSL that it prints
proven to compute the model, and with the behaviour on a NaN, on infinities and on the two zeros
stated rather than left to the target? The kernel is the posterization of a value (such as a
colour channel) to five levels:

```
posterize(x) = trunc(clamp(x, 0, 1) * 4) * 0.25
m = max(x, 0)      -- 0 if x < 0, otherwise x
c = min(m, 1)      -- 1 if 1 < m, otherwise m
```

## The comparison and the choice, in the shared IR

The comparison and the choice were incubated in this experiment as a sibling IR (its modules
`Compare`, `Select`, `SelectRust` and `SelectWgsl`) and moved into the evidentc library: the
`f32` comparison `Evidentc.Binary32.lt` and `Binary32Ops.lt`, the choice
`Evidentc.Ir.FExpr.selectLt` with `FExpr.min`, `FExpr.max` and `FExpr.clamp`, the Rust `if` and
the WGSL `select` on `f32` operands in the library's target semantics, the lowerings and their
theorems (`Evidentc.Ir.F32Program.toRust?_eval`, `toWgsl?_eval`), and the cost kind `f32.lt`.
This experiment now uses them, and keeps the posterize kernel, its checks and the negative
controls (mutated lowerings of the library's `f32` expressions).

| Module | What it holds |
| --- | --- |
| `PosterizeF32/Kernel.lean` | The posterize program of the library's `f32` IR and its theorems. |
| `PosterizeF32/Mutant.lean` | Mutated lowerings, the negative controls of check.sh. |

`max` and `min` are not primitives. They are the choice `selectLt a b t f` (`t` if `a < b`,
otherwise `f`) on the one comparison `a < b`, which in `Binary32.rne` is IEEE 754
compareQuietLess (`Evidentc.Binary32.lt`): false when an operand is a NaN, false on two zeros, and `-∞` below and `+∞` above
every finite value. `FExpr.max a b` is `b` if `a < b` and `a` otherwise, and `FExpr.min a b` is
`b` if `b < a` and `a` otherwise, the definitions of WGSL's `max` and `min` (§ 17.5.41, § 17.5.42
of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). Both keep their
first operand when the operands are unordered or equal, so a NaN `x` gives a NaN and `-0` gives
`-0`. `FExpr.clamp x lo hi` is `min (max x lo) hi` unless `hi < lo` (`FExpr.clamp_eval_min_max`);
unlike Rust's `f32::clamp`, which panics when `lo > hi` or when a bound is a NaN, it never panics.

The checker refuses a comparison with no variable in either operand (`FExpr.checked`, run by the
checked lowerings `F32Program.toRust?` and `F32Program.toWgsl?`): in Rust two literals would be
compared as `f64`, and in WGSL as a const-expression in `AbstractFloat`. The library's target
semantics give such a comparison no value, so the lowering theorems depend on the check.

The lowerings print the comparison and the choice, never a built-in:

```rust
pub fn posterize(x: f32) -> f32 {
    let m: f32 = if (x) < (0.) { 0. } else { x };
    let c: f32 = if (1.) < (m) { 1. } else { m };
    (((c) * (4.)).trunc()) * (0.25)
}
```

```wgsl
fn posterize(x: f32) -> f32 {
    let m: f32 = select(x, 0., (x) < (0.));
    let c: f32 = select(m, 1., (1.) < (m));
    return (trunc((c) * (4.))) * (0.25);
}
```

Rust's `f32::max` and `f32::min` return the operand that is not a NaN, and WGSL's built-ins may
return either operand when both are subnormal, may not return the expected result on NaNs and
infinities (§ 15.7.2), and its `clamp` may be the median of three values (§ 17.5.10).

WGSL's `select` evaluates both of its values. Under WGSL's Finite Math Assumption (§ 15.7.2) an
overflow or a NaN in the value that is not chosen can still make the result indeterminate, so a
`select` does not guard against such a value. Posterize does not hit this: the values of each
choice are `x`, `0`, `1` or `m`, which compute nothing.

## floor and fract

The second part of the experiment, pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md)
before its definitions and proofs, adds `floor` to the shared `f32` IR and writes the fractional
part from it. It does not change the posterization kernel, its GPU record or its claims above.

- `floor(x)` is one new operation (`Evidentc.Ir.FExpr.floor`; `Evidentc.Binary32.floor` in
  `Binary32.rne`: IEEE 754 roundToIntegralTowardNegative, exact, so `floor(-0.5) = -1` and
  `floor(-0) = -0`), printed as `x.floor()` in Rust and `floor(x)` in WGSL.
- `fract(x)` is not an operation: it is `x - floor(x)` (`Evidentc.Ir.FExpr.fract`), a
  subtraction rounded once, printed as that subtraction in both targets. Rust's `f32::fract` is
  `x - x.trunc()`, with the sign of `x` (`(-0.5f32).fract()` is `-0.5`), and WGSL's built-in
  `fract` is not used.
- `PosterizeF32.Floor` has the programs `floor_of` and `fract_of`, and proves for every binary32
  interface that their Rust and WGSL ASTs return the programs' values (`floorRust_evalF32`,
  `fractRust_evalF32`, `floorWgsl_evalF32`, `fractWgsl_evalF32`), and their values at the
  boundaries (`values_examples`, decided by the kernel).

Results against the hypotheses of the pre-registration:

- H1, held (tested): `Binary32.floor` has the bits of the build machine's `floorf` on the inputs
  of the `#guard` tests of `Evidentc/Target/Binary32.lean`.
- H2, held (proven): the four lowering theorems and `floorWgsl_noConstArith`,
  `fractWgsl_noConstArith`; check.sh prints their axioms.
- H3, held (tested): the compiled Rust equals the Lean vectors (20042 inputs) and an f64
  specification on all `2^32` bit patterns, under bit equality up to NaN.
- H4, held (tested, not proven): over all `2^32` bit patterns, `x - floor(x)` rounds on exactly
  the `1048576000` predicted inputs (finite negative `x` with `|x| < 1/2` not a multiple of
  `2^-24`) and is `1` on exactly the `855638016` inputs of `[-2^-25, 0)`; no finite result lies
  outside `[0, 1]`. Counted with TwoSum, independent of the Lean model.
- H5, refuted in part and not tested in part. As registered, H5 requires every output of the
  existing generators, manifests included, to be byte-identical. Every literal `lake exe
  generate` command of the check.sh of the 40 experiments that do not require mathlib, 218
  outputs (Rust, WGSL and WESL text, vectors, manifests, cost files, fingerprints), was run
  before and after the addition: 217 are byte-identical, and this experiment's manifest is not,
  since it gains the claims below; that output refutes H5 as written. The Rust, WGSL and WESL
  text, vectors and cost files of those 40 experiments are all unchanged. The 14 experiments that
  require mathlib were not compared, so H5 is not tested for them. Deviation: the registration
  did not foresee that the manifest of the experiment that records the new claims changes.
- Controls: `trunc` in place of `floor`, and `x - trunc(x)` in place of `fract`, each differ on
  8036 of the vector inputs, all of them negative.

Assumed, not proven: that Rust's `f32::floor` is `Binary32.floor` (`rust_floor_is_binary32_floor`),
and what WGSL allows for `floor` and `x - floor(x)` (`wgsl_floor_semantics_scope`; the wording of
the WGSL sections was read from the editor's draft through a summarizing tool, not verbatim).
Nothing here runs the WGSL on a GPU.

## step and selectLe

The module and checks of this section were written after `selectLe` and `step` had been written
and proven in the shared library, as a check of their use; they are not a test of a
pre-registered hypothesis. They do not change the posterization kernel, the floor programs or
their claims above.

- `PosterizeF32.SelectLe` has two programs: `step_of`, `step(0.5, x)`
  (`Evidentc.Ir.FExpr.step`: `1.0` if `0.5 ≤ x`, otherwise `0.0`), and `select_le`,
  `selectLe x y 1.0 0.0` (`Evidentc.Ir.FExpr.selectLe`: `1.0` if `x ≤ y`, otherwise `0.0`). In
  `Binary32.rne`, `≤` is IEEE 754 compareQuietLessEqual (`Evidentc.Binary32.le`): false when an
  operand is a NaN, true on two zeros of either sign. Both are definitions on `selectLt` in the
  library, so the existing lowerings print them as comparisons `<` and choices; neither Rust's
  `<=` nor WGSL's built-in `step` is printed (check.sh searches the emitted files).
- Proven (claim `select_le_ir_value`): both programs are checked (`stepProgram_checked`,
  `selectLeProgram_checked`); their values in `Binary32.rne` are `1.0` if `0.5 ≤ x`,
  respectively `x ≤ y`, and `+0` otherwise, on every bit pattern (`stepProgram_eval`,
  `selectLeProgram_eval`, from the library's `FExpr.step_rne` and `FExpr.selectLe_rne`); at the
  boundaries, decided by the kernel, `step(0.5, x)` is `+0` on a NaN and `1.0` on `0.5` and on
  `+∞`, and `select_le` is `1.0` on `(+0, -0)` and `(-0, +0)` and `+0` when either operand is a
  NaN (`select_le_examples`); for every binary32 interface the Rust and WGSL ASTs return the
  programs' values (`stepRust_evalF32`, `selectLeRust_evalF32`, `stepWgsl_evalF32`,
  `selectLeWgsl_evalF32`), and no comparison or choice of the WGSL is a const-expression
  (`stepWgsl_noConstArith`, `selectLeWgsl_noConstArith`).
- Tested (claim `select_le_wesl_output_validates`): the emitted WESL validates with naga-cli
  30.0.2. Nothing here runs it.
- Tested (claim `select_le_cpu_matches_oracle`): the emitted Rust, built with rustc 1.97.1 on
  x86_64 Linux, is compared by bits with an oracle written with Rust's own `<=` on `f32`
  (`select_le_cpu.rs`), independent of the Lean model: `step_of` on 19 bit patterns (both
  zeros, subnormals, `0.5` and its neighbours `0x3EFFFFFF` and `0x3F000001`, `±1`, `-0.5`, the
  largest finite values, `±∞`, a quiet NaN, a NaN with a payload, a negative NaN and a
  signalling NaN), 0 mismatched and 5 results `1.0`, and `select_le` on all 361 ordered pairs of
  them, 0 mismatched and 121 results `1.0`. On these inputs the oracle differs from the same
  choice written with `<` on 4 inputs (the NaNs, for `!(x < 0.5)`) and 17 pairs (equal values
  and the two zeros, for `x < y`), so the inputs tell `≤` from `<`. A test of finitely many
  inputs on one platform, not a theorem; that Rust's `<` and `<=` on `f32` are compareQuietLess
  and compareQuietLessEqual is assumed from the Rust documentation (as in
  `rust_f32_is_ieee_binary32`), not proven.

exp-total writes `x ≤ 87` as `x < P`, with `P = 0x42AE0001` the successor of `87`
(`experiments/exp-total/ExpTotal/Program.lean` lines 12, 22 and 39;
`experiments/exp-total/PREREGISTRATION.md` line 17), which `selectLe` replaces; that experiment is
not changed here. The claims of this section are only the theorems and tested claims listed
above. They add three claims to the manifest (`select_le_ir_value`,
`select_le_wesl_output_validates`, `select_le_cpu_matches_oracle`), so the output of
`lake exe generate manifest` changes; the claims of the sections above are unchanged.

## Prior work

The search for prior work on the comparison (Lean core's `Float32`, Batteries, mathlib, and
upstream equivalents such as IEEE 754 § 5.11, SMT-LIB `fp.lt`, Flocq, CompCert, Isabelle's
`IEEE_Floating_Point`, Rust's `PartialOrd for f32` and WGSL § 8.9) is recorded in the docstring
section "Prior work" under "Comparison" of `Evidentc/Target/Binary32.lean`, next to
`Evidentc.Binary32.lt`.

## Claims

The generator writes them to `lake exe generate manifest`; check.sh checks the tested ones
against what it observes (`tested-claims.txt`).

- **proven** `ir_value`: the program is checked, and its value in `Binary32.rne` is
  `PosterizeF32.value` on every bit pattern (`PosterizeF32.program_eval`), with the values on
  the special values decided by the kernel (`PosterizeF32.value_examples`).
- **proven** `comparison_semantics`: `<` on NaN, zeros and infinities and its transitivity
  (`Evidentc.Binary32.lt_of_isNaN_left`, `lt_of_isNaN_right`, `lt_zero_zero`,
  `lt_inf_of_isFinite`, `neg_inf_lt_of_isFinite`, `lt_trans`), the values of `min` and `max`
  (`Evidentc.Ir.FExpr.min_evalWith`, `FExpr.max_evalWith`) and `clamp` as `min (max x lo) hi`
  (`FExpr.clamp_eval_min_max`); theorems of the evidentc library, whose axioms check.sh prints.
- **proven** `rust_ast_denotes_program`, `wgsl_ast_denotes_program`: the Rust and WGSL ASTs
  return the program's value over every binary32 interface
  (`PosterizeF32.posterizeRust_evalF32`, `PosterizeF32.posterizeWgsl_evalF32`), in the library's
  target semantics (`Evidentc.Rust.F32FnDef.evalF32`, `Evidentc.Wgsl.F32FnDef.evalF32`).
- **assumed** `rust_f32_is_ieee_binary32`: Rust's `<` on `f32` is IEEE 754 compareQuietLess
  (from the documentation of `PartialOrd for f32`; not proven, and compared with the build
  machine's `Float32` `<` by `#guard` on 175,561 pairs only), and its `*` and `f32::trunc` are the
  model's, up to the bits of NaN results: a NaN result is any NaN, with sign and payload
  unspecified, so results are compared with bit equality up to NaN (`scripts/f32_results.rs`).
- **assumed** `wgsl_f32_ast_semantics_scope`: where WGSL can differ. On finite operands the WGSL
  result equals the model's apart from the flushing of subnormals and the sign of zero: a
  subnormal may be flushed to zero, which can change a comparison (`-1e-45 < 0` is true, and
  false once flushed), and the sign of a zero may be ignored. The results for a NaN or an
  infinite `x` are excluded (the Finite Math Assumption makes them indeterminate).
- **tested** `rust_output_parses`, `wesl_output_validates`: rustc 1.97.1 and naga-cli 30.0.2.
- **tested** `reference_matches_python`: the Lean vectors equal an implementation in Python with
  exact rational arithmetic on 20027 inputs.
- **tested** `cpu_matches_reference`, `cpu_exhaustive`: the compiled Rust agrees with the
  vectors, and with a specification computed in f64 on all 2^32 bit patterns (x86_64 Linux),
  under bit equality up to NaN (`scripts/f32_results.rs`: the same bits on results that are not
  NaN, the sign of zero included, and a NaN for a NaN). Plain bit equality does not hold: the
  NaN argument goes through `*` and `trunc`, and 40 of the 41 NaN results of the vectors, and
  16777213 of the 16777214 of the bit patterns, have other bits than the model's or the
  specification's NaN `0x7FC00000`.
  `check.sh` also shows that the comparison passes a NaN of other bits and fails a NaN result
  changed to `+0` and a `+0` result changed to a NaN.
- **tested** `negative_controls_rust` and `negative_controls_wesl` (the Rust and the WGSL half
  of one check): three mutated lowerings (`PosterizeF32.Mutant`; the lowering
  is mutated, not the emitted text): the operands of `min` exchanged, those of `max` exchanged,
  and the targets' built-in `max` and `min` in place of the comparisons. In Rust each compiles
  and fails on 41, 42 and 42 of the vector inputs: the NaN inputs for all three, and `-0` for the
  last two. In WGSL each validates with naga; nothing here runs WGSL, so they are caught by the
  Lean semantics of the WGSL AST on the vectors (41 and 42 inputs for the exchanges; the built-in
  mutant has no value there) and, for the built-in one, also by the search for built-in calls.
  An exchange changes the result only where the operands are unordered or equal, so only vectors
  with a NaN or `-0` catch it.
- **tested** `gpu_values`: `experiments/gpu-conformance/run-posterize.sh` (run in the
  `gpu-conformance` workflow on pull requests that touch an experiment, the compiler or the
  library, and on main; not a required check; record
  `experiments/gpu-conformance/records/posterize.json`, run of 2026-12-06) runs the
  emitted WGSL on Mesa lavapipe (`mesa-vulkan-drivers` 26.2.4-1ubuntu1~26.04.1, adapter
  "llvmpipe (LLVM 22.1.2, 256 bits)", a Vulkan driver that runs on the CPU) through wgpu 30.0.2
  and compares it with the emitted Rust (rustc 1.97.1, release profile, x86_64 Linux) on the
  20027 vector inputs and on all 2^32 bit patterns. The inputs outside
  `wgsl_f32_ast_semantics_scope` (NaN, infinite and subnormal `x`) are run but not compared; on
  the others (4261412866 bit patterns, 19841 vector inputs) the results must be equal under bit
  equality up to NaN (`scripts/f32_results.rs`), a zero of either sign accepted for a zero.
  0 mismatched. Among the excluded inputs, 8388607 bit patterns and 63 vector inputs gave
  different results on this driver: 8388607 is 2^23 - 1, the number of subnormals of one sign,
  consistent with the driver flushing them to zero, which WGSL allows (which inputs differ is
  not recorded; on Ubuntu 24.04's Mesa 25.2.8 every result was equal). The 16777214 + 41 NaN
  results all had the bits of the CPU's NaN. A negative control (the upper bound of the clamp
  compared as 2) differs on 22 vector inputs and 6291457 bit patterns.
- **unknown** `gpu_values_other_platforms`: the WGSL function is not run on another driver or on
  GPU hardware.

The static cost of the emitted function (`Evidentc.Cost`, `cost.json`, checked by check.sh) counts
each comparison as `f32.lt` and each choice as `select`: 2 of each, 2 `f32.mul` and 1
`f32.trunc`, in Rust and in WGSL.

## Running

```sh
bash experiments/posterize-f32/check.sh
```

It needs Lean (through elan), Python 3, rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli
30.0.2. The exhaustive check runs the compiled function on all 2^32 bit patterns.

The GPU run is separate: after check.sh, `bash experiments/gpu-conformance/run-posterize.sh`
(lavapipe and the Vulkan loader, as in `experiments/gpu-conformance/README.md`). The
`gpu-conformance` workflow runs it, and it fails when the run differs from the committed record.
check.sh verifies the claim `gpu_values` against that record, not against a new run.
