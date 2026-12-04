# posterize-f32

Can a kernel that clamps an `f32` be generated from the shared IR, with the Rust and WGSL that
it prints proven to compute the model, and with the behaviour on a NaN, on infinities and on
the two zeros stated rather than left to the target? The kernel is the posterization of a value
(such as a colour channel) to five levels:

```
posterize(x) = trunc(clamp(x, 0, 1) * 4) * 0.25
m = max(x, 0)      -- 0 if x < 0, otherwise x
c = min(m, 1)      -- 1 if 1 < m, otherwise m
```

`max` and `min` are not primitives of the IR. They are the choice `selectLt a b t f` (`t` if
`a < b`, otherwise `f`) on the IR's one `f32` comparison, `a < b`, which in the IR's semantics
is IEEE 754 compareQuietLess (`Evidentc.Binary32.lt`): false when an operand is a NaN, false on
two zeros, and `-∞` below and `+∞` above every finite value. `Evidentc.Ir.FExpr.max a b` is `b`
if `a < b` and `a` otherwise, and `Evidentc.Ir.FExpr.min a b` is `b` if `b < a` and `a`
otherwise, the definitions of WGSL's `max` and `min` (§ 17.5.41, § 17.5.42 of the WGSL
specification, W3C Candidate Recommendation Draft, 28 November 2026). Both keep their first
operand when the operands are unordered or equal, so a NaN `x` gives a NaN and `-0` gives `-0`.

The lowerings print that comparison and choice, never a built-in:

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
infinities (§ 15.7.2), and its `clamp` may be the median of three values (§ 17.5.10). Printing
the comparison keeps the result the model's wherever the target computes `<` as IEEE 754 does.

## Claims

The generator writes them to `lake exe generate manifest`; check.sh checks the tested ones
against what it observes (`tested-claims.txt`).

- **proven** `ir_value`: the program is checked, and its value in `Evidentc.Binary32.rne` is
  `PosterizeF32.value` on every bit pattern (`PosterizeF32.program_eval`), with the values on
  the special values decided by the kernel (`PosterizeF32.value_examples`).
- **proven** `comparison_semantics`: `<` on NaN, zeros and infinities
  (`Evidentc.Binary32.lt_of_isNaN_left`, `lt_of_isNaN_right`, `lt_zero_zero`,
  `lt_inf_of_isFinite`, `neg_inf_lt_of_isFinite`) and the values of `min` and `max`
  (`Evidentc.Ir.FExpr.min_evalWith`, `Evidentc.Ir.FExpr.max_evalWith`).
- **proven** `rust_ast_denotes_program`, `wgsl_ast_denotes_program`: the Rust and WGSL ASTs
  return the program's value over every binary32 interface (`PosterizeF32.posterizeRust_evalF32`,
  `PosterizeF32.posterizeWgsl_evalF32`).
- **assumed** `rust_f32_is_ieee_binary32`: Rust's `<`, `*` and `f32::trunc` are the model's.
- **assumed** `wgsl_f32_ast_semantics_scope`: where WGSL can differ. The results for a NaN or an
  infinite `x` are excluded (the Finite Math Assumption makes them indeterminate), the sign of a
  zero may be ignored, and a subnormal may be flushed to zero.
- **tested** `rust_output_parses`, `wesl_output_validates`: rustc 1.97.1 and naga-cli 30.0.2.
- **tested** `reference_matches_python`: the Lean vectors equal an implementation in Python with
  exact rational arithmetic on 20027 inputs.
- **tested** `cpu_matches_reference`, `cpu_exhaustive`: the compiled Rust has the bits of the
  vectors, and of a specification computed in f64 on all 2^32 bit patterns (x86_64 Linux).
- **tested** `negative_controls`: three mutants of the emitted Rust (the operands of `min`
  exchanged, those of `max` exchanged, `f32::max` and `f32::min` in place of the comparisons)
  fail on 41, 42 and 42 of the vector inputs: the NaN inputs for all three, and `-0` for the
  last two. An exchange changes the result only where the operands are unordered or equal, so
  only vectors with a NaN or `-0` catch it.
- **unknown** `gpu_values`: the WGSL function is not run on a GPU.

## Running

```sh
bash experiments/posterize-f32/check.sh
```

It needs Lean (through elan), Python 3, rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli
30.0.2. The exhaustive check runs the compiled function on all 2^32 bit patterns.
