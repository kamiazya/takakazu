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

## Incubating here, not in the shared IR

The `f32` IR of the evidentc library (`Evidentc.Ir.FExpr`) has no comparison. This experiment
does not change the library: it defines, in its own modules, a sibling IR that extends it, and
the comparison, the choice and their lowerings live only here. Under
[`docs/placement-policy.md`](../../docs/placement-policy.md) the shared core (`evidentc-core`)
admits by incubation only, so they would move into `Evidentc/` only through a separate pull
request with an assessment and a maintainer's approval, never by this experiment.

| Module | What it holds |
| --- | --- |
| `PosterizeF32/Compare.lean` | `F32Cmp.lt`, IEEE 754 compareQuietLess on bit patterns, its theorems, and `CmpOps`: `Evidentc.Binary32Ops` with a comparison (`CmpOps.rne`). |
| `PosterizeF32/Select.lean` | The sibling IR: `SExpr` (a leaf `Evidentc.Ir.FExpr`, or `selectLt a b t f`), `SProgram` (parameters, declarations, result; no `u32` statements), its semantics, `min`, `max` and `clamp` defined on `selectLt`, and the checker `SProgram.checked`. |
| `PosterizeF32/SelectRust.lean`, `SelectWgsl.lean` | The lowerings: leaves by the library's `FExpr.toRust` and `FExpr.toWgsl`, `selectLt` to the library's Rust `if` and WGSL `select`, printed by the library's printers; the library's target semantics extended by the comparison (`RustSel`, `WgslSel`); the lowering theorems. |
| `PosterizeF32/Mutant.lean` | Mutated lowerings, the negative controls of check.sh. |
| `PosterizeF32/Kernel.lean` | The posterize program and its theorems. |

`max` and `min` are not primitives. They are the choice `selectLt a b t f` (`t` if `a < b`,
otherwise `f`) on the one comparison `a < b`, which in `CmpOps.rne` is IEEE 754 compareQuietLess
(`F32Cmp.lt`): false when an operand is a NaN, false on two zeros, and `-∞` below and `+∞` above
every finite value. `SExpr.max a b` is `b` if `a < b` and `a` otherwise, and `SExpr.min a b` is
`b` if `b < a` and `a` otherwise, the definitions of WGSL's `max` and `min` (§ 17.5.41, § 17.5.42
of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). Both keep their
first operand when the operands are unordered or equal, so a NaN `x` gives a NaN and `-0` gives
`-0`. `SExpr.clamp x lo hi` is `min (max x lo) hi` unless `hi < lo` (`SExpr.clamp_eval_min_max`);
unlike Rust's `f32::clamp`, which panics when `lo > hi` or when a bound is a NaN, it never panics.

The checker refuses a comparison with no variable in either operand (`SExpr.checked`, run by the
checked lowerings `SProgram.toRust?` and `SProgram.toWgsl?`): in Rust two literals would be
compared as `f64`, and in WGSL as a const-expression in `AbstractFloat`. The extended target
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

## Claims

The generator writes them to `lake exe generate manifest`; check.sh checks the tested ones
against what it observes (`tested-claims.txt`).

- **proven** `ir_value`: the program is checked, and its value in `CmpOps.rne` is
  `PosterizeF32.value` on every bit pattern (`PosterizeF32.program_eval`), with the values on
  the special values decided by the kernel (`PosterizeF32.value_examples`).
- **proven** `comparison_semantics`: `<` on NaN, zeros and infinities and its transitivity
  (`F32Cmp.lt_of_isNaN_left`, `lt_of_isNaN_right`, `lt_zero_zero`, `lt_inf_of_isFinite`,
  `neg_inf_lt_of_isFinite`, `lt_trans`), the values of `min` and `max` (`SExpr.min_evalWith`,
  `SExpr.max_evalWith`) and `clamp` as `min (max x lo) hi` (`SExpr.clamp_eval_min_max`).
- **proven** `rust_ast_denotes_program`, `wgsl_ast_denotes_program`: the Rust and WGSL ASTs
  return the program's value over every interface with a comparison
  (`PosterizeF32.posterizeRust_evalF32`, `PosterizeF32.posterizeWgsl_evalF32`), in the library's
  target semantics extended by one rule each (`RustSel.evalF32`, `WgslSel.evalF32`).
- **assumed** `rust_f32_is_ieee_binary32`: Rust's `<` on `f32` is IEEE 754 compareQuietLess
  (from the documentation of `PartialOrd for f32`; not proven, and compared with the build
  machine's `Float32` `<` by `#guard` on 175,561 pairs only), and its `*` and `f32::trunc` are the
  model's.
- **assumed** `wgsl_f32_ast_semantics_scope`: where WGSL can differ. On finite operands the WGSL
  result equals the model's apart from the flushing of subnormals and the sign of zero: a
  subnormal may be flushed to zero, which can change a comparison (`-1e-45 < 0` is true, and
  false once flushed), and the sign of a zero may be ignored. The results for a NaN or an
  infinite `x` are excluded (the Finite Math Assumption makes them indeterminate).
- **tested** `rust_output_parses`, `wesl_output_validates`: rustc 1.97.1 and naga-cli 30.0.2.
- **tested** `reference_matches_python`: the Lean vectors equal an implementation in Python with
  exact rational arithmetic on 20027 inputs.
- **tested** `cpu_matches_reference`, `cpu_exhaustive`: the compiled Rust has the bits of the
  vectors, and of a specification computed in f64 on all 2^32 bit patterns (x86_64 Linux).
- **tested** `negative_controls`: three mutated lowerings (`PosterizeF32.Mutant`; the lowering
  is mutated, not the emitted text): the operands of `min` exchanged, those of `max` exchanged,
  and the targets' built-in `max` and `min` in place of the comparisons. In Rust each compiles
  and fails on 41, 42 and 42 of the vector inputs: the NaN inputs for all three, and `-0` for the
  last two. In WGSL each validates with naga; nothing here runs WGSL, so they are caught by the
  Lean semantics of the WGSL AST on the vectors (41 and 42 inputs for the exchanges; the built-in
  mutant has no value there) and, for the built-in one, also by the search for built-in calls.
  An exchange changes the result only where the operands are unordered or equal, so only vectors
  with a NaN or `-0` catch it.
- **unknown** `gpu_values`: the WGSL function is not run on a GPU.

The static cost of the emitted function (`Evidentc.Cost`) is not reported: the library's cost
model has no kind for an `f32` comparison and would count these as `u32.lt`.

## Running

```sh
bash experiments/posterize-f32/check.sh
```

It needs Lean (through elan), Python 3, rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`) and naga-cli
30.0.2. The exhaustive check runs the compiled function on all 2^32 bit patterns.
