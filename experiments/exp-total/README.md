# exp-total

`e^x` on every `f32` input, in the shared IR, with today's `FExpr` operations. Issue #455:
`Evidentc.Ir.Exp.program` has a value only on part of the `f32` line, and one `none` operand
makes a whole `selectLt` around it `none`, so a caller cannot splice it where the argument is
unbounded. The question, the design, the hypotheses H1 to H12, the controls and the stopping rule
were fixed before the work in [PREREGISTRATION.md](PREREGISTRATION.md). This README reports the
outcome against it, departures included.

`u = 2^-24`. `T = 2^128 − 2^103`. `P = 87.00000762939453125` (`0x42AE0001`),
`H = 88.72283935546875` (`0x42B17218`), `L = −103.972076416015625` (`0xC2CFF1B4`).

## Outcome

`ExpTotal.program` has a value on every bit pattern (Lean core and evidentc only). It returns
`Exp.program`'s value on `|x| ≤ 87`, the square of that program at `x / 2` on `[L, −87)` and
`(87, H)`, `+0` below `L` and `+∞` from `H` up (the correctly rounded values there), and a NaN
input unchanged. Over ℝ with mathlib, the errors are within `6u·e^x` on `|x| ≤ 87`,
`13.0001u·e^x` on `(87, H)`, and `13.0001u·e^x + 2^-150` on `[L, −87)`. The guard of (B') is
proven to accept exactly the finite `x` with `|x| ≤ 87`. One sentence of H4 is refuted.

| Hypothesis | Result | Theorems |
|---|---|---|
| H1 the program | proven (kernel, core) | `ExpTotal.program_checked`, `expDecls_eq`, `program_evalWith`, `program_eval` |
| H2 totality | proven (core) | `ExpTotal.total`, from `toU32_between`, `ofBits_shift_all` (kernel), `sVal_clamp` |
| H3 special values | proven (core); real reading proven (mathlib) | `ExpTotal.value_of_isNaN`, `value_of_not_lt_H`, `value_of_lt_nx`; `ExpTotal.Bound.nx_exact`, `overflow_boundary`, `flush` |
| H4 agreement, first sentence | proven, in the bound layer (departure 1) | `ExpTotal.Bound.agree`; core lemma `ExpTotal.expC_eq_value` |
| H4 "more generally" | **refuted** (departure 2) | `ExpTotal.expC_ne_value` (kernel) |
| H5 (B) | proven (mathlib) | `ExpTotal.Bound.exp_value_some` |
| H6 (a), (c) | proven (mathlib) | `ExpTotal.Bound.accepts_iff`, `guardVal_some` |
| H6 (b) | proven, in the bound layer (departure 3) | `ExpTotal.Bound.accepts_iff_bits` |
| H7 | proven (mathlib) | `ExpTotal.Bound.error_normal` |
| H8 | proven at `13.0001` (mathlib) | `ExpTotal.Bound.error_upper`, `overflow_boundary` |
| H9 | proven at `13.0001` and `2^-150` (mathlib), the subnormal part included | `ExpTotal.Bound.error_lower`, `flush` |
| H10 | proven (lowerings); tested (rustc, naga) | `ExpTotal.rust_evalF32`, `wgsl_evalF32`, `wgsl_noConstArith` |
| H11 | tested, see below | `exp_total_cpu.rs` |
| H12 | tested | `exp_total_cpu.rs` on `generate vectors` |
| O1 (GPU) | not done | — |
| O2 (cost) | `cost.json` | `scripts/cost-check.py` |

`Axioms.lean` prints 50 theorems; each depends on `propext`, `Classical.choice` and `Quot.sound`
at most. No `sorry`, `native_decide` or new axiom.

### H11: the run over all 2^32 bit patterns

One run by `check.sh`, Rust 1.97.1 (`-O`), x86_64 Linux, 4 threads. The reference is Rust's
`f64::exp` with a margin of `2^-40·e^x`.

The input counts and the column Outside are bound by `tested-claims.txt`; the largest relative errors are
observations of the run (recorded in `out/`, not checked by a rule), and so are the mutant counts below, except the h-low count, which a rule binds.

| Range | Inputs | Required | Outside | Largest relative error |
|---|---|---|---|---|
| NaN | 16777214 | its own bits | 0 | — |
| `0x42B17218` to `0x7F800000` | 1020169705 | `+∞` | 0 | — |
| `0xC2CFF1B5` to `0xFF800000` | 1018170956 | `+0` | 0 | — |
| `\|x\| ≤ 87` | 2237399042 | finite, `6u·e^x` | 0 | `1.7242u` at `0x426D0F97` |
| `(87, H)` | 225815 | finite, `13.0001u·e^x` | 0 | `3.7587u` at `0x42B01EA9` |
| `[L, −87)` | 2224564 | finite, `≥ 0`, `13.0001u·e^x + 2^-150` | 0 | `16777193.5864u` at `0xC2CFF1B4` (a subnormal result) |
| all | 4294967296 | | 0 | |

All six counts equal the predictions of section 3. The predictions of the largest errors (below
`3u` on `|x| ≤ 87`, below `5u` on `(87, H)`) hold. On `[L, −87)` the relative error is large
near `L`. The results there are subnormal, and the bound of H9 is dominated by its absolute term
`2^-150`; no input is outside it.

H12: the 237 vectors (37 special values and 200 grid points) have the Lean bits, NaN inputs
included (4 NaN on both sides, all with the same bits).

## Design

As fixed in section 2 of the pre-registration (`ExpTotal/Program.lean`). The program is
`nx = 0 − x`, `h = x·0.5`, the argument `a` (`x` on `|x| ≤ 87`, else `h`), and the declarations of
`Exp.program` renamed (`e_t`, `e_k`, `e_r`, `e_p`). The clamp is `tc`, with
`e = e_p · bitcast(u32(tc) << 23)`. Then `sq = e·e`, `inf = 1 / (q − q)`, and the selection by
`selectLt`. The guard is `ExpTotal.guard`, and `ExpTotal.guarded` is the guard followed by the
splice.

The emitted Rust is `generate rust`, and its clamp line is checked by `check.sh`. Static cost
(`Evidentc.Cost`, `cost.json`): 31 arithmetic operations and conversions, 10 selections and 10
comparisons. Without the comparisons that is 41, the predicted count.

Layers:

- **Core** (Lean core and evidentc): `ExpTotal/Program.lean`, `Total.lean`, `Lower.lean`,
  `Mutants.lean` and `Main.lean`. `check.sh` checks their imports, and builds them under
  a bound of 3 GiB of resident memory (`scripts/lean-mem.py`).
- **Bound** (mathlib, through `experiments/binary32-real` and `experiments/exp-f32`):
  `ExpTotal/Bound.lean`.

The tools of the bound layer:

- `<` is the order of the real values (`lt_iff`).
- `0 − x` is exact (`nx_exact`).
- `units` is strictly increasing in the magnitude bits (`units_lt_iff`), which gives the
  neighbours of a constant.
- `x·0.5` is exact for `|x| > 87` (`half_exact`).
- One more rounding of a square within `6u` stays within `13.0001u` (`square_err`).
- Four inequalities on `e^x` at the constants come from `ln 2` to ten digits: `exp_below_H`,
  `exp_from_H`, `exp_below_L` and `exp_at_L`.

## Negative controls

| # | Mutant | Kernel | Exhaustive Rust |
|---|---|---|---|
| 1 | no clamp | `noClamp_none`: `none` at `0x7FC00000` and `0x7F800000` | not applicable (Rust's `as u32` saturates) |
| 2 | `H` one ulp lower | `hLow_inf`: `+∞` at `0x42B17217`; `Bound.hLow_refuted`: `e^x < T` there, in H8's domain | 1 input outside, `0x42B17217` (`+∞` in `(87, H)`) |
| 3 | no `+∞` branch | `noInf_nan`: NaN at `+∞` (predicted NaN) | 20 inputs outside, all in the `+∞` range (the others overflow in `sq` to `+∞` anyway) |
| 4 | no flush | `noFlush_nan`: NaN at `−∞` (predicted NaN) | 776110589 inputs outside in the `+0` range |
| 5 | NaN returns `+0` | `nanZero_zero` | all 16777214 NaN inputs outside |
| 6 | no halving | `noHalving_bits`: `0x7ECCDCC4` at `0x42B10000`, against the program's `0x7F4CDCC3` | 45427 inputs outside in `(87, H)` and 2135026 in `[L, −87)` |
| 7 | `P` replaced by `87` | `p87_bits`: `0x7E36D80A` at `0x42AE0000`, against `Exp.value`'s `0x7E36D808`: detected, not equivalent | — |
| 8 | the checkers | — | a vector one ulp off is rejected (`mismatch: x=0x42ae0000`); the `h-low` copy (control 2) is rejected by the H11 checker; `tested-claims.py teeth` on `cpu_exhaustive` |

Each count of the mutants is in `out/mutant_<name>.log`.

## Claims

The manifest is `lake exe generate manifest`. Its claims are listed below.

- **Proven:** `ir_value`, `total`, `special_values`, `agrees_with_exp_program`,
  `exp_program_has_value`, `guard`, `bounded_numeric_error`, `rust_ast_denotes_program` and
  `wgsl_ast_denotes_program`.
- **Assumed:** `rust_f32_is_ieee_binary32`.
- **Unknown:** `wgsl_f32_is_ieee_binary32` and `gpu_values`.
- **Tested:** `rust_output_parses`, `wesl_output_validates`, `cpu_matches_reference`,
  `cpu_exhaustive` and `negative_controls`. Their texts are checked by
  `scripts/tested-claims.py verify` against what `check.sh` observes (`tested-claims.txt`).

## Not proven, assumed, unknown

- That the compiled Rust computes the IR's value is assumed (`rust_f32_is_ieee_binary32`). H11
  and H12 test it on this machine and compiler only, and do not guarantee it elsewhere.
- WGSL: nothing about values on a GPU is claimed (O1 was not done). The `+0`, `+∞` and NaN
  results are claims about the IR and Rust only.
- The finite results are not correctly rounded. Only the `+0` and `+∞` branches are.
- `Exp.value` itself beyond `87` is recorded, not claimed (`ExpTotal.exp_value_beyond`):
  - it has a value at `88`;
  - it has none at `−88`, nor at `H`'s predecessor.

## Departures from the pre-registration

1. **H4 is proven in the bound layer, not the core.** The core proves `expC_eq_value`: where
   `u32(t)` is in `[1, 253]`, the clamped splice is `Exp.value`. That `u32(t)` is in that range
   for every `|x| ≤ 87` needs a bound on `t`. Lean core has no monotonicity of rounding to give
   one, so it comes from `Binary32Real.reduce` (mathlib). `ExpTotal.Bound.agree` states the
   equality `program.eval [x] = Exp.value rne x` for every accepted `x`, which implies H4's form.
2. **The sentence "more generally, the clamped splice has the value of `Exp.value` wherever
   `Exp.value` has one" is false.** At `119.5` (`0x42EF0000`), `u32(t) = 299`. The shifted word
   `299 << 23` wraps to a normal negative pattern, so `Exp.value` has a value (`0x95A92357`,
   about `−6.8·10^-26`), and the clamp gives another (`expC_ne_value`, kernel). The program
   never uses the splice there with that argument: it halves first.
3. **H6(b) is proven in the bound layer.** It reuses the order lemma `lt_iff` and the magnitude
   lemmas of (a). No separate core proof was attempted.
4. **The mutants are not `checked`.** Each leaves a declaration unread, so their Rust is built
   with `-A unused`, outside `scripts/check-generated.sh`.
5. **Control 8's first part** ("a copy of the emitted function with one constant of the bound
   changed by one ulp") is the `h-low` copy of control 2, not a separate mutant. A one-ulp change
   of `L` in either direction moves only results that remain within H9's bound, or `+0` results
   that stay `+0`.
6. **Additions.** `ExpTotal.guarded` is the guard and the splice as one program, with
   `guarded_checked` and `guarded_eval`. `exp_value_beyond` is a kernel record of `Exp.value`
   beyond 87, from section 9.
7. **The H11 and mutant crates are built with `-O`** by `check.sh`. The shared checker builds
   without optimisation, so it only checks that rustc accepts the code.
8. **One exhaustive run of the `h-low` mutant was made by hand while `check.sh` was written.** It
   checked the timing (about 40 s) and the control. Except at its one changed input, its counts
   and largest errors are those of the program, so the H11 numbers were seen before the H11 run
   of `check.sh`. No constant, branch or bound was changed afterwards.
9. **One governance unit, not two.** The placement policy lets a change add exactly one unit.
   `exp-total/program` (core, `evidentc-core`) is appended. `exp-total/bound` (`model-kernel`)
   is not, and is proposed for a separate change. Moving H5 into
   `experiments/binary32-real/Binary32Real/Exp.lean` is likewise a separate change, not made.
10. **Line budgets.** All three layers are over their expected sizes and under their stop lines:

    | Layer | Lines | Expected | Stop |
    |---|---|---|---|
    | Core (`Program`, `Total`, `Lower`, `Mutants`, `Main`) | 883 | 700 | 1200 |
    | Bound (`Bound.lean`) | 703 | 450 | 800 |
    | Checkers (`exp_total_cpu.rs`, `check.sh`) | 414 | 400 | 700 |

11. **`ci.json`** lists `f32-transcendentals` as well, which `exp-f32` requires.

The renaming of `Exp.program`'s declarations (`ExpTotal.rename`) is the second instance of a
renaming of `FExpr` variables, after `AssumedOps.Channel.rename`. It is a candidate small
addition to the core, not proposed here.

## Running

```sh
bash experiments/exp-total/check.sh   # proofs, generation, the exhaustive run, controls, claims
```

`check.sh` expects mathlib's build in `.lake/packages`; CI provides it through `ci.json`.
