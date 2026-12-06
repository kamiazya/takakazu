# f32-transcendentals

Transcendental functions on `f32`, each written as an `f32` program of the shared IR from the IR's own operations and lowered to Rust and WGSL by the shared checked lowerings, as [docs/transcendentals.md](../../docs/transcendentals.md) decides for functions that are not lowered to a platform function. This package depends on Lean core and the shared evidentc library only. A proof that needs mathlib, such as an error bound against `Real.log`, is not here: it is in an experiment that requires this package ([`experiments/exp-f32`](../exp-f32/) for `log`).

Each function has its own modules: the program (`F32Transcendentals/<Function>.lean`) and its Rust and WGSL ASTs (`F32Transcendentals/<Function>Kernel.lean`), its commands of the generator, its checks in `check.sh` and its tested-claims rules. The only function so far is the natural logarithm.

## The natural logarithm

`F32Transcendentals.Log.program` computes `ln x` with the IR's `+`, `-`, `*`, `/`, decimal literals and `selectLt` only, as [docs/transcendentals.md](../../docs/transcendentals.md) decides for `log`. It was pre-registered in [PREREGISTRATION.md](PREREGISTRATION.md) before the Lean program, the proof and the checks were written, but after a Rust prototype had been measured; the pre-registration and the implementation were committed together, so the order is stated, not shown by git.

The work was done in `experiments/exp-f32` and then split: the program, its lowerings, the generator and the tests, which need no mathlib, moved here with the pre-registration; the error bound, which needs mathlib, stayed in `experiments/exp-f32` (`ExpF32/LogBound.lean`), which requires this package. The program, the emitted code (but for the theorem names in its comments), the vectors and the static cost are those before the move.

- **Exponent.** The IR has no bit cast from `f32` to `u32`, so the exponent is found by comparisons: an input below `1` is scaled by `2^64·2^63`; seven levels `y < 2^j ? (y, e) : (y / 2^j, e + j)`, `j = 64, …, 1`, bring `y` into `[1, 2)`; a comparison with `1.41421356` (the binary32 value just below `√2`) gives `m` in `[√2/2, √2)` and `k = e - 128`. Each scaling and each sum of the exponent is exact.
- **Series.** `f = m - 1` (exact), `s = f / (f + 2)`, `z = s·s`, `p = z·(1/3 + z·(1/5 + z·(1/7 + z/9)))`, `l = 2s + 2s·p`: the series of `2·atanh(s)` up to `s^9`.
- **Reconstruction.** `k·ln2Hi + (l + k·ln2Lo)`, with the split of `ln 2` of `exp`; `k·ln2Hi` is exact.

## Files

- `F32Transcendentals/Log.lean`: the program and its value (Lean core and evidentc only), with `#guard` tests of the values outside the domain.
- `F32Transcendentals/LogKernel.lean`: the Rust and WGSL ASTs from the checked lowerings, each proven to return the program's value over every binary32 interface (Lean core and evidentc only).
- `F32Transcendentals.lean`: imports the modules above, so that `lake build` checks them.
- `Main.lean`: the generator (`log-rust`, `log-wesl`, `log-vectors`, `log-manifest`, `log-cost`).
- `Axioms.lean`: prints the axioms of the theorems of this package that the claims name. The error bound is printed by `experiments/exp-f32/Axioms.lean`.
- `check_log_vectors.py`: an implementation in Python with exact rational arithmetic (it reuses the rounding and the operations of `../exp-f32/check_vectors.py`), and `ln x` at 60 digits.
- `log_cpu.rs`: the compiled Rust against the Lean vectors and against the bound on every positive normal value.
- `log-cost.json`: the static cost: 16 `f32.add`, 2 `f32.sub`, 11 `f32.mul`, 8 `f32.div`, 18 `f32.lt` and 18 `select`.
- `tested-claims-log.txt`: the rules for the tested claims of `generate log-manifest`.
- `PREREGISTRATION.md`: the pre-registration of `log`, moved from `experiments/exp-f32` unchanged but for a note at its top.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| The IR program is checked and its value is `F32Transcendentals.Log.value Binary32.rne x`, on every bit pattern | proven | `F32Transcendentals.Log.program_checked`, `F32Transcendentals.Log.program_eval` |
| For every positive normal `x` (`2^-126 ≤ x < 2^128`), the program returns a finite `z` with `\|z − ln x\| ≤ 5.5·u·\|ln x\|` | proven, in `experiments/exp-f32` (mathlib) | `ExpF32.LogBound.log_f32_error`, from `reduce`, `lm_err`, `recon_real` |
| The Rust and WGSL ASTs return the program's value over every binary32 interface | proven | `F32Transcendentals.logRust_evalF32`, `F32Transcendentals.logWgsl_evalF32` |
| The Lean vectors (8028) equal the Python implementation, and those in the domain (6017) are within the bound of `ln x` to 60 digits | tested | `check_log_vectors.py` |
| The compiled Rust has the bits of the Lean vectors (NaN compared as NaN), and is within the bound on all 2130706432 positive normal values | tested | `log_cpu.rs` (reference `f64::ln`) |
| WGSL computes the program's value | unknown | WGSL's division is within 2.5 ULP only, so the scalings by `2^j` need not be exact; no GPU tolerance is derived |

`check.sh` checks that every theorem a proven claim of the manifest names is printed by `Axioms.lean`, or, for the error bound (the names `ExpF32.*`), is listed in `../exp-f32/Axioms.lean`; that the bound is proven and its axioms accepted is checked by `experiments/exp-f32/check.sh`, not by this one.

**Outside the domain** the program has a value, which is not `ln x`: at `+0`, `-0` and the smallest subnormal `2^-149` the finite `-91.6` (not `-∞`, and not `ln 2^-149 = -103.3`), at `-1` the finite `-84.46` (in the vectors, the 1013 negative inputs at or below `-2` give a NaN and the other 967 negative inputs a finite value that is not `ln x`), at `+∞` and at a NaN a NaN (the `#guard` tests of `F32Transcendentals/Log.lean`). A subnormal input is scaled by `2^127` but not normalised, so its result is not `ln x` either. A caller that needs `-∞`, a NaN for a negative input, or subnormal inputs handles them before the call.

**Against the pre-registration.**

- H1 (bound, proven): met with `c = 5.5`. The terms of the proof sum to about `5.26·u` (the series part `3.25·u`, as `lm_err` states, the two sums of the reconstruction about `2·u`); `5.26` is an estimate from the proof, not a theorem.
- H2 (measured error at most `3·u`): not refuted. This is a reproduction of the prototype's measurement (`2.95·u`, stated in the pre-registration), not a prediction made without it. On every positive normal value the largest relative error against `f64::ln` was `2.9476·u` (at `x = 0x3F8102A3`), 0 values outside the bound (x86_64 Linux, Rust 1.97.1, this run).
- H3 (lowering): met. rustc and naga accept the emitted code; the 8028 Lean vectors equal the Python implementation and the compiled Rust (1032 results NaN on both sides, 1031 of them with other bits than the model's NaN).
- H4 (outside the domain): the program has a value on every bit pattern (`F32Transcendentals.Log.program_evalWith` gives `some`); the values are recorded above.
- Negative controls: each of the three mutants of the emitted Rust leaves the bound (the coefficient `1/5` as `1/4`: 183144509 values outside; the increment of `e` at `j = 1` as `2`: 1065353216; `ln2Lo` as `0`: 2122317824), and the Python check rejects a vector moved by one unit in the last place.
- Acceptance condition 4 (the outputs of `exp` unchanged): the six outputs of `exp` in `experiments/exp-f32` were compared byte for byte with those generated before the change, by hand, when `log` was added and again when it moved here (against the outputs of the commit before the move); neither `check.sh` repeats that comparison (the `cost.json` and the tested claims of `exp` still pass).
- Deviation: the pre-registration estimated about 60 operations; the emitted code has 37 arithmetic operations, 18 comparisons and 18 selections.

## Reproduce

Requires Lean 4.19.0, Rust (`RUSTUP_TOOLCHAIN=1.97.1`, as in CI), naga-cli 30.0.2 and Python 3; no mathlib. `bash check.sh` runs every step and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (f32-transcendentals)` job).

```sh
(cd ../.. && lake build)          # evidentc alone
lake build                        # the program, its lowerings, their proofs and #guard tests
lake env lean Axioms.lean
mkdir -p out
lake exe generate log-rust > out/log_f32.rs && lake exe generate log-wesl > out/log_f32.wesl
lake exe generate log-vectors > out/log_vectors.txt && lake exe generate log-manifest > out/log_manifest.json
lake exe generate log-cost > out/log_cost.json
python3 ../../scripts/cost-check.py log-cost.json out/log_cost.json out/log_manifest.json
bash ../../scripts/check-generated.sh rust out out/log_f32.rs
bash ../../scripts/check-generated.sh wgsl out/log_f32.wesl
python3 check_log_vectors.py out/log_vectors.txt
rustc --edition=2021 -Dwarnings -O log_cpu.rs --extern log_f32=out/liblog_f32.rlib -o out/log_cpu
./out/log_cpu out/log_vectors.txt   # every positive normal f32 value
```

`log-cost.json` is committed, and `check.sh` fails when the generator produces something else. After a change of the emitted code, regenerate it with `lake exe generate log-cost > log-cost.json`.
