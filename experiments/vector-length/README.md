# vector-length

The Euclidean length `√(x² + y²)` of a 2-D vector of `f32` values, written as an `f32` program of the shared IR with its square root (`Evidentc.Ir.FExpr.sqrt`), and lowered to Rust and WGSL by the shared checked lowerings. The experiment exercises the IR's square root end to end: its meaning in the binary32 model, its proven error bound, the lowerings to `f32::sqrt` and to WGSL's `sqrt`, and the difference between what the two targets promise (see [docs/transcendentals.md](../../docs/transcendentals.md)).

```rust
pub fn vector_length(x: f32, y: f32) -> f32 {
    (((x) * (x)) + ((y) * (y))).sqrt()
}
```

```wgsl
fn vector_length(x: f32, y: f32) -> f32 {
    return sqrt(((x) * (x)) + ((y) * (y)));
}
```

## Files

- `VectorLength/Kernel.lean` (Lean core and evidentc only): the program (`program`), its check (`program_checked`), its value over every binary32 interface (`program_evalWith`) and in the IR's semantics (`program_eval`), and the Rust and WGSL ASTs from the checked lowerings, each proven to return `sqrt(x * x + y * y)` over every binary32 interface (`lengthRust_evalF32`, `lengthWgsl_evalF32`), with no const-expression in the WGSL (`lengthWgsl_noConstArith`).
- `VectorLength/Bound.lean` (mathlib, through [`experiments/binary32-real`](../binary32-real/)): the error bound `length_f32_error`. For finite inputs with `2^-62 ≤ |x|, |y| ≤ 2^62`, the program returns a finite `z` with `|z − √(x² + y²)| ≤ (2u + u²)·√(x² + y²)`, `u = 2^-24`. It composes `Binary32Real.mul_rel`, `Binary32Real.add_rel` and `Binary32Real.sqrt_rel`. The sum cannot cancel, since both addends are positive, and the square root halves the relative error of its operand.
- `Main.lean`: the generator (`rust`, `wesl`, `vectors`, `sqrt-vectors`, `manifest`, `cost`, `check SPEC`). It imports `VectorLength.Kernel` only, so it does not link mathlib.
- `Axioms.lean`: prints the axioms of the theorems, the error bound included.
- `check_vectors.py`: an independent implementation in Python, with exact rational arithmetic and `math.isqrt`, of the program and of `Binary32.sqrt`, against the Lean vectors.
- `vectors_cpu.rs`: the compiled Rust against the Lean vectors, Rust's `f32::sqrt` against the Lean square roots (both under bit equality up to NaN, `scripts/f32_results.rs`: the same bits on results that are not NaN, and a NaN for a NaN; 13 of the 50 NaN results of the vectors and all 16446 of the square roots have other bits than the model's NaN, so plain bit equality does not hold), and the compiled Rust against the proven bound on 2^26 pseudo-random pairs of the domain (with `√(x² + y²)` in `f64` as the reference).
- `cost.json`: the static cost of the emitted function (`lake exe generate cost`): one `f32.sqrt`, one `f32.add` and two `f32.mul` in each language.
- `tested-claims.txt`: the rules that tie the tested claims of the manifest to what `check.sh` and `experiments/gpu-conformance/run-length.sh` observed (`scripts/tested-claims.py`).

## Claims

| Claim | Status | Evidence |
|---|---|---|
| The IR program's value is `Binary32.sqrt (Binary32.add (Binary32.mul x x) (Binary32.mul y y))` | proven | `program_eval`, `program_checked` |
| For finite `x > 0`, `Binary32.sqrt x = √x·(1+δ)`, `\|δ\| ≤ u` | proven | `Binary32Real.sqrt_rel` |
| `Binary32.sqrt` agrees with Rust's `f32::sqrt` (bit equality up to NaN) | tested | `vectors_cpu.rs` on the bit patterns of `generate sqrt-vectors` (also against the build machine's `sqrtf` in the `#guard` tests of `Evidentc/Target/Binary32.lean`) |
| On `2^-62 ≤ \|x\|, \|y\| ≤ 2^62`, the IR program is within `(2u + u²)` relative of `√(x² + y²)` | proven | `length_f32_error` |
| The Rust and WGSL ASTs return `sqrt(x * x + y * y)` over every binary32 interface | proven | `lengthRust_evalF32`, `lengthWgsl_evalF32`, `Evidentc.Ir.F32Program.toRust?_eval`, `Evidentc.Ir.F32Program.toWgsl?_eval` |
| Rust's `+`, `*` and `f32::sqrt` are binary32 with round-to-nearest-even | assumed | Rust reference; the standard library's documentation of `f32::sqrt` (section Precision) |
| WGSL's `+`, `*` and `sqrt` are binary32 with round-to-nearest-even | unknown | WGSL does not promise it |
| Where the WGSL AST's semantics can differ from WGSL | assumed | WGSL § 15.7.2–§ 15.7.5, § 17.5.58 |
| Every result the WGSL accuracy table allows is within `13.000005·u` of the CPU result | unknown | the derivation below, by hand, not formalised |
| The compiled Rust is within the proven bound on pseudo-random pairs of the domain | tested | `vectors_cpu.rs` |
| On lavapipe, the WGSL result is within `14·u` of the Rust result | tested | `experiments/gpu-conformance/run-length.sh`, recorded in `experiments/gpu-conformance/records/length.json` |

The manifest (`lake exe generate manifest`) lists every claim, with its scope and the counts that the checks observed.

## Tolerance on the GPU

The tolerance of the GPU test, `14·u` relative to the CPU result, comes from the WGSL accuracy table (§ 15.7.4.1) by the argument below. It is not a Lean theorem, so the claim `gpu_tolerance_from_wgsl` is `unknown`.

On the domain, every value is normal, nothing overflows, and the spacing of `f32` values around a normal `t` is at most `2^-23·|t| = 2u·|t|`.

- **Products and sum:** each is rounded up or down, so each is within `2u` relative of its exact value. Both addends are positive, so the sum `s` lies in `S·[(1 − 2u)², (1 + 2u)²]` with `S = x² + y²`. A fused multiply-add (§ 15.7.5) rounds less, and stays within the same interval.
- **Square root:** `sqrt(s)` is only as accurate as `1.0 / inverseSqrt(s)`. `inverseSqrt` is within 2 ULP, so within `4u` relative. The division is within 2.5 ULP (its divisor lies in `[2^-63, 2^63]`, inside `[2^-126, 2^126]`), so within `5u` relative.
- **GPU against the exact length:** the GPU result lies in `√S·[(1 − 2u)(1 − 5u)/(1 + 4u), (1 + 2u)(1 + 5u)/(1 − 4u)]`.
- **CPU against the exact length:** by `length_f32_error`, the CPU result lies in `√S·[1 − (2u + u²), 1 + (2u + u²)]`.
- **GPU against CPU:** their ratio differs from 1 by at most `(1 + 2u)(1 + 5u)/((1 − 4u)(1 − 2u − u²)) − 1`, about `13.0000048·u`, below `13.000005·u`. The test uses `14·u`.

At `±0`, and at subnormal inputs, WGSL pins down no result, since `inverseSqrt(0)` is infinite and subnormals may be flushed. The pairs of `generate vectors` outside the domain are therefore run and counted, but not held to the tolerance.

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`, through `experiments/binary32-real`), Rust (`RUSTUP_TOOLCHAIN=1.97.1`, as in CI), naga-cli 30.0.2 and Python 3. `bash check.sh` runs every step and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (vector-length)` job).

```sh
(cd ../.. && lake build)          # evidentc alone; its #guard tests compare Binary32.sqrt with sqrtf
lake exe cache get
lake build                        # the proofs, the error bound included
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/vector_length.rs
lake exe generate wesl > out/vector_length.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate sqrt-vectors > out/sqrt_vectors.txt
lake exe generate manifest > out/manifest.json
lake exe generate cost > out/cost.json
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json
bash ../../scripts/check-generated.sh rust out out/vector_length.rs
bash ../../scripts/check-generated.sh wgsl out/vector_length.wesl
python3 check_vectors.py out/vectors.txt out/sqrt_vectors.txt
lake exe generate check bounded_numeric_error=proven                          # met
lake exe generate check bounded_numeric_error=proven,gpu_tolerance_from_wgsl=proven   # exits 1: not proven
rustc --edition=2021 -Dwarnings -O vectors_cpu.rs --extern vector_length=out/libvector_length.rlib -o out/vectors_cpu
./out/vectors_cpu out/vectors.txt out/sqrt_vectors.txt
bash ../gpu-conformance/run-length.sh   # optional, not in check.sh: needs lavapipe
```

`cost.json` is committed, and `check.sh` fails when the generator produces something else. After a change of the emitted code, regenerate it with `lake exe generate cost > cost.json`.
