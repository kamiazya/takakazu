# derive-rayleigh

Derive the sea-level Rayleigh scattering coefficient of air from a relation. Then trace the conditions under which the derived formula holds, all the way to the generated code.

The author writes only the relation `β · λ⁴ = k` and the domain `0 < λ` (λ in µm, β in 1/km, k = 0.00124062). No solving steps and no evaluation order are written.

```mermaid
flowchart LR
  R["Relation<br/>β·λ⁴ = k, 0 < λ"] -->|"solveMul"| S["β = k / λ⁴<br/>side condition λ⁴ ≠ 0"]
  S -->|"lower"| F["f32 expression<br/>k / ((nm/1000)²)²"]
  F -->|"toIr"| I["f32 program of the shared IR<br/>binary32, round to nearest even"]
  I -->|"shared checked lowerings"| A["Rust and WGSL ASTs<br/>(shared library)"]
  A -->|"print"| O["rayleigh.rs<br/>rayleigh.wesl"]
  S -.->|"proven over ℝ"| M["manifest.json<br/>per-claim status"]
  F -.->|"real reading proven;<br/>f32 error bound proven<br/>for 1 ≤ nm ≤ 10^6"| M
  A -.->|"denote the f32 expression<br/>for any binary32 rounding (proven);<br/>IEEE-754 rounding assumed for Rust,<br/>unknown for WGSL"| M
```

## Files

- `DeriveRayleigh/Model.lean`: the expression syntax, the solving rule and its soundness proof, the sky model, and a control case showing the equivalence fails without the side condition.
- `DeriveRayleigh/Lower.lean`: lowering to an f32 expression, and a proof that the lowered expression, read over ℝ without rounding, equals the derived formula.
- `DeriveRayleigh/Emit.lean`: the translation of the f32 expression to an `f32` program of the shared IR (`Evidentc.Ir.F32Program`, `Evidentc/Ir.lean`), whose semantics is IEEE 754 binary32 with round-to-nearest-even (`Evidentc.Binary32.rne`, `Evidentc/Target/Binary32.lean`), and its lowering by the shared checked lowerings (`Evidentc/Ir/RustLower.lean`, `Evidentc/Ir/WgslLower.lean`) to the shared Rust and WGSL ASTs, whose printers write the emitted code. Proofs that the IR program returns the f32 expression read in binary32 with round-to-nearest-even, that each AST denotes the f32 expression for every binary32 interface (`Evidentc.Binary32Ops`), and that with exact real arithmetic in place of binary32 both ASTs return the derived formula.
- `DeriveRayleigh/F32Example.lean`: an `f32` program of the shared IR, not part of the model, that uses every `f32` construct of the IR (`+`, `-`, `*`, `/`, a literal, `u32` to `f32` conversions, and `u32` statements). `check.sh` lowers it with the shared checked lowerings, prints it (`lake exe generate f32-example rust|wesl`) and checks the Rust with rustc and the WGSL with naga, as it does for the Rayleigh function, which uses only `*`, `/` and literals.
- `DeriveRayleigh/Binary32Real.lean`: the shared library's binary32 model (`Evidentc.Binary32`) read over ℝ, and the standard model of rounding for it: if the exact result `t` of `*`, `/`, `+` or a decimal literal has `2^-126 ≤ |t| < 2^127`, round-to-nearest-even gives a finite value `t·(1+δ)` with `|δ| ≤ u = 2^-24` (`Binary32Real.ofRat_rel`, `Binary32Real.mul_rel`, `Binary32Real.div_rel`, `Binary32Real.add_rel`, `Binary32Real.ofDecimal_rel`), and an integer literal below `2^24` is exact (`Binary32Real.ofDecimal_exact`). It is general, not specific to this model; it lives here because it needs mathlib, which the shared library does not depend on.
- `DeriveRayleigh/ErrorBound.lean`: error propagation for f32 expressions. Each operation occurrence may return any result in a set that the arithmetic allows (`FExpr.Allowed`); per-operation relative error bounds (`ErrorModel`, `AllowedOps.Within`) compose into an interval for the ratio of the computed value to the real value (`FExpr.bounds`, `FExpr.allowed_rel`), under a side condition that keeps every intermediate value in range (`FExpr.Safe`). Binary32 with round-to-nearest-even meets `u` per operation (`rneAllowed_within`); WGSL is over-approximated by `wgslAllowed` (`2u` for `*`, `5u` for `/`, which is 2.5 ULP, `2u + 2^-51` for literals), an assumption. For the sky model on `1 ≤ x ≤ 10^6` (nm), the f32 result is within `(1+u)^2/(1−u)^7 − 1` (below `9.0000026·u`) of `k / λ^4` (`sky_f32_error`), every WGSL-allowed result within `33.0001·u` (`sky_wgsl_error`), and within `43·u` of the binary32 result (`sky_cpu_gpu`).
- `Main.lean`: the generator (`rust`, `wesl`, `manifest`, `check claim=level,...`, `f32-example rust|wesl`, `f32-example check claim=level,...`), which prints the Rust and WGSL ASTs, and this experiment's claims. The claim model, the manifest's JSON rendering and the requirement checker behind `check` come from the shared `Evidentc` library at the repository root (`Evidentc/Claim.lean`, `Evidentc/Json.lean`), which `lakefile.toml` requires as a path dependency.
- `Axioms.lean`: prints the axioms each theorem depends on.
- `check.sh`: runs the steps under Reproduce and checks their results. It builds the emitted Rust and validates the emitted WESL through the shared checker `scripts/check-generated.sh` at the repository root.
- `edge_cpu.rs`: evaluates the generated Rust at 11 visible wavelengths (415–685 nm) and at edge inputs, and on every f32 input from 1 to 10^6 compares it with the formula in f64 against the proven bound.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| For 0 < λ over ℝ, the relation and the derived formula are equivalent | proven | `sky_equiv` |
| Without the side condition the equivalence is false | proven | `sky_equiv_needs_condition` |
| The lowered expression read over ℝ equals the derived formula | proven | `sky_lower_real` |
| The shared IR program returns the f32 expression read in binary32 with round-to-nearest-even, on every input | proven | `sky_ir_eval` |
| The Rust AST returns the f32 expression's value, for every binary32 interface | proven | `rustFnOf_evalF32`, `Evidentc.Ir.F32Program.toRust?_eval` |
| The WGSL AST returns the f32 expression's value, for every binary32 interface, and has no const-expression `*` or `/` | proven | `wgslFnOf_evalF32`, `Evidentc.Ir.F32Program.toWgsl?_eval`, `Evidentc.Ir.F32Program.toWgsl?_noConstArith` |
| Read with exact real arithmetic in place of binary32, both ASTs return the derived formula | proven | `sky_ast_exact` |
| Rust `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even | assumed | Rust reference |
| WGSL `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even | unknown | not assumed: the WGSL specification does not guarantee it (no fixed rounding mode, 2.5 ULP division, subnormals may be flushed) |
| The WGSL AST's f32 semantics is what WGSL computes, except where WGSL leaves freedom: rounding direction, 2.5 ULP division, flushed subnormals, the sign of zero, overflow, reassociation and fusion, literals through AbstractFloat | assumed | WGSL § 3.5.2, § 15.7.2–§ 15.7.6 |
| In Rust, decimal literals are rounded once to the nearest f32 | assumed | Rust reference |
| In WGSL, the literals evaluate to the nearest f32 to their decimal values | unknown | WGSL converts literals through AbstractFloat and does not fix the rounding |
| The standard model: for `Evidentc.Binary32` with round-to-nearest-even, an exact result `t` with `2^-126 ≤ \|t\| < 2^127` rounds to `t·(1+δ)`, `\|δ\| ≤ 2^-24` | proven | `Binary32Real.ofRat_rel`, `Binary32Real.mul_rel`, `Binary32Real.div_rel`, `Binary32Real.add_rel`, `Binary32Real.ofDecimal_rel`, `Binary32Real.ofDecimal_exact` |
| For finite f32 inputs `1 ≤ x ≤ 10^6`, the IR's f32 result is finite and within `(1+u)^2/(1−u)^7 − 1` (below `5.37·10^-7`) relative of `k / λ^4` | proven | `sky_f32_error`, `sky_rne_bound_lt` |
| The compiled Rust is within that bound on every f32 input from 1 to 10^6 | tested | `edge_cpu.rs`, all 166994945 inputs, largest error `7.95·u` on x86_64 Linux |
| WGSL's f32 results lie in `wgslAllowed` (`2u` for `*`, 2.5 ULP as `5u` for `/`, `2u + 2^-51` for literals) | assumed | WGSL § 3.5.2, § 15.7.2, § 15.7.4.1, § 15.7.6 |
| Every result allowed by `wgslAllowed` is finite and within `33.0001·u` of `k / λ^4` on the domain | proven | `sky_wgsl_error` |
| Every result allowed by `wgslAllowed` is within `43·u` (about `2.56·10^-6`) of the binary32 result | proven | `sky_cpu_gpu` |
| On lavapipe, the WGSL result is within `43·u` of the Rust result on every f32 input from 1 to 10^6 | tested | `experiments/gpu-conformance/run-rayleigh.sh`, run by hand (not in CI); all 166994945 results were bit-identical |
| Finite for every positive f32 input | refuted | tiny inputs underflow λ⁴ to 0 and give +inf |
| Finite at the 11 sampled visible wavelengths | tested | CPU runs |

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`), Rust, and naga-cli 30.0.2 (`cargo install naga-cli --locked --version 30.0.2`).

`bash check.sh` runs all the steps below and exits nonzero, naming the failed step, on the first failure. It asserts that `generate check` meets `bounded_numeric_error=proven`, that it exits with code 1 naming only `finite_on_positive_inputs` when that refuted claim is required, and that the same `bounded_numeric_error=proven` exits with code 1 for the f32 example program, which has no established bound (the control). Those exits are expected, because those requirements are unmet. CI runs `check.sh` on every pull request (the `check (derive-rayleigh)` job of `.github/workflows/experiments.yml`).

```sh
(cd ../.. && lake build)        # the shared evidentc library on its own (no mathlib)
lake exe cache get
lake build                      # checks the proofs (builds DeriveRayleigh; `lake exe` builds the generator)
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/rayleigh.rs
lake exe generate wesl > out/rayleigh.wesl
lake exe generate manifest > out/manifest.json
bash ../../scripts/check-generated.sh self-test out/check-generated-self-test   # rejects a u32 shift by 32 in Rust and WGSL
bash ../../scripts/check-generated.sh rust out out/rayleigh.rs   # rustc --edition=2021 --crate-type lib -Dwarnings, a full build
bash ../../scripts/check-generated.sh wgsl out/rayleigh.wesl     # naga --input-kind wgsl: the WESL is plain WGSL; naga does not know .wesl
lake exe generate f32-example rust > out/f32_example.rs     # +, -, *, /, literal, u32 to f32, u32 statements
lake exe generate f32-example wesl > out/f32_example.wesl
bash ../../scripts/check-generated.sh rust out out/f32_example.rs
bash ../../scripts/check-generated.sh wgsl out/f32_example.wesl
lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven   # met
lake exe generate check bounded_numeric_error=proven,finite_on_positive_inputs=tested  # exits 1: refuted claim
lake exe generate f32-example check bounded_numeric_error=proven   # exits 1: the control has no bound
rustc --edition=2021 -Dwarnings -O edge_cpu.rs -o out/edge_cpu && ./out/edge_cpu   # includes every input 1..10^6
bash ../gpu-conformance/run-rayleigh.sh   # optional, not in check.sh: needs lavapipe; the GPU tolerance test
```

Building the generator executable compiles mathlib's C code, which took more than ten minutes on one machine.
