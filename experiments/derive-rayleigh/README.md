# derive-rayleigh

Derive the sea-level Rayleigh scattering coefficient of air from a relation. Then trace the conditions under which the derived formula holds, all the way to the generated code.

The author writes only the relation `β · λ⁴ = k` and the domain `0 < λ` (λ in µm, β in 1/km, k = 0.00124062). No solving steps and no evaluation order are written.

```mermaid
flowchart LR
  R["Relation<br/>β·λ⁴ = k, 0 < λ"] -->|"solveMul"| S["β = k / λ⁴<br/>side condition λ⁴ ≠ 0"]
  S -->|"lower"| F["f32 expression<br/>k / ((nm/1000)²)²"]
  F -->|"irProgramOf"| I["f32 program of the shared IR<br/>λ = nm/1000 declared once<br/>binary32, round to nearest even"]
  I -->|"shared checked lowerings"| A["Rust and WGSL ASTs<br/>(shared library)"]
  A -->|"print"| O["rayleigh.rs<br/>rayleigh.wesl"]
  S -.->|"proven over ℝ"| M["manifest.json<br/>per-claim status"]
  F -.->|"real reading proven;<br/>f32 error bound proven<br/>for 1 ≤ nm ≤ 10^6"| M
  A -.->|"denote the f32 expression<br/>for any binary32 rounding (proven);<br/>IEEE-754 rounding assumed for Rust,<br/>unknown for WGSL"| M
```

## Files

- `DeriveRayleigh/Model.lean`: the expression syntax, the solving rule and its soundness proof, the sky model, and a control case showing the equivalence fails without the side condition.
- `DeriveRayleigh/Lower.lean`: lowering to an f32 expression, and a proof that the lowered expression, read over ℝ without rounding, equals the derived formula. It also names the subexpression that the generated code computes once: the binding of `λ`, `wavelength_nm / 1000.0`, declared as `lambda_um` (`skyShared`).
- `DeriveRayleigh/Emit.lean`: the translation of the f32 expression to an `f32` program of the shared IR (`Evidentc.Ir.F32Program`, `Evidentc/Ir.lean`), with one `f32` declaration `lambda_um`, and `λ^4` as the IR's power `lambda_um ^ 4`, which means the product tree `(lambda_um * lambda_um) * (lambda_um * lambda_um)` and so reads `lambda_um` at each of the four uses of `λ` (`skyProgram_eq`, `squareIr`, `Evidentc.Ir.FExpr.pow_evalWith_powTree`), whose semantics is IEEE 754 binary32 with round-to-nearest-even (`Evidentc.Binary32.rne`, `Evidentc/Target/Binary32.lean`), and its lowering by the shared checked lowerings (`Evidentc/Ir/RustLower.lean`, `Evidentc/Ir/WgslLower.lean`) to the shared Rust and WGSL ASTs, whose printers write the emitted code. Before lowering, the program goes through the exact `f32` rewrite of the shared library (`Evidentc.Ir.F32Program.rewrite`, `Evidentc/Ir/F32Rewrite.lean`): the power is written as its tree and its repeated square `lambda_um * lambda_um` is computed once, as the declaration `cse_0` (`skyProgram_rewrite`), two `f32` multiplications in place of three in `cost.json`; the rewritten program returns the same value over every binary32 interface, so the same bits in binary32 with round-to-nearest-even (`Evidentc.Ir.F32Program.rewrite_evalWith`), and the manifest records it in its member `rewrites`, which `check.sh` compares with the declarations of the emitted code (`scripts/rewrites-check.py`). Proofs that the IR program returns the f32 expression read in binary32 with round-to-nearest-even, that each AST denotes the f32 expression for every binary32 interface (`Evidentc.Binary32Ops`), and that with exact real arithmetic in place of binary32 both ASTs return the derived formula.
- `DeriveRayleigh/F32Example.lean`: an `f32` program of the shared IR, not part of the model, that uses every `f32` construct of the IR except `sqrt`, `trunc` and the bit cast, whose printed forms ir-fuzz compiles (`+`, `-`, `*`, `/`, a literal, `u32` to `f32` conversions, a power `v ^ 3`, `u32` statements, and an `f32` declaration that the result reads twice, printed as `let v: f32 = ...;`). `check.sh` lowers it with the shared checked lowerings, prints it (`lake exe generate f32-example rust|wesl`) and checks the Rust with rustc and the WGSL with naga, as it does for the Rayleigh function, which uses only `*`, `/`, a power and literals.
- `DeriveRayleigh/ErrorBound.lean`: the f32 error bound of the sky expression. The general parts come from the Binary32Real package ([`experiments/binary32-real`](../binary32-real/), which `lakefile.toml` requires as a path dependency): the standard model of rounding for the shared library's binary32 (`Binary32Real.mul_rel`, `Binary32Real.div_rel`, `Binary32Real.ofDecimal_rel`, `Binary32Real.ofDecimal_exact`, …), the composition of per-operation error bounds into an interval for the ratio of the computed value to the real value (`Binary32Real.Expr.bounds`, `Binary32Real.Expr.allowed_rel`), and the discharge of its range side condition from bounds on the inputs (`Binary32Real.Expr.SafeOn`). This file translates the lowering's `FExpr` into the package's `Binary32Real.Expr` (`FExpr.toExpr`, reading `square a` as `a * a` with the two operands evaluated separately, as the generated code does; `FExpr.toExpr_evalF32`, `FExpr.toExpr_evalReal`), closes the side condition on `1 ≤ x ≤ 10^6` (nm) by `norm_num` (`sky_safeOn_rne`, `sky_safeOn_wgsl`), and defines the WGSL error model: WGSL is over-approximated by `wgslAllowed` (`2u` for `*`, `5u` for `/`, which is 2.5 ULP, `2u + 2^-51` for literals), an assumption. For the sky model on `1 ≤ x ≤ 10^6` (nm), the f32 result is within `(1+u)^2/(1−u)^7 − 1` (below `9.0000026·u`) of `k / λ^4` (`sky_f32_error`), every WGSL-allowed result within `33.0001·u` (`sky_wgsl_error`), and within `43·u` of the binary32 result (`sky_cpu_gpu`). The generated code computes `λ` and `λ²` once each; its WGSL-allowed results, where the one rounding of `λ` is read at both uses in `λ²` and the one rounding of `λ²` at both uses in `λ^4`, are among those of the expression with both inlined (`Binary32Real.Expr.AllowedLet.subst`, `Binary32Real.Expr.allowed_subst`, `allowedEmitted_inlined`), so the same bounds hold for it (`sky_wgsl_error_shared`, `sky_cpu_gpu_shared`). That `skyLetDecl`, `skySqDecl` and `skyLetBody`, the declarations and the result in those theorems, are the rewritten IR program's declarations and result translated by `Binary32Real.ofIrProgram` is checked by `decide` (`skyEmitted_ofIr`). Computing them once does not appear to make the bounds smaller, since `(1+δ)^k` with one `|δ| ≤ ε` has the same extremes as a product of `k` independent factors `1+δᵢ`; that is an observation, not a theorem here.
- `DeriveRayleigh/RecipBound.lean`: what the f32 error bound would be if the IR program were rewritten by the opt-in `Evidentc.Ir.F32Program.rewriteDivRecip`, which the generated code does not apply. The rewritten program's values are results that `Binary32Real.recipAllowed` allows of the program's translation with `lambda_um` inlined, which is the analysed expression (`Binary32Real.rewriteDivRecip_allowed_decls`, `skyProgram_ofIr`), so the composition with `Binary32Real.recipModel` (`2u + u^2` for every quotient) bounds them by `(1+u)(1+v)/((1−v)^4(1−u)^3) − 1`, `v = 2u + u^2`, below `14.00001·u` (`sky_recip_error`, `sky_recip_bound`).
- `Main.lean`: the generator (`rust`, `wesl`, `manifest`, `check claim=level,...`, `f32-example rust|wesl`, `f32-example check claim=level,...`), which prints the Rust and WGSL ASTs, and this experiment's claims. The claim model, the manifest's JSON rendering and the requirement checker behind `check` come from the shared `Evidentc` library at the repository root (`Evidentc/Claim.lean`, `Evidentc/Json.lean`), which `lakefile.toml` requires as a path dependency.
- `Axioms.lean`: prints the axioms each theorem depends on.
- `check.sh`: runs the steps under Reproduce and checks their results. It builds the emitted Rust and validates the emitted WESL through the shared checker `scripts/check-generated.sh` at the repository root.
- `edge_cpu.rs`: evaluates the generated Rust at 11 visible wavelengths (415–685 nm) and at edge inputs, and on every f32 input from 1 to 10^6 compares it with the formula in f64 against the proven bound.
- `reference_cpu.rs`: compares the generated Rust with a hand-written reference, `0.00124062 / (x / 1000.0).powi(4)`, at the 1000 wavelengths 1, 2, …, 1000 nm written as constants and on every f32 input from 1 to 10^6 read at run time, and checks the reference against the proven bound. `check.sh` builds it twice, as a release build (`-C opt-level=3`) and a debug build (`-C opt-level=0 -C debug-assertions=on -C overflow-checks=on`). Rust leaves the precision of `f32::powi` unspecified, and the release build evaluates `powi` of a constant at compile time with one rounding of `λ^4`, so the reference's bits depend on the build profile; the generated code computes the products of the tree `(λ·λ)·(λ·λ)`, the square once, and does not. Its claims are build-profile claims (`Evidentc.BuildProfileClaim`), one per profile, each with its own id and status. The two results are compared under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits), and each line of output counts the results NaN on both sides and those of them with different bits; no result was a NaN, so the comparison is plain bit equality on these inputs. A negative control (`reference_cpu generated-to-nan`, on the debug build) replaces the generated result of the first constant wavelength by a NaN and must count exactly one difference; the converse controls need a NaN result, which these inputs do not give, and are left to the self-test of `scripts/f32_results.rs`, which `reference_cpu.rs` runs first.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| For 0 < λ over ℝ, the relation and the derived formula are equivalent | proven | `sky_equiv` |
| Without the side condition the equivalence is false | proven | `sky_equiv_needs_condition` |
| The lowered expression read over ℝ equals the derived formula | proven | `sky_lower_real` |
| The shared IR program declares `λ = nm/1000` once and computes `λ^4` as the IR's power `lambda_um ^ 4` | proven | `skyProgram_eq` |
| The IR's `x ^ 4` is the product tree `(x·x)·(x·x)`, three roundings, for every binary32 interface, and both lowerings write out that tree | proven | `Evidentc.Ir.FExpr.pow_evalWith_powTree`, `Evidentc.Ir.FExpr.powTree_four`, `Evidentc.Ir.FExpr.toRust_pow`, `Evidentc.Ir.FExpr.toWgsl_pow` |
| The code is lowered after an exact rewrite that computes `lambda_um * lambda_um` once, as `cse_0`; the rewritten program returns the same value over every binary32 interface, so the same bits in binary32 with round-to-nearest-even | proven | `Evidentc.Ir.F32Program.rewrite_evalWith`, `Evidentc.Ir.F32Program.rewrite_eval`, `skyProgram_rewrite` |
| The shared IR program, and the rewritten one, return the f32 expression read in binary32 with round-to-nearest-even, on every input | proven | `sky_ir_eval` |
| The Rust AST returns the f32 expression's value, for every binary32 interface | proven | `rustFnOf_evalF32`, `Evidentc.Ir.F32Program.toRust?_eval` |
| The WGSL AST returns the f32 expression's value, for every binary32 interface, and has no const-expression `*` or `/` | proven | `wgslFnOf_evalF32`, `Evidentc.Ir.F32Program.toWgsl?_eval`, `Evidentc.Ir.F32Program.toWgsl?_noConstArith` |
| Read with exact real arithmetic in place of binary32, both ASTs return the derived formula | proven | `sky_ast_exact` |
| Rust `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even, up to the bits of NaN results (a NaN result is any NaN, with sign and payload unspecified; `Evidentc/Target/Binary32.lean`, section NaN results) | assumed | Rust reference |
| WGSL `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even | unknown | not assumed: the WGSL specification does not guarantee it (no fixed rounding mode, 2.5 ULP division, subnormals may be flushed) |
| The WGSL AST's f32 semantics is what WGSL computes, except where WGSL leaves freedom: rounding direction, 2.5 ULP division, flushed subnormals, the sign of zero, overflow, reassociation and fusion, literals through AbstractFloat | assumed | WGSL § 3.5.2, § 15.7.2–§ 15.7.6 |
| In Rust, decimal literals are rounded once to the nearest f32 | assumed | Rust reference |
| In WGSL, the literals evaluate to the nearest f32 to their decimal values | unknown | WGSL converts literals through AbstractFloat and does not fix the rounding |
| The standard model: for `Evidentc.Binary32` with round-to-nearest-even, an exact result `t` with `2^-126 ≤ \|t\| < 2^127` rounds to `t·(1+δ)`, `\|δ\| ≤ 2^-24` | proven | `Binary32Real.ofRat_rel`, `Binary32Real.mul_rel`, `Binary32Real.div_rel`, `Binary32Real.add_rel`, `Binary32Real.sub_rel`, `Binary32Real.ofDecimal_rel`, `Binary32Real.ofDecimal_exact` (package `experiments/binary32-real`) |
| For finite f32 inputs `1 ≤ x ≤ 10^6`, the IR's f32 result is finite and within `(1+u)^2/(1−u)^7 − 1` (below `5.37·10^-7`) relative of `k / λ^4` | proven | `sky_f32_error`, `sky_rne_bound_lt` |
| Not applied to the generated code: if the IR program were rewritten by the opt-in `Evidentc.Ir.F32Program.rewriteDivRecip` (`λ = x * 0.001`), every value of the rewritten program would be finite and within `(1+u)(1+v)/((1−v)^4(1−u)^3) − 1` with `v = 2u + u^2` (below `14.00001·u`, larger than the bound above) relative of `k / λ^4` | proven | `sky_recip_error`, `sky_recip_bound`, `Binary32Real.rewriteDivRecip_allowed_decls` |
| The compiled Rust is within that bound on every f32 input from 1 to 10^6 | tested | `edge_cpu.rs`, all 166994945 inputs, largest error `7.95·u` on x86_64 Linux |
| WGSL's f32 results lie in `wgslAllowed` (`2u` for `*`, 2.5 ULP as `5u` for `/`, `2u + 2^-51` for literals) | assumed | WGSL § 3.5.2, § 15.7.2, § 15.7.4.1, § 15.7.6 |
| Every result allowed by `wgslAllowed` is finite and within `33.0001·u` of `k / λ^4` on the domain, also for the generated code, which computes `λ` and `λ²` once each | proven | `sky_wgsl_error`, `sky_wgsl_error_shared` |
| Every result allowed by `wgslAllowed` is within `43·u` (about `2.56·10^-6`) of the binary32 result, also for the generated code | proven | `sky_cpu_gpu`, `sky_cpu_gpu_shared` |
| On lavapipe, the WGSL result is within `43·u` of the Rust result on every f32 input from 1 to 10^6 | tested | `tests/gpu-conformance/run-rayleigh.sh`, run by hand (not in CI); all 166994945 results were bit-identical |
| Release build: the generated Rust returns the bits of the `powi` reference | refuted | `reference_cpu.rs`, `-C opt-level=3`: they differ at 455 of the 1000 constant wavelengths, where `powi` of a constant is evaluated at compile time; the same on every input from 1 to 10^6 at run time |
| Debug build: the generated Rust returns the bits of the `powi` reference | tested | `reference_cpu.rs`, `-C opt-level=0`: the same at the 1000 constant wavelengths and on every input from 1 to 10^6 |
| Release and debug builds: the `powi` reference is within the proven bound | tested (one claim per build profile) | `reference_cpu.rs`, the 1000 constant wavelengths and every input from 1 to 10^6 |
| Finite for every positive f32 input | refuted | tiny inputs underflow λ⁴ to 0 and give +inf |
| Finite at the 11 sampled visible wavelengths | tested | `edge_cpu.rs` (`check.sh`), the compiled Rust on the CPU; the WGSL code is not checked at these wavelengths |

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`), Rust, and naga-cli 30.0.2 (`cargo install naga-cli --locked --version 30.0.2`).

`cost.json` is the static cost of the emitted function (`lake exe generate cost`, the member `cost` of the manifest: the operations of each kind in the Rust and WGSL `rayleigh`; a static measure, not a benchmark, see `Evidentc/Target/Cost.lean`). It is committed, and `check.sh` fails when the generator produces something else; after a change of the emitted code, regenerate it with `lake exe generate cost > cost.json` and commit it.

`bash check.sh` runs all the steps below and exits nonzero, naming the failed step, on the first failure. It asserts that `generate check` meets `bounded_numeric_error=proven`, that it exits with code 1 naming only `finite_on_positive_inputs` when that refuted claim is required, that the same `bounded_numeric_error=proven` exits with code 1 for the f32 example program, which has no established bound (the control), that `powi_reference_bits_release=tested` exits with code 1 (refuted) while `powi_reference_bits_debug=tested` is met, and that `powi_reference_bits=tested`, which names no build profile, exits with code 1 (no such claim). Those exits are expected, because those requirements are unmet. It also asserts that `decide +kernel` on `Evidentc.Ir.sumOfPowersRewritten.checked`, which evaluates the rewrite of an `Ir.F32Program` in the kernel, exceeds the bound under which `Evidentc/Ir/F32Rewrite.lean` elaborates its theorems about that name, 3 GiB of resident memory, and is stopped by `scripts/lean-mem.py` (the negative control of the bound). CI runs `check.sh` on every pull request (the `check (derive-rayleigh)` job of `.github/workflows/experiments.yml`).

```sh
(cd ../.. && lake build)        # the shared evidentc library on its own (no mathlib)
(cd ../.. && python3 -I scripts/lean-mem.py 3145728 --vm-kib 67108864 -- lake env lean Evidentc/Ir/F32Rewrite.lean)   # a named rewritten Ir.F32Program, checked under 3 GiB of resident memory
lake exe cache get
lake build                      # checks the proofs (builds DeriveRayleigh; `lake exe` builds the generator)
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/rayleigh.rs
lake exe generate wesl > out/rayleigh.wesl
lake exe generate manifest > out/manifest.json
lake exe generate cost > out/cost.json    # the member cost of the manifest (static operation counts)
python3 ../../scripts/cost-check.py cost.json out/cost.json out/manifest.json   # equals the committed cost.json
bash ../../scripts/check-generated.sh self-test out/check-generated-self-test   # rejects a u32 shift by 32 in Rust and WGSL
bash ../../scripts/check-generated.sh rust out out/rayleigh.rs   # rustc --edition=2021 --crate-type lib -Dwarnings, a full build
bash ../../scripts/check-generated.sh wgsl out/rayleigh.wesl     # naga --input-kind wgsl: the WESL is plain WGSL; naga does not know .wesl
lake exe generate f32-example rust > out/f32_example.rs     # +, -, *, /, literal, u32 to f32, power, u32 statements, f32 let
lake exe generate f32-example wesl > out/f32_example.wesl
bash ../../scripts/check-generated.sh rust out out/f32_example.rs
bash ../../scripts/check-generated.sh wgsl out/f32_example.wesl
lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven   # met
lake exe generate check bounded_numeric_error=proven,finite_on_positive_inputs=tested  # exits 1: refuted claim
lake exe generate f32-example check bounded_numeric_error=proven   # exits 1: the control has no bound
rustc --edition=2021 -Dwarnings -O edge_cpu.rs -o out/edge_cpu && ./out/edge_cpu   # includes every input 1..10^6
# reference_cpu.rs reads out/reference_constants.rs, which check.sh writes (the 1000 constant calls)
rustc --edition=2021 -Dwarnings -C opt-level=3 reference_cpu.rs -o out/reference_cpu_release && ./out/reference_cpu_release
rustc --edition=2021 -Dwarnings -C opt-level=0 -C debug-assertions=on -C overflow-checks=on reference_cpu.rs -o out/reference_cpu_debug && ./out/reference_cpu_debug
bash ../../tests/gpu-conformance/run-rayleigh.sh   # optional, not in check.sh: needs lavapipe; the GPU tolerance test
```

Building the generator executable compiles mathlib's C code, which took more than ten minutes on one machine.
