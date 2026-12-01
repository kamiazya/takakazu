# derive-rayleigh

Derive the sea-level Rayleigh scattering coefficient of air from a relation. Then trace the conditions under which the derived formula holds, all the way to the generated code.

The author writes only the relation `β · λ⁴ = k` and the domain `0 < λ` (λ in µm, β in 1/km, k = 0.00124062). No solving steps and no evaluation order are written.

```mermaid
flowchart LR
  R["Relation<br/>β·λ⁴ = k, 0 < λ"] -->|"solveMul"| S["β = k / λ⁴<br/>side condition λ⁴ ≠ 0"]
  S -->|"lower"| F["f32 expression<br/>k / ((nm/1000)²)²"]
  F -->|"rustFnOf, wgslFnOf"| A["Rust and WGSL ASTs<br/>(shared library)"]
  A -->|"print"| O["rayleigh.rs<br/>rayleigh.wesl"]
  S -.->|"proven over ℝ"| M["manifest.json<br/>per-claim status"]
  F -.->|"real reading proven;<br/>f32 error unknown"| M
  A -.->|"denote the f32 expression<br/>for any binary32 rounding (proven);<br/>IEEE-754 rounding assumed for Rust,<br/>unknown for WGSL"| M
```

## Files

- `DeriveRayleigh/Model.lean`: the expression syntax, the solving rule and its soundness proof, the sky model, and a control case showing the equivalence fails without the side condition.
- `DeriveRayleigh/Lower.lean`: lowering to an f32 expression, and a proof that the lowered expression, read over ℝ without rounding, equals the derived formula.
- `DeriveRayleigh/Emit.lean`: the checked lowerings of the f32 expression to the shared Rust and WGSL ASTs (`Evidentc/Target/Rust.lean`, `Evidentc/Target/Wgsl.lean`), whose printers write the emitted code. Proofs that each AST denotes the f32 expression for every binary32 interface (`Evidentc.Binary32Ops`, `Evidentc/Target/Binary32.lean`), and that with exact real arithmetic in place of binary32 both ASTs return the derived formula.
- `Main.lean`: the generator (`rust`, `wesl`, `manifest`, `check claim=level,...`), which prints the Rust and WGSL ASTs, and this experiment's claims. The claim model, the manifest's JSON rendering and the requirement checker behind `check` come from the shared `Evidentc` library at the repository root (`Evidentc/Claim.lean`, `Evidentc/Json.lean`), which `lakefile.toml` requires as a path dependency.
- `Axioms.lean`: prints the axioms each theorem depends on.
- `check.sh`: runs the steps under Reproduce and checks their results. It builds the emitted Rust and validates the emitted WESL through the shared checker `scripts/check-generated.sh` at the repository root.
- `edge_cpu.rs`: evaluates the generated Rust at 11 visible wavelengths (415–685 nm) and at edge inputs.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| For 0 < λ over ℝ, the relation and the derived formula are equivalent | proven | `sky_equiv` |
| Without the side condition the equivalence is false | proven | `sky_equiv_needs_condition` |
| The lowered expression read over ℝ equals the derived formula | proven | `sky_lower_real` |
| The Rust AST returns the f32 expression's value, for every binary32 interface (rounding is a parameter) | proven | `rustFnOf_evalF32` |
| The WGSL AST returns the f32 expression's value, for every binary32 interface (rounding is a parameter) | proven | `wgslFnOf_evalF32` |
| Read with exact real arithmetic in place of binary32, both ASTs return the derived formula | proven | `sky_ast_exact` |
| Rust `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even | assumed | Rust reference |
| WGSL `f32` `*`, `/` and literal conversion are IEEE-754 binary32 with round-to-nearest-even | unknown | not assumed: the WGSL specification does not guarantee it (no fixed rounding mode, 2.5 ULP division, subnormals may be flushed) |
| In Rust, decimal literals are rounded once to the nearest f32 | assumed | Rust reference |
| In WGSL, the literals evaluate to the nearest f32 to their decimal values | unknown | WGSL converts literals through AbstractFloat and does not fix the rounding |
| Bound on the f32 error | unknown | none |
| Finite for every positive f32 input | refuted | tiny inputs underflow λ⁴ to 0 and give +inf |
| Finite at the 11 sampled visible wavelengths | tested | CPU runs |

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`), Rust, and naga-cli 30.0.2 (`cargo install naga-cli --locked --version 30.0.2`).

`bash check.sh` runs all the steps below and exits nonzero, naming the failed step, on the first failure. It asserts that `generate check` with the requirements below exits with code 1 and names `bounded_numeric_error`; that exit is expected, because the requirement is unmet. CI runs `check.sh` on every pull request (the `check (derive-rayleigh)` job of `.github/workflows/experiments.yml`).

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
lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven   # exits 1: requirements unmet
rustc --edition=2021 -Dwarnings -O edge_cpu.rs -o out/edge_cpu && ./out/edge_cpu
```

Building the generator executable compiles mathlib's C code, which took more than ten minutes on one machine.
