# derive-rayleigh

Derive the sea-level Rayleigh scattering coefficient of air from a relation. Then trace the conditions under which the derived formula holds, all the way to the generated code.

The author writes only the relation `β · λ⁴ = k` and the domain `0 < λ` (λ in µm, β in 1/km, k = 0.00124062). No solving steps and no evaluation order are written.

```mermaid
flowchart LR
  R["Relation<br/>β·λ⁴ = k, 0 < λ"] -->|"solveMul"| S["β = k / λ⁴<br/>side condition λ⁴ ≠ 0"]
  S -->|"lower"| F["f32 expression<br/>k / ((nm/1000)²)²"]
  F -->|"emit"| O["rayleigh.rs<br/>rayleigh.wesl"]
  S -.->|"proven over ℝ"| M["manifest.json<br/>per-claim status"]
  F -.->|"real reading proven;<br/>f32 error unknown"| M
```

## Files

- `DeriveRayleigh/Model.lean`: the expression syntax, the solving rule and its soundness proof, the sky model, and a control case showing the equivalence fails without the side condition.
- `DeriveRayleigh/Lower.lean`: lowering to an f32 expression, and a proof that the lowered expression, read over ℝ without rounding, equals the derived formula.
- `Main.lean`: the generator (`rust`, `wesl`, `manifest`, `check claim=level,...`).
- `Axioms.lean`: prints the axioms each theorem depends on.
- `edge_cpu.rs`: evaluates the generated Rust at 11 visible wavelengths (415–685 nm) and at edge inputs.

## Claims

| Claim | Status | Evidence |
|---|---|---|
| For 0 < λ over ℝ, the relation and the derived formula are equivalent | proven | `sky_equiv` |
| Without the side condition the equivalence is false | proven | `sky_equiv_needs_condition` |
| The lowered expression read over ℝ equals the derived formula | proven | `sky_lower_real` |
| Decimal literals are rounded once to the nearest f32 | assumed | target language rules |
| Bound on the f32 error | unknown | none |
| Finite for every positive f32 input | refuted | tiny inputs underflow λ⁴ to 0 and give +inf |
| Finite at the 11 sampled visible wavelengths | tested | CPU runs |

## Reproduce

Requires Lean 4.19.0, mathlib v4.19.0 (pinned in `lake-manifest.json`), and Rust.

```sh
lake exe cache get
lake build                      # checks proofs and builds the generator
lake env lean Axioms.lean
mkdir -p out
lake exe generate rust > out/rayleigh.rs
lake exe generate wesl > out/rayleigh.wesl
lake exe generate manifest > out/manifest.json
lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven   # exits 1: requirements unmet
rustc --edition=2021 -Dwarnings -O edge_cpu.rs -o out/edge_cpu && ./out/edge_cpu
```

Building the generator executable compiles mathlib's C code, which took more than ten minutes on one machine.
