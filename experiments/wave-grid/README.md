# wave-grid

Generate one explicit step of the damped 2-D wave equation on a small grid of `f32` cells, as a Rust and a WESL function that read the current field and replace the previous field by the next one, with every index proven in range, the loop proven to compute the stencil at every cell, and an energy stability condition proven in Lean for the exact real-number step.

```rust
pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64])
```

```wgsl
fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>)
```

## Model

The explicit scheme for `∂²u/∂t² + γ ∂u/∂t = c² (∂²u/∂x² + ∂²u/∂y²)` on an `n × n` grid, with central differences in time and space (the five-point Laplacian), the Courant number squared `C² = c² Δt² / Δx²` and the damping `β = γ Δt / 2`:

```
(u⁺ - 2u + u⁻) + β (u⁺ - u⁻) = C² (u[W] + u[E] + u[N] + u[S] - 4u)
```

where `u⁺`, `u` and `u⁻` are the next, current and previous fields at a cell and `W`, `E`, `N`, `S` its neighbours. Solved for the next field:

```
u⁺ = A (u[W] + u[E] + u[N] + u[S]) + B u - D u⁻,
A = C² / (1 + β),  B = (2 - 4C²) / (1 + β),  D = (1 - β) / (1 + β).
```

The cells are stored row by row (cell `(r, c)` is element `r * n + c`). The border cells, the first and last row and column, are fixed: the step does not write them.

`WaveGrid.program P` (`WaveGrid/Model.lean`) is an `f32` indexed program of the IR (`Evidentc.Ir.F32IndexedProgram`) with two arrays: `cur`, read only, and `prev`, which the step replaces by the next field. Two nested loops visit the interior cells `k = (j + 1) * n + (i + 1)`; each iteration reads `cur` at `k`, `k - 1`, `k + 1`, `k - n`, `k + n` and `prev` at `k`, and writes `prev` at `k`. An iteration reads `prev` only at its own cell before writing it, so the update in place is the step; the caller swaps the two arrays to take the next step. `k - 1` and `k - n` are the wrapping sums `k + (2^32 - 1)` and `k + (2^32 - n)`, which equal `k - 1` and `k - n` because `k ≥ n + 1`; the check of the IR proves this from the interval `[n + 1, n² - n - 1)` of `k`, which it computes from the loop counts (`Evidentc.Ir.Expr.bound`). The wrapping `-` of the IR is not used for them, because `Expr.bound` gives no interval for a difference, and an index needs one. The coefficients are the decimal literals nearest to `A`, `|B|` and `|D|` with 9 digits after the point (exact decimals for the shipped parameters), each rounded to `f32` once, and the cell is computed as written, `((A * ((w + e) + (n + s))) ± (|B| * c)) ∓ (|D| * p)`, each operation rounded once.

The shipped parameters (`WaveGrid.defaultParams`) are an `8 × 8` grid, `C² = 1/4` and `β = 1/4`, so `A = 0.2`, `B = 0.8` and `D = 0.6`; `generate` takes `--n`, `--c2 NUM/DEN` and `--beta NUM/DEN` to change them (`3 ≤ n ≤ 64`). With the shipped parameters, `generate rust` prints, after its leading comments (`check.sh` checks that the two blocks below are the generated files without their leading comments, byte for byte):

<!-- generated: rust -->
```rust
pub fn wave_step(cur: &[f32; 64], prev: &mut [f32; 64]) {
    for j in 0..6u32 {
        for i in 0..6u32 {
            let centre = cur[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)) as usize];
            let west = cur[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)).wrapping_add(4294967295u32) as usize];
            let east = cur[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)).wrapping_add(1u32) as usize];
            let north = cur[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)).wrapping_add(4294967288u32) as usize];
            let south = cur[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)).wrapping_add(8u32) as usize];
            let old = prev[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)) as usize];
            prev[j.wrapping_add(1u32).wrapping_mul(8u32).wrapping_add(i.wrapping_add(1u32)) as usize] = (((0.2) * (((west) + (east)) + ((north) + (south)))) + ((0.8) * (centre))) - ((0.6) * (old));
        }
    }
}
```

and `generate wesl` prints, after its leading comments:

<!-- generated: wesl -->
```wgsl
fn wave_step(cur: ptr<function, array<f32, 64>>, prev: ptr<function, array<f32, 64>>) {
    for (var j = 0u; j < 6u; j++) {
        for (var i = 0u; i < 6u; i++) {
            let centre = (*cur)[((j + 1u) * 8u) + (i + 1u)];
            let west = (*cur)[(((j + 1u) * 8u) + (i + 1u)) + 4294967295u];
            let east = (*cur)[(((j + 1u) * 8u) + (i + 1u)) + 1u];
            let north = (*cur)[(((j + 1u) * 8u) + (i + 1u)) + 4294967288u];
            let south = (*cur)[(((j + 1u) * 8u) + (i + 1u)) + 8u];
            let old = (*prev)[((j + 1u) * 8u) + (i + 1u)];
            (*prev)[((j + 1u) * 8u) + (i + 1u)] = (((0.2) * (((west) + (east)) + ((north) + (south)))) + ((0.8) * (centre))) - ((0.6) * (old));
        }
    }
}
```

The two pointers of the WGSL function must point to different variables.

## Theorems

| Theorem | Statement |
|---|---|
| `program_runWith` (`WaveGrid/Loop.lean`) | for every valid parameters, every binary32 interface and all arrays `cur` and `prev` of `n²` values, the loop program leaves `cur` unchanged and replaces `prev` by `next`: at every interior cell the formula above (`cellValue`) on the four neighbours and the cell of `cur` and the cell of `prev`, at every border cell the old value of `prev` |
| `stepRust_next`, `stepWgsl_next` (`WaveGrid/Kernel.lean`) | whenever the checked lowerings succeed, the Rust and WGSL ASTs of `wave_step` do the same, over every binary32 interface; the WGSL one for every outcome of an out-of-bounds access that WGSL allows, since no index of the checked program is out of range (`Evidentc.Ir.F32IndexedProgram.runWith_eq_run`), and the Rust one panics on no index |
| `default_checked` | the program of the shipped parameters passes the check of the lowerings (`decide`) |
| `WaveEnergy.step_coefficients` | the exact real step solved for `u⁺` is `A (sum of the neighbours) + B u - D u⁻` with the coefficients above; that the program's cell expression is this form is described, not proven |
| `WaveEnergy.energy_step` | for the exact real step on any finite set of updated cells, with every other cell held at `0`, the discrete energy `E(u⁺, u) = Σ (u⁺ - u)² + C² Σ (forward differences of u⁺ times those of u, along both axes)` satisfies `E(u⁺, u) = E(u, u⁻) - β Σ (u⁺ - u⁻)²`, for every `C²` and `β` |
| `WaveEnergy.energy_lower`, `WaveEnergy.energy_nonneg` | for `C² ≥ 0`, `(1 - 2C²) Σ (u⁺ - u)² ≤ E(u⁺, u)`; for `C² ≤ 1/2` the energy is nonnegative |
| `WaveEnergy.energy_bound` | for a sequence of fields in which each one is the step from the two before, with `C² ≥ 0` and `β ≥ 0`, after any number of steps the energy is at most the initial energy and `(1 - 2C²) Σ (u⁺ - u)²` is at most the initial energy: under the strict Courant condition `C² < 1/2` the discrete time derivative stays bounded; the field itself is not bounded by this (it can grow at most linearly in the number of steps) |

`WaveGrid` uses Lean core and the shared evidentc library only; `WaveEnergy` uses mathlib (sums over `ℤ × ℤ` as `finsum`, summation by parts as a translation of the index), and the generator does not import it: the generator decides the Courant condition for the given `C²` and names the theorems as evidence, and `Axioms.lean`, which `check.sh` runs, fails to build if one of them is renamed or removed. No theorem trusts `Lean.ofReduceBool`.

What is not proven:

- **The rounding of the `f32` step.** The theorems about the program and its lowerings hold for every binary32 interface; with the IR's semantics (`Binary32.rne`) they are about binary32 values, including rounding. No bound is proven on the difference between the `f32` step and the exact real step (claim `f32_error`, unknown), so the energy theorems say nothing about the `f32` fields.
- **Nonzero fixed borders.** The energy theorems are about fields that are `0` outside the updated cells. A field with nonzero fixed border values is reduced to this case by subtracting a second solution with the same border values, since the step is affine; that reduction is not proven here.
- **`C² ≥ 1/2`.** At `C² = 1/2` the energy bound bounds only the energy; above, neither bound is proven or refuted here.
- The semantics of the Rust and WGSL ASTs against rustc and WGSL implementations, and the printers (claims `rust_semantics_faithful`, `wgsl_semantics_faithful`, `rust_printer_faithful`, `wgsl_printer_faithful`, all assumed). In particular WGSL's `f32` `+`, `-` and `*` are correctly rounded only in its own sense (the exact result rounded up or down), and an implementation may flush subnormal values to zero, so WGSL does not fix the bits that a GPU computes. Neither Rust nor WGSL fixes the bits of a NaN result: both assumptions take a NaN result as any NaN, with sign and payload unspecified (`Evidentc/Target/Binary32.lean`, section NaN results).

## Requirements and the Courant condition

The manifest also records the static cost of the emitted function (`generate cost`; the operations of each kind in the Rust and WGSL `wave_step`, and per call with each loop body counted per iteration; a static measure, not a benchmark, see `Evidentc/Target/Cost.lean`). For the default parameters it is committed as `cost.json` (`lake exe generate cost > cost.json`), and `check.sh` fails when the generator produces something else (`scripts/cost-check.py`), so a change of the emitted code that changes the counts shows in the diff.

The manifest (`generate manifest`) records the claim `stability`: `proven` when `C² < 1/2`, with the evidence `WaveEnergy.energy_step`, `WaveEnergy.energy_lower` and `WaveEnergy.energy_bound`, and `unknown` otherwise. `--require SPEC` (`claim=level,...`) makes every command print nothing and exit with 1 when the claims do not meet `SPEC`:

```console
$ lake exe generate --c2 3/4 --require stability=proven rust
requirements unmet for 8 × 8 cells, C² = 3/4, β = 1/4; nothing generated:
  stability: required proven, actual unknown (stability of the step is neither proven nor refuted for this step size)
```

Claims of status `tested` hold for the shipped parameters, which `check.sh` tests; for other parameters they are `unknown`.

## Checks

`bash experiments/wave-grid/check.sh` builds the proofs (fetching the mathlib build cache first), prints the axioms of 44 theorems (and fails on `sorryAx` or `Lean.ofReduceBool`), and then, under `--require stability=proven,program_matches_stencil=proven,...`: generates `out/default/wave_grid.rs`, `wave_grid.wesl`, `vectors.txt` and `manifest.json`, checks that the Rust and WGSL blocks of this README marked `<!-- generated: rust -->` and `<!-- generated: wesl -->` are the generated files without their leading comments, byte for byte (`check_readme.py`; a copy of the README with one character changed in either block must fail), compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh`, checks the 208 Lean reference vectors (8 edge cases and 200 pairs of fields of values in `[-1, 1)`; a row is `cur`, `prev` and the next field, as `f32` bit patterns, computed by evaluating the IR program in binary32 with round-to-nearest-even) against the Python implementation in `check_vectors.py`, and runs the compiled `wave_step` on them, comparing every value under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits; Rust does not fix the bits of a NaN result, see `Evidentc/Target/Binary32.lean`, section NaN results) and printing how many results were NaN on both sides and how many of those had different bits. None of the expected values is a NaN, so the comparison is plain bit equality on these vectors. A copy of the vectors with one expected value changed to a NaN must fail with exactly one mismatch. The converse controls (a NaN for another NaN passes, a NaN changed to a value fails) need an expected NaN, which these vectors do not have; the self-test of `scripts/f32_results.rs`, which `vectors_cpu.rs` runs before it compares anything, checks both on boundary patterns instead. It also compiles and validates the emitted code for `n` = 3, 4 and 5 and for coefficients of both signs. Last, it checks the refusal: `C² = 3/4` and `C² = 1/2` must exit with 1 and print nothing under `stability=proven`, while `C² = 49/100` is accepted and `C² = 3/4` without the requirement generates.

`experiments/gpu-conformance/run-wave.sh`, run by hand after `check.sh`, runs the WGSL function on Mesa lavapipe and compares every output value with the Rust function, bit for bit (claim `cpu_gpu_agreement_rust`, `cpu_gpu_agreement_wesl`; see the README there).
